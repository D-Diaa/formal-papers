/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.DirectrixRidge
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronAlign

/-!
# Coordinate Invariance and Point-Blowup Monotonicity of Directrix Dimension

This module proves:

1. `finrank_directrix_aeval_linear_le`: any linear change of variables
   `X i ↦ ∑ j, C (A i j) * X j` on `MvPolynomial (Fin 3) k` does not increase
   `Module.finrank k (directrix F)`.
2. `finrank_directrix_C_mul` and `finrank_directrix_map_ringEquiv`: invariance under nonzero
   scalars and field isomorphisms `k ≃+* k'`.
3. `finrank_directrix_initialForm_eq_of_span_eq`: `Module.finrank (ResidueField S)
   (directrix (initialForm hdim hspan m hf))` is independent of the choice of regular system of
   parameters `(u, v, z)`.
4. `finrank_directrix_pointBlowup_ge_two_of_eq_two`: at a `dim Dir = 2` point blowup
   `φ u = z' * (u' + φ c₁)`, `φ v = z' * (v' + φ c₂)`, `φ z = z'` with surjective residue-field
   map and `φ f = u_f * z'^m * f'`, we have
   `2 ≤ Module.finrank (ResidueField S') (directrix (initialForm hdim' hspan' m hf'))`, AND no
   equimultiple curve containing the exceptional divisor `z'` can exist (`f' ∉ Ideal.span {z', g}^m`
   for every `g ∈ maximalIdeal S'`).
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

variable {S S' : Type u} [CommRing S] [CommRing S']

private lemma linForm_eq {R : Type*} [CommSemiring R] (L : Fin 3 → R) :
    lipLinF L = ∑ i : Fin 3, C (L i) * X i := rfl

/-- Any linear substitution `X i ↦ ∑ j, C (A i j) * X j` does not increase
`Module.finrank k (directrix F)`. -/
theorem finrank_directrix_aeval_linear_le {k : Type*} [Field k] (A : Fin 3 → Fin 3 → k)
    (F : MvPolynomial (Fin 3) k) :
    Module.finrank k (directrix (aeval (fun i ↦ ∑ j : Fin 3, C (A i j) * X j) F)) ≤
      Module.finrank k (directrix F) := by
  let e : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval (fun i ↦ ∑ j : Fin 3, C (A i j) * X j)
  let φ : (Fin 3 → k) →ₗ[k] (Fin 3 → k) :=
    { toFun := fun L j ↦ ∑ i : Fin 3, L i * A i j
      map_add' := fun L₁ L₂ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c L ↦ by ext j; simp [mul_assoc, Finset.mul_sum] }
  have he_lin (L : Fin 3 → k) : e (lipLinF L) = lipLinF (φ L) := by
    rw [linForm_eq, linForm_eq]; dsimp only [e, φ]
    simp only [map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]; ring
  have hmem : e F ∈ Algebra.adjoin k (lipLinF '' (((directrix F).map φ : Submodule k (Fin 3 → k)) :
      Set (Fin 3 → k))) := by
    have hF : F ∈ Algebra.adjoin k (lipLinF '' ((directrix F : Submodule k (Fin 3 → k)) :
        Set (Fin 3 → k))) := (mem_adjoin_linForm_iff F (directrix F)).mpr le_rfl
    have hsub : (Algebra.adjoin k (lipLinF '' ((directrix F : Submodule k (Fin 3 → k)) :
        Set (Fin 3 → k)))).map e ≤
        Algebra.adjoin k (lipLinF '' (((directrix F).map φ : Submodule k (Fin 3 → k)) :
          Set (Fin 3 → k))) := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨L, hL, rfl⟩, rfl⟩
      exact Algebra.subset_adjoin ⟨φ L, ⟨L, hL, rfl⟩, (he_lin L).symm⟩
    exact hsub ⟨F, hF, rfl⟩
  have hdir_le : directrix (e F) ≤ (directrix F).map φ :=
    (mem_adjoin_linForm_iff (e F) ((directrix F).map φ)).mp hmem
  exact (Submodule.finrank_mono hdir_le).trans (Submodule.finrank_map_le φ (directrix F))

/-- `directrix` (and hence its dimension) is unchanged by multiplying by a nonzero scalar. -/
theorem finrank_directrix_C_mul {k : Type*} [Field k] {a : k} (ha : a ≠ 0)
    (F : MvPolynomial (Fin 3) k) :
    Module.finrank k (directrix (C a * F)) = Module.finrank k (directrix F) := by
  have hdir : directrix (C a * F) = directrix F := by
    refine le_antisymm ?_ ?_
    · rw [← mem_adjoin_linForm_iff]
      let A := Algebra.adjoin k (lipLinF '' (directrix F : Set (Fin 3 → k)))
      have h1 : C a ∈ A := by rw [← algebraMap_eq]; exact A.algebraMap_mem a
      have h2 : F ∈ A := (mem_adjoin_linForm_iff F (directrix F)).mpr le_rfl
      exact A.mul_mem h1 h2
    · rw [← mem_adjoin_linForm_iff]
      let B := Algebra.adjoin k (lipLinF '' (directrix (C a * F) : Set (Fin 3 → k)))
      have h1 : C a⁻¹ ∈ B := by rw [← algebraMap_eq]; exact B.algebraMap_mem a⁻¹
      have h2 : C a * F ∈ B := (mem_adjoin_linForm_iff (C a * F) (directrix (C a * F))).mpr le_rfl
      have h3 : F = C a⁻¹ * (C a * F) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      have hmem : C a⁻¹ * (C a * F) ∈ B := B.mul_mem h1 h2
      rwa [← h3] at hmem
  rw [hdir]

/-- One direction of directrix-dimension invariance under a field isomorphism `σ : K₁ ≃+* K₂`. -/
private lemma finrank_directrix_map_ringEquiv_le {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (σ : K₁ ≃+* K₂) (G : MvPolynomial (Fin 3) K₁) :
    Module.finrank K₂ (directrix (MvPolynomial.map σ.toRingHom G)) ≤
      Module.finrank K₁ (directrix G) := by
  classical
  let W := directrix G
  let mapVec : (Fin 3 → K₁) → (Fin 3 → K₂) := fun L i ↦ σ (L i)
  let W' : Submodule K₂ (Fin 3 → K₂) :=
    { carrier := mapVec '' (W : Set (Fin 3 → K₁))
      add_mem' := by
        rintro _ _ ⟨L₁, h1, rfl⟩ ⟨L₂, h2, rfl⟩
        exact ⟨L₁ + L₂, W.add_mem h1 h2, by ext i; simp [mapVec]⟩
      zero_mem' := ⟨0, W.zero_mem, by ext i; simp [mapVec]⟩
      smul_mem' := by
        rintro c _ ⟨L, hL, rfl⟩
        refine ⟨σ.symm c • L, W.smul_mem _ hL, ?_⟩
        ext i; simp [mapVec] }
  have hmap_lin (L : Fin 3 → K₁) :
      MvPolynomial.map σ.toRingHom (lipLinF L) = lipLinF (mapVec L) := by
    rw [linForm_eq, linForm_eq]; dsimp only [mapVec]; simp [map_sum, map_mul]
  have hmem : MvPolynomial.map σ.toRingHom G ∈ Algebra.adjoin K₂ (lipLinF '' (W' : Set _)) := by
    have hG : G ∈ Algebra.adjoin K₁ (lipLinF '' (W : Set _)) :=
      (mem_adjoin_linForm_iff G W).mpr le_rfl
    refine Algebra.adjoin_induction
      (hx := hG)
      (mem := fun x hx ↦ by
        obtain ⟨L, hL, rfl⟩ := hx
        rw [hmap_lin]; exact Algebra.subset_adjoin ⟨mapVec L, ⟨L, hL, rfl⟩, rfl⟩)
      (algebraMap := fun r ↦ by
        change MvPolynomial.map σ.toRingHom (C r) ∈ _
        rw [map_C]; exact Subalgebra.algebraMap_mem _ (σ r))
      (add := fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (mul := fun x y _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
  have hdir_le : directrix (MvPolynomial.map σ.toRingHom G) ≤ W' :=
    (mem_adjoin_linForm_iff _ W').mp hmem
  let b := Module.finBasis K₁ W
  let imgVec : Fin (Module.finrank K₁ W) → (Fin 3 → K₂) := fun i ↦ mapVec (b i).1
  have hW'_le : W' ≤ Submodule.span K₂ (Set.range imgVec) := by
    rintro _ ⟨L, hL, rfl⟩
    have hL_eq : L = ∑ i : Fin (Module.finrank K₁ W), b.repr ⟨L, hL⟩ i • (b i).1 := by
      have h1 : (∑ i : Fin (Module.finrank K₁ W), b.repr ⟨L, hL⟩ i • b i : W) = ⟨L, hL⟩ :=
        b.sum_repr ⟨L, hL⟩
      have h2 : (∑ i : Fin (Module.finrank K₁ W), b.repr ⟨L, hL⟩ i • b i : W).1 = L :=
        congrArg Subtype.val h1
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h2.symm
    have hmap_eq : mapVec L =
        ∑ i : Fin (Module.finrank K₁ W), σ (b.repr ⟨L, hL⟩ i) • imgVec i := by
      ext j; dsimp only [mapVec]; conv_lhs => rw [hL_eq]
      simp [imgVec, mapVec, map_sum]
    rw [hmap_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard : (Set.range imgVec).toFinset.card ≤ Module.finrank K₁ W := by
    calc (Set.range imgVec).toFinset.card
        = (Finset.univ.image imgVec).card := by congr 1; ext x; simp
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Module.finrank K₁ W := Fintype.card_fin _
  calc Module.finrank K₂ (directrix (MvPolynomial.map σ.toRingHom G))
      ≤ Module.finrank K₂ W' := Submodule.finrank_mono hdir_le
    _ ≤ Module.finrank K₂ (Submodule.span K₂ (Set.range imgVec)) := Submodule.finrank_mono hW'_le
    _ ≤ (Set.range imgVec).toFinset.card := finrank_span_le_card (Set.range imgVec)
    _ ≤ Module.finrank K₁ W := hcard

/-- `Module.finrank k (directrix F)` is preserved under field isomorphisms `k ≃+* k'`. -/
theorem finrank_directrix_map_ringEquiv {k k' : Type*} [Field k] [Field k'] (e : k ≃+* k')
    (F : MvPolynomial (Fin 3) k) :
    Module.finrank k' (directrix (MvPolynomial.map e.toRingHom F)) =
      Module.finrank k (directrix F) := by
  refine le_antisymm (finrank_directrix_map_ringEquiv_le e F) ?_
  have h2 := finrank_directrix_map_ringEquiv_le e.symm (MvPolynomial.map e.toRingHom F)
  rwa [MvPolynomial.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id k by
    ext x; simp, MvPolynomial.map_id] at h2

/-- Homogeneous degree-`m` lift `P_m` of `initialForm hdim hspan m hf` in
`MvPolynomial (Fin 3) S`. -/
private lemma exists_hom_lift_initialForm [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ} (hf : f ∈ maximalIdeal S ^ m) :
    ∃ P : MvPolynomial (Fin 3) S, P.IsHomogeneous m ∧
      f - eval (paramTuple u v z) P ∈ maximalIdeal S ^ (m + 1) ∧
      MvPolynomial.map (residue S) P = initialForm hdim hspan m hf := by
  classical
  let P_m : MvPolynomial (Fin 3) S :=
    ∑ t ∈ (taylorPoly hdim hspan f (m + 1)).support.filter (fun t ↦ t 0 + t 1 + t 2 = m),
      monomial t ((taylorPoly hdim hspan f (m + 1)).coeff t)
  have hPm_hom : P_m.IsHomogeneous m := fun t ht ↦ by
    dsimp only [P_m] at ht; rw [coeff_sum] at ht
    obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [coeff_monomial] at hrne; split_ifs at hrne with hrt
    · subst hrt
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
        (Finset.mem_filter.mp hr).2
    · exact absurd rfl hrne
  have hsub_m : f - eval (paramTuple u v z) P_m ∈ maximalIdeal S ^ (m + 1) := by
    have hrem := sub_eval_taylorPoly_eq_remainder hdim hspan f (m + 1)
    have hrem_mem := (taylorRemainder hdim hspan f (m + 1)).2
    have hP_eq : eval (paramTuple u v z) (taylorPoly hdim hspan f (m + 1)) =
        eval (paramTuple u v z) P_m := by
      conv_lhs => rw [(taylorPoly hdim hspan f (m + 1)).as_sum]
      dsimp only [P_m]; rw [map_sum, map_sum]
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_
      have hcs_t : taylorCoeff hdim hspan f t ≠ 0 := fun h0 ↦
        mem_support_iff.mp ht (by rw [coeff_taylorPoly]; split_ifs <;> simp [h0])
      have hge_t := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one
        (m : ℚ) f).mp (by rwa [weightedIdeal_one_one_eq_pow, hspan]) t hcs_t
      rw [monomialWeight_def] at hge_t
      have hdeg_t : m ≤ t 0 + t 1 + t 2 :=
        Nat.cast_le.mp (show (m : ℚ) ≤ ((t 0 + t 1 + t 2 : ℕ) : ℚ) by push_cast; linarith)
      have hlt_t : t 0 + t 1 + t 2 < m + 1 := by
        by_contra hge1; exact mem_support_iff.mp ht (by rw [coeff_taylorPoly]; simp [hge1])
      exact absurd (Finset.mem_filter.mpr ⟨ht, by omega⟩) hnot
    rw [← hP_eq, hrem]; exact hrem_mem
  exact ⟨P_m, hPm_hom, hsub_m, (initialForm_eq_of_sub_eval_mem hdim hspan hf hPm_hom hsub_m).symm⟩

/-- Coordinate-invariance of directrix dimension:
`Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf))` does not depend on
the choice of regular system of parameters `(u, v, z)`. -/
theorem finrank_directrix_initialForm_eq_of_span_eq [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z u' v' z' f : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u', v', z'} = maximalIdeal S)
    {m : ℕ} (hf : f ∈ maximalIdeal S ^ m) :
    Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) =
      Module.finrank (ResidueField S) (directrix (initialForm hdim hspan' m hf)) := by
  have hle : ∀ {a b c a' b' c' : S}
      (hs : Ideal.span {a, b, c} = maximalIdeal S)
      (hs' : Ideal.span {a', b', c'} = maximalIdeal S),
      Module.finrank (ResidueField S) (directrix (initialForm hdim hs' m hf)) ≤
        Module.finrank (ResidueField S) (directrix (initialForm hdim hs m hf)) := by
    intro a b c a' b' c' hs hs'
    have hmem_x (i : Fin 3) : paramTuple a b c i ∈ Ideal.span ({a', b', c'} : Set S) := by
      rw [hs', ← hs]; fin_cases i <;> exact Ideal.subset_span (by simp)
    choose r₁ r₂ r₃ hr using fun i ↦ mem_span_triple_iff.mp (hmem_x i)
    let M : Fin 3 → Fin 3 → S := fun i j ↦ ![r₁ i, r₂ i, r₃ i] j
    have hM_eq (i : Fin 3) : ∑ j : Fin 3, M i j * paramTuple a' b' c' j = paramTuple a b c i := by
      rw [Fin.sum_univ_three, paramTuple_zero, paramTuple_one, paramTuple_two]
      simpa [M] using hr i
    obtain ⟨P, hP_hom, hP_sub, hP_map⟩ := exists_hom_lift_initialForm hdim hs hf
    let e_S : MvPolynomial (Fin 3) S →ₐ[S] MvPolynomial (Fin 3) S :=
      aeval (fun i ↦ ∑ j : Fin 3, C (M i j) * X j)
    have he_hom : (e_S P).IsHomogeneous m := by
      rw [P.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs_sup ↦ ?_
      have hs_deg : s 0 + s 1 + s 2 = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
          hP_hom (mem_support_iff.mp hs_sup)
      have hlin_hom (i : Fin 3) :
          (∑ j : Fin 3, C (M i j) * (X j : MvPolynomial (Fin 3) S)).IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (M i j)).mul
            (MvPolynomial.isHomogeneous_X S j)
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      dsimp only [e_S]; simp only [aeval_C, algebraMap_eq, aeval_X]
      have h1 := ((hlin_hom 0).pow (s 0)).mul ((hlin_hom 1).pow (s 1))
      have h2 := h1.mul ((hlin_hom 2).pow (s 2))
      have h3 := (MvPolynomial.isHomogeneous_C (Fin 3) (P.coeff s)).mul h2
      simpa [hs_deg] using h3
    have he_eval : eval (paramTuple a' b' c') (e_S P) = eval (paramTuple a b c) P := by
      dsimp only [e_S]
      have hcomp : (eval (paramTuple a' b' c')).comp
          (aeval (fun i ↦ ∑ j : Fin 3, C (M i j) * X j)).toRingHom =
          eval (paramTuple a b c) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; simp [map_sum, map_mul, hM_eq]
      exact RingHom.congr_fun hcomp P
    have hinit' : initialForm hdim hs' m hf = MvPolynomial.map (residue S) (e_S P) :=
      initialForm_eq_of_sub_eval_mem hdim hs' hf he_hom (by rwa [he_eval])
    have hmap_e : MvPolynomial.map (residue S) (e_S P) =
        aeval (fun i ↦ ∑ j : Fin 3, C (residue S (M i j)) * X j)
          (MvPolynomial.map (residue S) P) := by
      dsimp only [e_S]
      have hcomp : (MvPolynomial.map (residue S)).comp
          (aeval (fun i ↦ ∑ j : Fin 3, C (M i j) * X j)).toRingHom =
          (aeval (fun i ↦ ∑ j : Fin 3, C (residue S (M i j)) * X j)).toRingHom.comp
            (MvPolynomial.map (residue S)) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [algebraMap_eq]
        · intro i; simp [map_sum, map_mul]
      exact RingHom.congr_fun hcomp P
    rw [hinit', hmap_e, hP_map]
    exact finrank_directrix_aeval_linear_le (fun i j ↦ residue S (M i j))
      (initialForm hdim hs m hf)
  exact le_antisymm (hle hspan' hspan) (hle hspan hspan')

/-- Every `d + 1`-th power of the maximal ideal and `Ideal.span {z'}` both lie in
`weightedIdealGT u' v' z' ε ε (d * ε)` for `ε = (d + 1)⁻¹`. -/
private lemma ideal_le_weightedIdealGT_eps [IsLocalRing S'] {u' v' z' : S'}
    (hspan' : Ideal.span {u', v', z'} = maximalIdeal S') (d : ℕ) :
    let ε : ℚ := (((d + 1 : ℕ) : ℚ))⁻¹
    Ideal.span {z'} ≤ weightedIdealGT u' v' z' ε ε ((d : ℚ) * ε) ∧
    maximalIdeal S' ^ (d + 1) ≤ weightedIdealGT u' v' z' ε ε ((d : ℚ) * ε) := by
  intro ε
  have hd1_pos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hε_pos : 0 < ε := inv_pos.mpr hd1_pos
  have hde_lt1 : (d : ℚ) * ε < 1 := by
    dsimp only [ε]; rw [← div_eq_mul_inv, div_lt_one hd1_pos]
    exact_mod_cast Nat.lt_succ_self d
  have hz_le : Ideal.span {z'} ≤ weightedIdealGT u' v' z' ε ε ((d : ℚ) * ε) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨0, 0, 1, by simpa using hde_lt1, by simp⟩
  have hm_le : maximalIdeal S' ^ (d + 1) ≤ weightedIdealGT u' v' z' ε ε ((d : ℚ) * ε) := by
    rw [← hspan', ← weightedIdeal_one_one_eq_pow u' v' z' (d + 1)]
    refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
    refine monomial_mem_weightedIdealGT u' v' z' ?_
    have hε_le1 : ε ≤ 1 := by
      dsimp only [ε]; exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos d))
    have h1 : ((d + 1 : ℕ) : ℚ) * ε ≤ (i : ℚ) * ε + (j : ℚ) * ε + (l : ℚ) * ε := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
    have h2 : (l : ℚ) * ε ≤ (l : ℚ) := by
      nlinarith [Nat.cast_nonneg (α := ℚ) l]
    have h3 : ((d + 1 : ℕ) : ℚ) * ε = 1 := mul_inv_cancel₀ hd1_pos.ne'
    linarith
  exact ⟨hz_le, hm_le⟩

/-- For any polynomial `P` in `(u', v', z')`, its `z' = 0` truncation matches `P` modulo
`Ideal.span {z'}`. -/
private lemma eval_sub_trunc_z_mem_span {u' v' z' : S'} (P : MvPolynomial (Fin 3) S') :
    eval (paramTuple u' v' z') P - eval ![u', v', 0] P ∈ Ideal.span {z'} := by
  classical
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun s _ ↦ ?_
  rw [eval_monomial, eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three, paramTuple_zero, paramTuple_one, paramTuple_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  cases h2 : s 2 with
  | zero => simp
  | succ k =>
    rw [zero_pow (Nat.succ_ne_zero k), mul_zero, mul_zero, sub_zero, pow_succ]
    rw [show P.coeff s * (u' ^ s 0 * v' ^ s 1 * (z' ^ k * z')) =
        (P.coeff s * u' ^ s 0 * v' ^ s 1 * z' ^ k) * z' by ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- **Directrix-Dimension Monotonicity and Transverse Curve Obstruction at `dim Dir = 2` Point
Steps**: Under a `z`-chart point blowup `φ u = z' * (u' + φ c₁)`, `φ v = z' * (v' + φ c₂)`,
`φ z = z'` with surjective residue-field map, `φ f = u_f * z'^m * f'` (`u_f` a unit),
`f ∈ 𝔪^m`, `f' ∈ (𝔪')^m`, and `Module.finrank (ResidueField S) (directrix (initialForm f)) = 2`:
1. `2 ≤ Module.finrank (ResidueField S') (directrix (initialForm f'))`, AND
2. For every `g ∈ maximalIdeal S'`, `f' ∉ Ideal.span {z', g} ^ m`. -/
theorem finrank_directrix_pointBlowup_ge_two_of_eq_two
    [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ]
    (hsurj : Function.Surjective (ResidueField.map φ))
    {c₁ c₂ : S} (hφu : φ u = z' * (u' + φ c₁)) (hφv : φ v = z' * (v' + φ c₂)) (hφz : φ z = z')
    {m : ℕ} {f : S} {f' : S'} {u_f : S'ˣ}
    (hf : f ∈ maximalIdeal S ^ m) (hf' : f' ∈ maximalIdeal S' ^ m)
    (hf_eq : φ f = (u_f : S') * z' ^ m * f')
    (hdir2 : Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) = 2) :
    2 ≤ Module.finrank (ResidueField S') (directrix (initialForm hdim' hspan' m hf')) ∧
    ∀ g ∈ maximalIdeal S', f' ∉ Ideal.span {z', g} ^ m := by
  classical
  let u₀ : S := u - c₁ * z
  let v₀ : S := v - c₂ * z
  have hspan₀ : Ideal.span {u₀, v₀, z} = maximalIdeal S := by
    rw [← hspan]; apply le_antisymm <;> rw [Ideal.span_le]
    · rintro x (hx | hx | hx)
      · rw [hx]; exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c₁ (Ideal.subset_span (by simp)))
      · rw [hx]; exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c₂ (Ideal.subset_span (by simp)))
      · rw [hx]; exact Ideal.subset_span (by simp)
    · rintro x (hx | hx | hx)
      · rw [hx, show u = u₀ + c₁ * z by dsimp only [u₀]; ring]
        exact add_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c₁ (Ideal.subset_span (by simp)))
      · rw [hx, show v = v₀ + c₂ * z by dsimp only [v₀]; ring]
        exact add_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c₂ (Ideal.subset_span (by simp)))
      · rw [hx]; exact Ideal.subset_span (by simp)
  have hφu₀ : φ u₀ = z' * u' := by
    dsimp only [u₀]; rw [map_sub, map_mul, hφu, hφz]; ring
  have hφv₀ : φ v₀ = z' * v' := by
    dsimp only [v₀]; rw [map_sub, map_mul, hφv, hφz]; ring
  have hdir₀ : Module.finrank (ResidueField S) (directrix (initialForm hdim hspan₀ m hf)) = 2 := by
    rw [← finrank_directrix_initialForm_eq_of_span_eq hdim hspan hspan₀ hf]; exact hdir2
  obtain ⟨P₀, hP₀_hom, hP₀_sub, hP₀_map⟩ := exists_hom_lift_initialForm hdim hspan₀ hf
  obtain ⟨P', hP'_hom, hP'_sub, hP'_map⟩ := exists_hom_lift_initialForm hdim' hspan' hf'
  have hφm : (maximalIdeal S).map φ ≤ Ideal.span {z'} := by
    rw [← hspan₀, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, (rfl | rfl | rfl), rfl⟩
    · rw [hφu₀]; exact Ideal.mul_mem_right u' _ (Ideal.subset_span rfl)
    · rw [hφv₀]; exact Ideal.mul_mem_right v' _ (Ideal.subset_span rfl)
    · rw [hφz]; exact Ideal.subset_span rfl
  have hφ_sub : φ (f - eval (paramTuple u₀ v₀ z) P₀) ∈ Ideal.span {z'} ^ (m + 1) :=
    pow_le_pow_left' hφm (m + 1) (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ hP₀_sub)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hφ_sub
  obtain ⟨r_z, hr_z⟩ := hφ_sub
  have hz'_ne : z' ≠ 0 := (prime_param_of_span_eq_maximalIdeal hdim' hspan').ne_zero
  have hP₀_pull : φ (eval (paramTuple u₀ v₀ z) P₀) =
      z' ^ m * eval ![u', v', 1] (MvPolynomial.map φ P₀) := by
    conv_lhs => rw [P₀.as_sum]
    conv_rhs => rw [P₀.as_sum]
    rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_deg : s 0 + s 1 + s 2 = m := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
        hP₀_hom (mem_support_iff.mp hs)
    rw [map_monomial, eval_monomial, eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three, paramTuple_zero, paramTuple_one, paramTuple_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one,
      map_mul, map_pow, hφu₀, hφv₀, hφz, mul_pow]
    have hzpow : z' ^ s 0 * z' ^ s 1 * z' ^ s 2 = z' ^ m := by
      rw [← pow_add, ← pow_add, hs_deg]
    linear_combination φ (P₀.coeff s) * u' ^ s 0 * v' ^ s 1 * hzpow
  have hdiff_z' :
      (u_f : S') * f' - eval ![u', v', 1] (MvPolynomial.map φ P₀) ∈ Ideal.span {z'} := by
    rw [Ideal.mem_span_singleton]; refine ⟨r_z, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero m hz'_ne)
    have h1 : φ (f - eval (paramTuple u₀ v₀ z) P₀) =
        z' ^ m * ((u_f : S') * f' - eval ![u', v', 1] (MvPolynomial.map φ P₀)) := by
      rw [map_sub, hf_eq, hP₀_pull]; ring
    rw [← h1, hr_z, pow_succ]; ring
  -- Step 1: By induction on `d < m`, every `s ∈ F₀.support` with `s 0 + s 1 = d` has coeff 0.
  have hres_comm : ∀ s : S, residue S' (φ s) = ResidueField.map φ (residue S s) := fun _ ↦ rfl
  have hF₀_no_z : ∀ d : ℕ, d < m → ∀ s : Fin 3 →₀ ℕ, s 0 + s 1 = d →
      (initialForm hdim hspan₀ m hf).coeff s = 0 := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdm
      let ε : ℚ := (((d + 1 : ℕ) : ℚ))⁻¹
      have hε_pos : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos d))
      obtain ⟨hz_le, hm_le⟩ := ideal_le_weightedIdealGT_eps hspan' d
      let Q_d : MvPolynomial (Fin 3) S' :=
        ∑ s ∈ P₀.support.filter (fun s ↦ s 0 + s 1 = d),
          monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) (φ (P₀.coeff s))
      have hQd_hom : IsWeightedHomogeneous3 ε ε ((d : ℚ) * ε) Q_d := by
        intro t ht
        have hne : Q_d.coeff t ≠ 0 := mem_support_iff.mp ht
        dsimp only [Q_d] at hne; rw [coeff_sum] at hne
        obtain ⟨s, hs, hne_s⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [coeff_monomial] at hne_s; split_ifs at hne_s with hst
        · subst hst; rw [monomialWeight_def]
          have h0 : (Finsupp.single (0 : Fin 3) (s 0) + Finsupp.single (1 : Fin 3) (s 1)) 0 = s 0 :=
            by simp
          have h1 : (Finsupp.single (0 : Fin 3) (s 0) + Finsupp.single (1 : Fin 3) (s 1)) 1 = s 1 :=
            by simp
          have h2 : (Finsupp.single (0 : Fin 3) (s 0) + Finsupp.single (1 : Fin 3) (s 1)) 2 = 0 :=
            by simp
          rw [h0, h1, h2, Nat.cast_zero, add_zero, ← add_mul, ← Nat.cast_add,
            (Finset.mem_filter.mp hs).2]
        · exact absurd rfl hne_s
      have hQd_in_gt : 0 - eval (paramTuple u' v' z') Q_d ∈
          weightedIdealGT u' v' z' ε ε ((d : ℚ) * ε) := by
        have hf'_in_gt : (u_f : S') * f' ∈ weightedIdealGT u' v' z' ε ε ((d : ℚ) * ε) :=
          hm_le (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega : d + 1 ≤ m) hf'))
        have hev_in_gt : eval ![u', v', 1] (MvPolynomial.map φ P₀) ∈
            weightedIdealGT u' v' z' ε ε ((d : ℚ) * ε) := by
          have := sub_mem hf'_in_gt (hz_le hdiff_z'); simpa using this
        have hrest_eq : eval ![u', v', 1] (MvPolynomial.map φ P₀) -
            eval (paramTuple u' v' z') Q_d =
            ∑ s ∈ P₀.support.filter (fun s ↦ ¬ s 0 + s 1 = d),
              eval ![u', v', 1] (MvPolynomial.map φ (monomial s (P₀.coeff s))) := by
          conv_lhs => rw [P₀.as_sum]
          rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not P₀.support
            (fun s ↦ s 0 + s 1 = d)]
          have hpart : ∑ s ∈ P₀.support.filter (fun s ↦ s 0 + s 1 = d),
              eval ![u', v', 1] (MvPolynomial.map φ (monomial s (P₀.coeff s))) =
              eval (paramTuple u' v' z') Q_d := by
            dsimp only [Q_d]; rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [map_monomial, eval_monomial, eval_monomial,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_three, Fin.prod_univ_three, paramTuple_zero, paramTuple_one,
              paramTuple_two]
            simp
          rw [hpart, add_sub_cancel_left]
        have hrest_in_gt : eval ![u', v', 1] (MvPolynomial.map φ P₀) -
            eval (paramTuple u' v' z') Q_d ∈ weightedIdealGT u' v' z' ε ε ((d : ℚ) * ε) := by
          rw [hrest_eq]
          refine Ideal.sum_mem _ fun s hs ↦ ?_
          have hsf := Finset.mem_filter.mp hs
          rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
          by_cases hlt : s 0 + s 1 < d
          · have hF0 : (initialForm hdim hspan₀ m hf).coeff s = 0 := ih _ hlt (by omega) s rfl
            rw [← hP₀_map, coeff_map] at hF0
            have hmem_m : P₀.coeff s ∈ maximalIdeal S := (residue_eq_zero_iff _).mp hF0
            have hφ_in : φ (P₀.coeff s) ∈ Ideal.span {z'} :=
              hφm (Ideal.mem_map_of_mem φ hmem_m)
            exact Ideal.mul_mem_right _ _ (hz_le hφ_in)
          · have hge : d + 1 ≤ s 0 + s 1 := by omega
            have hmon : u' ^ s 0 * v' ^ s 1 = u' ^ s 0 * v' ^ s 1 * z' ^ 0 := by simp
            rw [hmon]; refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u' v' z' ?_)
            rw [Nat.cast_zero, add_zero, ← add_mul, ← Nat.cast_add]
            exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : d < s 0 + s 1)) hε_pos
        rw [zero_sub]; exact neg_mem (by simpa using sub_mem hev_in_gt hrest_in_gt)
      have hQd_map0 : MvPolynomial.map (residue S') Q_d = 0 := by
        have hwin := weightedInitialForm_eq_of_sub_mem hdim' hspan' hε_pos hε_pos
          ((d : ℚ) * ε) (zero_mem _) hQd_hom hQd_in_gt
        have h0_hom : IsWeightedHomogeneous3 ε ε ((d : ℚ) * ε) (0 : MvPolynomial (Fin 3) S') :=
          fun _ hs ↦ by simp at hs
        have h0_win := weightedInitialForm_eq_of_sub_mem hdim' hspan' hε_pos hε_pos
          ((d : ℚ) * ε) (zero_mem _) h0_hom (by simp)
        rw [h0_win, map_zero] at hwin; exact hwin.symm
      intro s hs_sum
      by_cases hs_deg : s 0 + s 1 + s 2 = m
      · have hc := congrArg (fun p : MvPolynomial (Fin 3) (ResidueField S') ↦
            p.coeff (Finsupp.single (0 : Fin 3) (s 0) + Finsupp.single (1 : Fin 3) (s 1))) hQd_map0
        rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
        dsimp only [Q_d] at hc; rw [coeff_sum] at hc
        have huniq : ∀ t ∈ P₀.support.filter (fun t ↦ t 0 + t 1 = d),
            Finsupp.single (0 : Fin 3) (t 0) + Finsupp.single (1 : Fin 3) (t 1) =
              Finsupp.single (0 : Fin 3) (s 0) + Finsupp.single (1 : Fin 3) (s 1) → t = s := by
          intro t ht heq
          have ht_deg : t 0 + t 1 + t 2 = m := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
              hP₀_hom (mem_support_iff.mp (Finset.mem_filter.mp ht).1)
          have h0 : t 0 = s 0 := by
            have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) heq; simpa using this
          have h1 : t 1 = s 1 := by
            have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 1) heq; simpa using this
          ext i; fin_cases i
          · exact h0
          · exact h1
          · change t 2 = s 2; omega
        have hsum_val : (∑ t ∈ P₀.support.filter (fun t ↦ t 0 + t 1 = d),
            (monomial (Finsupp.single (0 : Fin 3) (t 0) + Finsupp.single (1 : Fin 3) (t 1))
              (φ (P₀.coeff t))).coeff
              (Finsupp.single (0 : Fin 3) (s 0) + Finsupp.single (1 : Fin 3) (s 1))) =
            φ (P₀.coeff s) := by
          by_cases hsm : s ∈ P₀.support
          · rw [Finset.sum_eq_single s]
            · rw [coeff_monomial]; simp
            · intro t ht hts; rw [coeff_monomial]
              exact ite_eq_right_iff.mpr fun h ↦ absurd (huniq t ht h) hts
            · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hsm, hs_sum⟩) hnot
          · rw [Finset.sum_eq_zero fun t ht ↦ by
              rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun h ↦ absurd (huniq t ht h ▸
                (Finset.mem_filter.mp ht).1) hsm, notMem_support_iff.mp hsm, map_zero]
        rw [hsum_val, hres_comm] at hc
        rw [← hP₀_map, coeff_map]
        exact (ResidueField.map φ).injective (by rwa [map_zero])
      · by_contra hne
        have hhom := initialForm_isHomogeneous hdim hspan₀ m hf hne
        have hsum : s 0 + s 1 + s 2 = m := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hhom
        exact hs_deg hsum
  -- Step 2: Compare `weightedInitialForm (ε_m, ε_m) (m * ε_m)` of `(u_f : S') * f'`.
  let εm : ℚ := (((m + 1 : ℕ) : ℚ))⁻¹
  have hεm_pos : 0 < εm := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
  obtain ⟨hz_m, hm_m⟩ := ideal_le_weightedIdealGT_eps hspan' m
  have hf'_wm : (u_f : S') * f' ∈ weightedIdeal u' v' z' εm εm ((m : ℚ) * εm) := by
    rw [← hspan', ← weightedIdeal_one_one_eq_pow u' v' z' m] at hf'
    refine Ideal.mul_mem_left _ _ ((Ideal.span_le.mpr ?_) hf')
    rintro _ ⟨i, j, l, hge, rfl⟩
    refine monomial_mem_weightedIdeal u' v' z' ?_
    have hεm_le1 : εm ≤ 1 := by
      dsimp only [εm]; exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos m))
    have h1 : (m : ℚ) * εm ≤ (i : ℚ) * εm + (j : ℚ) * εm + (l : ℚ) * εm := by
      rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hεm_pos.le
    have h2 : (l : ℚ) * εm ≤ (l : ℚ) := by nlinarith [Nat.cast_nonneg (α := ℚ) l]
    linarith
  let P₀_top : MvPolynomial (Fin 3) S' :=
    ∑ s ∈ P₀.support.filter (fun s ↦ s 2 = 0), monomial s (φ (P₀.coeff s))
  have hP₀_top_hom : IsWeightedHomogeneous3 εm εm ((m : ℚ) * εm) P₀_top := by
    intro s hs
    have hne : P₀_top.coeff s ≠ 0 := mem_support_iff.mp hs
    dsimp only [P₀_top] at hne; rw [coeff_sum] at hne
    obtain ⟨t, ht, hne_t⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_monomial] at hne_t; split_ifs at hne_t with hts
    · subst hts
      have ht_f := Finset.mem_filter.mp ht
      have ht_deg : t 0 + t 1 + t 2 = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
          hP₀_hom (mem_support_iff.mp ht_f.1)
      rw [monomialWeight_def, ht_f.2, Nat.cast_zero, add_zero, ← add_mul, ← Nat.cast_add]
      have : t 0 + t 1 = m := by omega
      rw [this]
    · exact absurd rfl hne_t
  have hP₀_top_sub : (u_f : S') * f' - eval (paramTuple u' v' z') P₀_top ∈
      weightedIdealGT u' v' z' εm εm ((m : ℚ) * εm) := by
    have hrest_eq : eval ![u', v', 1] (MvPolynomial.map φ P₀) - eval (paramTuple u' v' z') P₀_top =
        ∑ s ∈ P₀.support.filter (fun s ↦ ¬ s 2 = 0),
          eval ![u', v', 1] (MvPolynomial.map φ (monomial s (P₀.coeff s))) := by
      conv_lhs => rw [P₀.as_sum]
      rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not P₀.support (fun s ↦ s 2 = 0)]
      have hpart : ∑ s ∈ P₀.support.filter (fun s ↦ s 2 = 0),
          eval ![u', v', 1] (MvPolynomial.map φ (monomial s (P₀.coeff s))) =
          eval (paramTuple u' v' z') P₀_top := by
        dsimp only [P₀_top]; rw [map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs2 : s 2 = 0 := (Finset.mem_filter.mp hs).2
        rw [map_monomial, eval_monomial, eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, Fin.prod_univ_three, paramTuple_zero, paramTuple_one,
          paramTuple_two]
        simp [hs2]
      rw [hpart, add_sub_cancel_left]
    have hrest : eval ![u', v', 1] (MvPolynomial.map φ P₀) - eval (paramTuple u' v' z') P₀_top ∈
        weightedIdealGT u' v' z' εm εm ((m : ℚ) * εm) := by
      rw [hrest_eq]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      have hsf := Finset.mem_filter.mp hs
      have hs_deg : s 0 + s 1 + s 2 = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
          hP₀_hom (mem_support_iff.mp hsf.1)
      have hF0 : (initialForm hdim hspan₀ m hf).coeff s = 0 :=
        hF₀_no_z (s 0 + s 1) (by omega) s rfl
      rw [← hP₀_map, coeff_map] at hF0
      have hφ_in : φ (P₀.coeff s) ∈ Ideal.span {z'} :=
        hφm (Ideal.mem_map_of_mem φ ((residue_eq_zero_iff _).mp hF0))
      rw [map_monomial, eval_monomial]
      exact Ideal.mul_mem_right _ _ (hz_m hφ_in)
    rw [show (u_f : S') * f' - eval (paramTuple u' v' z') P₀_top =
        ((u_f : S') * f' - eval ![u', v', 1] (MvPolynomial.map φ P₀)) +
        (eval ![u', v', 1] (MvPolynomial.map φ P₀) - eval (paramTuple u' v' z') P₀_top) by ring]
    exact add_mem (hz_m hdiff_z') hrest
  let P'_top : MvPolynomial (Fin 3) S' :=
    ∑ s ∈ P'.support.filter (fun s ↦ s 2 = 0), monomial s ((u_f : S') * P'.coeff s)
  have hP'_top_hom : IsWeightedHomogeneous3 εm εm ((m : ℚ) * εm) P'_top := by
    intro s hs
    have hne : P'_top.coeff s ≠ 0 := mem_support_iff.mp hs
    dsimp only [P'_top] at hne; rw [coeff_sum] at hne
    obtain ⟨t, ht, hne_t⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_monomial] at hne_t; split_ifs at hne_t with hts
    · subst hts
      have ht_f := Finset.mem_filter.mp ht
      have ht_deg : t 0 + t 1 + t 2 = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
          hP'_hom (mem_support_iff.mp ht_f.1)
      rw [monomialWeight_def, ht_f.2, Nat.cast_zero, add_zero, ← add_mul, ← Nat.cast_add]
      have : t 0 + t 1 = m := by omega
      rw [this]
    · exact absurd rfl hne_t
  have hP'_top_sub : (u_f : S') * f' - eval (paramTuple u' v' z') P'_top ∈
      weightedIdealGT u' v' z' εm εm ((m : ℚ) * εm) := by
    have hev_top : eval (paramTuple u' v' z') P'_top = (u_f : S') * eval ![u', v', 0] P' := by
      conv_rhs => rw [P'.as_sum, map_sum, Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not P'.support (fun s ↦ s 2 = 0)]
      have h0 : ∑ s ∈ P'.support.filter (fun s ↦ ¬ s 2 = 0),
          (u_f : S') * eval ![u', v', 0] (monomial s (P'.coeff s)) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hs2 : s 2 ≠ 0 := (Finset.mem_filter.mp hs).2
          rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp [zero_pow hs2]
      rw [h0, add_zero]; dsimp only [P'_top]; rw [map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs2 : s 2 = 0 := (Finset.mem_filter.mp hs).2
      rw [eval_monomial, eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, Fin.prod_univ_three, paramTuple_zero, paramTuple_one, paramTuple_two]
      simp [hs2, mul_assoc]
    rw [hev_top, show (u_f : S') * f' - (u_f : S') * eval ![u', v', 0] P' =
        (u_f : S') * (f' - eval (paramTuple u' v' z') P') +
        (u_f : S') * (eval (paramTuple u' v' z') P' - eval ![u', v', 0] P') by ring]
    exact add_mem (Ideal.mul_mem_left _ _ (hm_m hP'_sub))
      (Ideal.mul_mem_left _ _ (hz_m (eval_sub_trunc_z_mem_span P')))
  have hwin_eq : MvPolynomial.map (residue S') P'_top = MvPolynomial.map (residue S') P₀_top := by
    rw [← weightedInitialForm_eq_of_sub_mem hdim' hspan' hεm_pos hεm_pos ((m : ℚ) * εm) hf'_wm
        hP'_top_hom hP'_top_sub,
      weightedInitialForm_eq_of_sub_mem hdim' hspan' hεm_pos hεm_pos ((m : ℚ) * εm) hf'_wm
        hP₀_top_hom hP₀_top_sub]
  have hmap_P₀_top : MvPolynomial.map (residue S') P₀_top =
      MvPolynomial.map (ResidueField.map φ) (initialForm hdim hspan₀ m hf) := by
    ext s; rw [coeff_map, coeff_map]; dsimp only [P₀_top]; rw [coeff_sum]
    by_cases hs2 : s 2 = 0
    · by_cases hsm : s ∈ P₀.support
      · rw [Finset.sum_eq_single s (fun t _ hts ↦ by rw [coeff_monomial]; simp [hts])
          (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hsm, hs2⟩) h), coeff_monomial,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hres_comm, ← hP₀_map, coeff_map]
      · rw [Finset.sum_eq_zero fun t ht ↦ by
          rw [coeff_monomial]; simp [show t ≠ s from fun h ↦ hsm (h ▸ (Finset.mem_filter.mp ht).1)],
          map_zero, ← hP₀_map, coeff_map, notMem_support_iff.mp hsm, map_zero, map_zero]
    · rw [Finset.sum_eq_zero fun t ht ↦ by
        rw [coeff_monomial]; simp [show t ≠ s from fun h ↦ hs2 (h ▸ (Finset.mem_filter.mp ht).2)],
        map_zero]
      by_cases hdeg : s 0 + s 1 + s 2 = m
      · rw [hF₀_no_z (s 0 + s 1) (by omega) s rfl, map_zero]
      · by_cases h0 : (initialForm hdim hspan₀ m hf).coeff s = 0
        · rw [h0, map_zero]
        · exfalso; apply hdeg
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
            initialForm_isHomogeneous hdim hspan₀ m hf h0
  let proj01 : MvPolynomial (Fin 3) (ResidueField S') →ₐ[ResidueField S']
      MvPolynomial (Fin 3) (ResidueField S') :=
    aeval (fun i ↦ ∑ j : Fin 3, C (if i = j ∧ i ≠ 2 then (1 : ResidueField S') else 0) * X j)
  have hproj01_eq : proj01 = aeval ![X 0, X 1, (0 : MvPolynomial (Fin 3) (ResidueField S'))] := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
      simp [proj01, Fin.sum_univ_three]
  have hmap_P'_top : MvPolynomial.map (residue S') P'_top =
      C (residue S' (u_f : S')) * proj01 (initialForm hdim' hspan' m hf') := by
    rw [hproj01_eq, ← hP'_map]
    conv_rhs => rw [P'.as_sum]
    dsimp only [P'_top]; rw [map_sum, map_sum, map_sum, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not P'.support (fun s ↦ s 2 = 0)]
    have h0 : ∑ s ∈ P'.support.filter (fun s ↦ ¬ s 2 = 0),
        C (residue S' (u_f : S')) *
          (aeval ![X 0, X 1, (0 : MvPolynomial (Fin 3) (ResidueField S'))])
            (MvPolynomial.map (residue S') (monomial s (P'.coeff s))) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hs2 : s 2 ≠ 0 := (Finset.mem_filter.mp hs).2
        rw [map_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three]
        simp [map_mul, map_pow, zero_pow hs2]
    rw [h0, add_zero]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs2 : s 2 = 0 := (Finset.mem_filter.mp hs).2
    rw [map_monomial, map_monomial, monomial_eq, monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    simp [map_mul, map_pow, algebraMap_eq, hs2, mul_assoc]
  have hdir_proj : Module.finrank (ResidueField S')
      (directrix (proj01 (initialForm hdim' hspan' m hf'))) = 2 := by
    have hres_u : residue S' (u_f : S') ≠ 0 :=
      fun h0 ↦ (mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp h0) (Units.isUnit u_f)
    have hbij : Function.Bijective (ResidueField.map φ) := ⟨(ResidueField.map φ).injective, hsurj⟩
    let eqv : ResidueField S ≃+* ResidueField S' := RingEquiv.ofBijective (ResidueField.map φ) hbij
    have h1 := finrank_directrix_C_mul hres_u (proj01 (initialForm hdim' hspan' m hf'))
    rw [← hmap_P'_top, hwin_eq, hmap_P₀_top] at h1
    rw [← h1]
    change Module.finrank (ResidueField S')
        (directrix (MvPolynomial.map eqv.toRingHom (initialForm hdim hspan₀ m hf))) = 2
    rw [finrank_directrix_map_ringEquiv eqv, hdir₀]
  refine ⟨?_, ?_⟩
  · calc 2 = Module.finrank (ResidueField S')
          (directrix (proj01 (initialForm hdim' hspan' m hf'))) := hdir_proj.symm
      _ ≤ Module.finrank (ResidueField S')
          (directrix (initialForm hdim' hspan' m hf')) := finrank_directrix_aeval_linear_le _ _
  · intro g hg hmem_pow
    rw [← hspan', mem_span_triple_iff] at hg
    obtain ⟨a_g, b_g, c_g, hg_eq⟩ := hg
    let g₀ : S' := a_g * u' + b_g * v'
    have hpow_le : ∀ k : ℕ, Ideal.span {z', g} ^ k ≤ Ideal.span {z'} ⊔ Ideal.span {g₀ ^ k} := by
      intro k; induction k with
      | zero =>
        rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.span_singleton_one, sup_top_eq]
      | succ k ih =>
        rw [pow_succ, Ideal.mul_le]; intro x hx y hy
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp (ih hx)
        rw [Ideal.mem_span_pair] at hy
        obtain ⟨y₁, y₂, rfl⟩ := hy
        rw [Ideal.mem_span_singleton] at hx₂
        obtain ⟨r, rfl⟩ := hx₂
        have hg_g0 : g = g₀ + c_g * z' := by dsimp only [g₀]; linear_combination -hg_eq
        rw [hg_g0, show (x₁ + g₀ ^ k * r) * (y₁ * z' + y₂ * (g₀ + c_g * z')) =
            (x₁ * (y₁ * z' + y₂ * (g₀ + c_g * z')) + g₀ ^ k * r * (y₁ + y₂ * c_g) * z') +
            (r * y₂) * g₀ ^ (k + 1) by rw [pow_succ]; ring]
        exact add_mem (Ideal.mem_sup_left (add_mem (Ideal.mul_mem_right _ _ hx₁)
          (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    obtain ⟨x_z, hx_z, x_g, hx_g, hfg_eq⟩ := Submodule.mem_sup.mp (hpow_le m hmem_pow)
    rw [Ideal.mem_span_singleton] at hx_g
    obtain ⟨r_g, rfl⟩ := hx_g
    let L_S : MvPolynomial (Fin 3) S' := C a_g * X 0 + C b_g * X 1
    let Q_g : MvPolynomial (Fin 3) S' := C ((u_f : S') * r_g) * L_S ^ m
    have hQ_g_hom : IsWeightedHomogeneous3 εm εm ((m : ℚ) * εm) Q_g := by
      have hL : IsWeightedHomogeneous3 εm εm εm L_S := by
        intro s hs; dsimp only [L_S] at hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
        · have hne : (C a_g * X (0 : Fin 3) : MvPolynomial (Fin 3) S').coeff s ≠ 0 :=
            mem_support_iff.mp h1
          rw [coeff_C_mul, coeff_X] at hne
          have hs0 : s = Finsupp.single 0 1 := by
            by_contra h
            exact hne (by rw [ite_eq_right_iff.mpr fun he ↦ absurd he.symm h, mul_zero])
          subst hs0; simp [monomialWeight_def]
        · have hne : (C b_g * X (1 : Fin 3) : MvPolynomial (Fin 3) S').coeff s ≠ 0 :=
            mem_support_iff.mp h2
          rw [coeff_C_mul, coeff_X] at hne
          have hs1 : s = Finsupp.single 1 1 := by
            by_contra h
            exact hne (by rw [ite_eq_right_iff.mpr fun he ↦ absurd he.symm h, mul_zero])
          subst hs1; simp [monomialWeight_def]
      have hLpow : ∀ k : ℕ, IsWeightedHomogeneous3 εm εm ((k : ℚ) * εm) (L_S ^ k) := fun k ↦ by
        induction k with
        | zero =>
          intro s hs; rw [pow_zero] at hs
          have : s = 0 := by
            by_contra hne
            exact mem_support_iff.mp hs (by
              rw [coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
          subst this; simp [monomialWeight_def]
        | succ k ih =>
          rw [pow_succ]; intro s hs
          obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
          rw [monomialWeight_add, ih t₁ ht₁, hL t₂ ht₂, Nat.cast_succ, add_mul, one_mul]
      intro s hs
      obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
      have ht1 : t₁ = 0 := by
        by_contra hne
        exact mem_support_iff.mp ht₁ (by
          rw [coeff_C]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
      subst ht1; simpa using hLpow m t₂ ht₂
    have hQ_g_sub : (u_f : S') * f' - eval (paramTuple u' v' z') Q_g ∈
        weightedIdealGT u' v' z' εm εm ((m : ℚ) * εm) := by
      have hev : eval (paramTuple u' v' z') Q_g = (u_f : S') * (g₀ ^ m * r_g) := by
        dsimp only [Q_g, L_S, g₀]; simp [map_mul, map_pow, map_add]; ring
      rw [hev, ← hfg_eq, show (u_f : S') * (x_z + g₀ ^ m * r_g) - (u_f : S') * (g₀ ^ m * r_g) =
        (u_f : S') * x_z by ring]
      exact Ideal.mul_mem_left _ _ (hz_m hx_z)
    have hwin_g : MvPolynomial.map (residue S') P'_top = MvPolynomial.map (residue S') Q_g := by
      rw [← weightedInitialForm_eq_of_sub_mem hdim' hspan' hεm_pos hεm_pos ((m : ℚ) * εm) hf'_wm
          hP'_top_hom hP'_top_sub,
        weightedInitialForm_eq_of_sub_mem hdim' hspan' hεm_pos hεm_pos ((m : ℚ) * εm) hf'_wm
          hQ_g_hom hQ_g_sub]
    let L_vec : Fin 3 → ResidueField S' := ![residue S' a_g, residue S' b_g, 0]
    have hmap_Qg : MvPolynomial.map (residue S') Q_g =
        C (residue S' ((u_f : S') * r_g)) * (lipLinF L_vec) ^ m := by
      dsimp only [Q_g, L_S]; rw [linForm_eq]
      simp [L_vec, map_mul, map_pow, map_add, Fin.sum_univ_three]
    have hres_u : residue S' (u_f : S') ≠ 0 :=
      fun h0 ↦ (mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp h0) (Units.isUnit u_f)
    have hdir_le1 : Module.finrank (ResidueField S')
        (directrix (MvPolynomial.map (residue S') P'_top)) ≤ 1 := by
      rw [hwin_g, hmap_Qg]
      let W : Submodule (ResidueField S') (Fin 3 → ResidueField S') :=
        Submodule.span (ResidueField S') {L_vec}
      have hmemW : C (residue S' ((u_f : S') * r_g)) * (lipLinF L_vec) ^ m ∈
          Algebra.adjoin (ResidueField S') (lipLinF '' (W : Set _)) := by
        rw [← algebraMap_eq]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.pow_mem _
            (Algebra.subset_adjoin (Set.mem_image_of_mem lipLinF (Submodule.subset_span rfl))) m)
      have hdir_le : directrix (C (residue S' ((u_f : S') * r_g)) * (lipLinF L_vec) ^ m) ≤ W :=
        (mem_adjoin_linForm_iff _ W).mp hmemW
      calc Module.finrank (ResidueField S')
            (directrix (C (residue S' ((u_f : S') * r_g)) * (lipLinF L_vec) ^ m))
          ≤ Module.finrank (ResidueField S') W := Submodule.finrank_mono hdir_le
        _ ≤ ({L_vec} : Set (Fin 3 → ResidueField S')).toFinset.card :=
          finrank_span_le_card ({L_vec} : Set _)
        _ = 1 := by simp
    rw [hmap_P'_top, finrank_directrix_C_mul hres_u, hdir_proj] at hdir_le1
    omega

end AlgebraicGeometry
