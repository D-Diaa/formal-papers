module

public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.OrbitalCosetCount

/-!
# Miniscule Double-Coset Criterion and Exact Miniscule Orbital Counts

For a discrete valuation ring `𝒪` with finite residue field of cardinality `q ≥ 2`, fraction field
`F`, and uniformizer `ϖ`, this module establishes the elementary matrix characterization of the
`k`-th miniscule double coset `K_n ϖ^(ω_k) K_n` (`0 ≤ k ≤ n`), proves that its nonvanishing
unipotent orbital fibers occur precisely at subset-indicator coweights `1_S` with `|S| = k`, and
proves the exact orbital coset count `|𝒪_{1_S}(ϖ^(ω_{|S|}))| = q ^ A(S)` under standard Lean axioms.

## Main declarations

* `SphericalHecke.mem_miniscule_doubleCoset_iff`
* `SphericalHecke.exists_finset_of_mem_miniscule_doubleCoset`
* `SphericalHecke.natCard_unipotentOrbitalSet_miniscule`
* `SphericalHecke.minisculeOrbitalSet`, `SphericalHecke.minisculeOrbitalSet_eq`
* `SphericalHecke.padicPrime_miniscule_orbital_card`,
  `SphericalHecke.padicTwo_miniscule_orbital_card`,
  `SphericalHecke.padicThree_miniscule_orbital_card`
-/

@[expose] public section

noncomputable section

open Finset Pointwise

namespace SphericalHecke

/-- Elementary matrix characterization of the `k`-th miniscule double coset (`0 ≤ k ≤ n`):
`g ∈ K_n ϖ^(ω_k) K_n` iff `g ∈ M_n(𝒪)`, `ϖ g⁻¹ ∈ M_n(𝒪)`, and `v_𝒪(det g) = k`. -/
theorem mem_miniscule_doubleCoset_iff {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n k : ℕ} (hk : k ≤ n) (g : GL (Fin n) F) :
    g ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (minisculeCoweight n k)) ↔
      (∀ i j : Fin n, (g : Matrix (Fin n) (Fin n) F) i j ∈ Set.range (algebraMap 𝒪 F)) ∧
      (∀ i j : Fin n,
        (uniformizerUnit F hϖ : F) * ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈
          Set.range (algebraMap 𝒪 F)) ∧
      dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det g) = (k : ℤ) := by
  constructor
  · intro hmem
    obtain ⟨k₁, ⟨L₁, rfl⟩, k₂, ⟨Q₁, rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      let D_O : Matrix (Fin n) (Fin n) 𝒪 := Matrix.diagonal (fun a ↦ if a.val < k then ϖ else 1)
      refine ⟨((L₁ : Matrix (Fin n) (Fin n) 𝒪) * D_O * (Q₁ : Matrix (Fin n) (Fin n) 𝒪)) i j, ?_⟩
      have hD_map :
          D_O.map (algebraMap 𝒪 F) =
            (uniformizerDiag F hϖ (minisculeCoweight n k) : Matrix (Fin n) (Fin n) F) := by
        ext x y
        rw [uniformizerDiag_def, TauCeti.diagGL_coe]
        by_cases hxy : x = y
        · subst hxy
          by_cases hxk : x.val < k
          · simp [D_O, minisculeCoweight_def, hxk, val_uniformizerUnit]
          · simp [D_O, minisculeCoweight_def, hxk]
        · simp [D_O, hxy]
      have hprod_map :
          ((L₁ : Matrix (Fin n) (Fin n) 𝒪) * D_O * (Q₁ : Matrix (Fin n) (Fin n) 𝒪)).map
            (algebraMap 𝒪 F) =
          ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ *
            uniformizerDiag F hϖ (minisculeCoweight n k) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁ : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) := by
        rw [matrix_map_mul, matrix_map_mul, hD_map, Units.val_mul, Units.val_mul]
        rfl
      have hm := congrFun (congrFun hprod_map i) j
      simpa [Matrix.map_apply] using hm
    · intro i j
      let E_O : Matrix (Fin n) (Fin n) 𝒪 := Matrix.diagonal (fun a ↦ if a.val < k then 1 else ϖ)
      refine ⟨(((Q₁⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) * E_O *
        ((L₁⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪)) i j, ?_⟩
      have hinv_eq :
          (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ *
            uniformizerDiag F hϖ (minisculeCoweight n k) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁)⁻¹ =
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
            uniformizerDiag F hϖ (-minisculeCoweight n k) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv, uniformizerDiag_neg]
        simp [mul_assoc]
      rw [hinv_eq]
      have hE_map :
          E_O.map (algebraMap 𝒪 F) =
            (uniformizerUnit F hϖ : F) •
              (uniformizerDiag F hϖ (-minisculeCoweight n k) : Matrix (Fin n) (Fin n) F) := by
        ext x y
        rw [uniformizerDiag_def, TauCeti.diagGL_coe]
        by_cases hxy : x = y
        · subst hxy
          by_cases hxk : x.val < k
          · have hϖ_ne : algebraMap 𝒪 F ϖ ≠ 0 :=
              (map_ne_zero_iff (algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)).mpr hϖ.ne_zero
            simp [E_O, minisculeCoweight_def, hxk, val_uniformizerUnit, mul_inv_cancel₀ hϖ_ne]
          · simp [E_O, minisculeCoweight_def, hxk, val_uniformizerUnit]
        · simp [E_O, hxy]
      have hprod_map :
          (((Q₁⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) * E_O *
            ((L₁⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪)).map (algebraMap 𝒪 F) =
          (uniformizerUnit F hϖ : F) •
            ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
              uniformizerDiag F hϖ (-minisculeCoweight n k) *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ : GL (Fin n) F) :
              Matrix (Fin n) (Fin n) F) := by
        rw [matrix_map_mul, matrix_map_mul, hE_map, Matrix.mul_smul, Matrix.smul_mul]
        rfl
      have hm := congrFun (congrFun hprod_map i) j
      simpa [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using hm
    · rw [map_mul, map_mul, dvrValuation_mul, dvrValuation_mul,
        dvrValuation_det_eq_zero_of_mem_integralGL ⟨L₁, rfl⟩,
        dvrValuation_det_eq_zero_of_mem_integralGL ⟨Q₁, rfl⟩,
        dvrValuation_det_uniformizerDiag, zero_add, add_zero]
      dsimp only [minisculeCoweight_def]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      let fk : Fin k → Fin n := Fin.castLE hk
      symm
      conv_lhs => rw [← Finset.card_fin k]
      refine Finset.card_bij (fun a _ ↦ fk a)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun a₁ _ a₂ _ h ↦ Fin.castLE_injective hk h)
        (fun b hb ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  · rintro ⟨hint_g, hint_ginv, hdet_g⟩
    let lam := cartanWeight F hϖ g
    obtain ⟨hlam_anti, hg_lam⟩ := cartanWeight_spec F hϖ g
    obtain ⟨k₁, ⟨L₁, rfl⟩, k₂, ⟨Q₁, rfl⟩, hg_eq⟩ := DoubleCoset.mem_doubleCoset.mp hg_lam
    have hlam_ge0 : ∀ i : Fin n, 0 ≤ lam i := by
      let G_O : Matrix (Fin n) (Fin n) 𝒪 := Matrix.of fun i j ↦ Classical.choose (hint_g i j)
      have hG_map : G_O.map (algebraMap 𝒪 F) = (g : Matrix (Fin n) (Fin n) F) := by
        ext i j
        exact Classical.choose_spec (hint_g i j)
      let D_int : Matrix (Fin n) (Fin n) 𝒪 :=
        ((L₁⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) * G_O *
          ((Q₁⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪)
      have hD_eq : D_int.map (algebraMap 𝒪 F) =
          (uniformizerDiag F hϖ lam : Matrix (Fin n) (Fin n) F) := by
        rw [show D_int = _ from rfl, matrix_map_mul, matrix_map_mul, hG_map, hg_eq]
        have hc :
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ *
              (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ *
                uniformizerDiag F hϖ lam *
                Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁) *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ =
            uniformizerDiag F hϖ lam := by
          rw [map_inv, map_inv]
          simp [mul_assoc]
        exact congrArg Units.val hc
      intro i
      have hii := congrFun (congrFun hD_eq i) i
      have hmem_range : ((uniformizerUnit F hϖ ^ lam i : Fˣ) : F) ∈ Set.range (algebraMap 𝒪 F) :=
        ⟨D_int i i, by simpa [uniformizerDiag_def] using hii⟩
      have hv := (nonneg_dvrValuation_iff_mem_range (uniformizerUnit F hϖ ^ lam i)).mpr hmem_range
      rwa [dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one] at hv
    have hlam_le1 : ∀ i : Fin n, lam i ≤ 1 := by
      let H_O : Matrix (Fin n) (Fin n) 𝒪 := Matrix.of fun i j ↦ Classical.choose (hint_ginv i j)
      have hH_map : H_O.map (algebraMap 𝒪 F) =
          (uniformizerUnit F hϖ : F) • ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
        ext i j
        simp only [H_O, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
        exact Classical.choose_spec (hint_ginv i j)
      let E_int : Matrix (Fin n) (Fin n) 𝒪 :=
        (Q₁ : Matrix (Fin n) (Fin n) 𝒪) * H_O * (L₁ : Matrix (Fin n) (Fin n) 𝒪)
      have hE_eq : E_int.map (algebraMap 𝒪 F) =
          (uniformizerDiag F hϖ (fun a ↦ 1 - lam a) : Matrix (Fin n) (Fin n) F) := by
        rw [show E_int = _ from rfl, matrix_map_mul, matrix_map_mul, hH_map]
        have hginv : g⁻¹ =
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
              uniformizerDiag F hϖ (-lam) *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ := by
          rw [hg_eq, mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv, uniformizerDiag_neg]
          simp [lam, mul_assoc]
        have hc :
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁ * g⁻¹ *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ =
            uniformizerDiag F hϖ (-lam) := by
          rw [hginv, map_inv, map_inv]
          simp [mul_assoc]
        have hpull :
            ((Q₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F) *
              ((uniformizerUnit F hϖ : F) • ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) *
              (L₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F)) =
            (uniformizerUnit F hϖ : F) •
              (uniformizerDiag F hϖ (-lam) : Matrix (Fin n) (Fin n) F) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← congrArg Units.val hc]
          rfl
        rw [hpull]
        ext i j
        rw [uniformizerDiag_def, uniformizerDiag_def, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
        by_cases heq_ij : i = j
        · subst heq_ij
          have h1m : 1 - lam i = 1 + (-lam i) := by ring
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
            Units.val_zpow_eq_zpow_val, Pi.neg_apply, h1m,
            zpow_add₀ (Units.ne_zero (uniformizerUnit F hϖ)), zpow_one]
        · simp [heq_ij]
      intro i
      have hii := congrFun (congrFun hE_eq i) i
      have hmem_range :
          ((uniformizerUnit F hϖ ^ (1 - lam i) : Fˣ) : F) ∈ Set.range (algebraMap 𝒪 F) :=
        ⟨E_int i i, by simpa [uniformizerDiag_def] using hii⟩
      have hv := (nonneg_dvrValuation_iff_mem_range (uniformizerUnit F hϖ ^ (1 - lam i))).mpr
        hmem_range
      rw [dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one] at hv
      omega
    have hlam_sum : ∑ i : Fin n, lam i = (k : ℤ) := by
      rw [← hdet_g, hg_eq, map_mul, map_mul, dvrValuation_mul, dvrValuation_mul,
        dvrValuation_det_eq_zero_of_mem_integralGL ⟨L₁, rfl⟩,
        dvrValuation_det_eq_zero_of_mem_integralGL ⟨Q₁, rfl⟩,
        dvrValuation_det_uniformizerDiag, zero_add, add_zero]
    have hlam_eq : lam = minisculeCoweight n k := by
      let S_ones : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ lam i = 1)
      have hlam_ind : ∀ i : Fin n, lam i = if i ∈ S_ones then 1 else 0 := by
        intro i
        have h0 := hlam_ge0 i
        have h1 := hlam_le1 i
        by_cases hi1 : lam i = 1
        · simp [S_ones, hi1]
        · have hi0 : lam i = 0 := by omega
          simp [S_ones, hi0]
      have hcard_S : S_ones.card = k := by
        have hsum_ind : ∑ i : Fin n, lam i = (S_ones.card : ℤ) := by
          simp_rw [hlam_ind, ← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext i
          simp [S_ones]
        omega
      funext i
      rw [hlam_ind i]
      dsimp only [minisculeCoweight_def]
      by_cases hiS : i ∈ S_ones
      · have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val) ⊆ S_ones := by
          intro j hj
          have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2
          have hge : lam i ≤ lam j := hlam_anti hji
          have hi1 : lam i = 1 := (Finset.mem_filter.mp hiS).2
          have hj_le1 : lam j ≤ 1 := hlam_le1 j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
        have hcard_le : i.val + 1 ≤ k := by
          rw [← hcard_S]
          have hc := Finset.card_le_card hsub
          have hcf : (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val)).card = i.val + 1 := by
            symm
            rw [← Finset.card_fin (i.val + 1)]
            refine Finset.card_bij
              (fun a _ ↦ (⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.succ_le_of_lt i.isLt)⟩ : Fin n))
              (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ a.isLt⟩)
              (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun b hb ↦ ⟨⟨b.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2⟩,
                Finset.mem_univ _, Fin.ext rfl⟩)
          omega
        have hik : i.val < k := by omega
        simp [hiS, hik]
      · by_contra hneq
        have hik : i.val < k := by
          by_contra hnot
          simp [hiS, hnot] at hneq
        have hsub : S_ones ⊆ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) := by
          intro j hj
          have hj1 : lam j = 1 := (Finset.mem_filter.mp hj).2
          have hi_ne1 : lam i ≠ 1 := fun h1 ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          have hnot_ij : ¬ i ≤ j := by
            intro hij
            have hle : lam j ≤ lam i := hlam_anti hij
            have hi_le1 : lam i ≤ 1 := hlam_le1 i
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.lt_def.mp (not_le.mp hnot_ij)⟩
        have hcf : (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)).card = i.val :=
          card_filter_lt_fin i
        have hcard_le := Finset.card_le_card hsub
        rw [hcard_S, hcf] at hcard_le
        omega
    change g ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (minisculeCoweight n k))
    rwa [← hlam_eq]

/-- Support characterization for miniscule orbital fibers: if `ϖ^μ u ∈ K_n ϖ^(ω_k) K_n`
(`u ∈ N_n(F)`), then `μ = indicatorCoweight S` for a unique `S : Finset (Fin n)` of card `k`. -/
theorem exists_finset_of_mem_miniscule_doubleCoset {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n k : ℕ} (hk : k ≤ n) {μ : Fin n → ℤ}
    {u : GL (Fin n) F} (hu : u ∈ unipotentGL F n)
    (hmem : uniformizerDiag F hϖ μ * u ∈
      glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (minisculeCoweight n k))) :
    ∃! S : Finset (Fin n), S.card = k ∧ μ = indicatorCoweight S := by
  obtain ⟨hint_g, hint_ginv, hdet_g⟩ := (mem_miniscule_doubleCoset_iff hϖ hk _).mp hmem
  have hμ_ge0 : ∀ i : Fin n, 0 ≤ μ i := by
    intro i
    have hii := hint_g i i
    have hent :
        ((uniformizerDiag F hϖ μ * u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i =
          ((uniformizerUnit F hϖ ^ μ i : Fˣ) : F) := by
      rw [Units.val_mul, uniformizerDiag_def, TauCeti.diagGL_coe, Matrix.diagonal_mul,
        (mem_unipotentGL_iff.mp hu).apply_diag i, mul_one]
    rw [hent] at hii
    have hv := (nonneg_dvrValuation_iff_mem_range (uniformizerUnit F hϖ ^ μ i)).mpr hii
    rwa [dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one] at hv
  have hμ_le1 : ∀ i : Fin n, μ i ≤ 1 := by
    intro i
    have hii := hint_ginv i i
    have hu_inv : u⁻¹ ∈ unipotentGL F n := (unipotentGL F n).inv_mem hu
    have hent :
        (((uniformizerDiag F hϖ μ * u)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i =
          (uniformizerUnit F hϖ : F) ^ (-μ i) := by
      change ((u⁻¹ * (uniformizerDiag F hϖ μ)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i = _
      rw [uniformizerDiag_neg, Units.val_mul, uniformizerDiag_def, TauCeti.diagGL_coe,
        Matrix.mul_diagonal, (mem_unipotentGL_iff.mp hu_inv).apply_diag i, one_mul,
        Units.val_zpow_eq_zpow_val, Pi.neg_apply]
    rw [hent] at hii
    have hexp :
        (uniformizerUnit F hϖ : F) * (uniformizerUnit F hϖ : F) ^ (-μ i) =
          ((uniformizerUnit F hϖ ^ (1 - μ i) : Fˣ) : F) := by
      have h1m : 1 - μ i = 1 + (-μ i) := by ring
      rw [Units.val_zpow_eq_zpow_val, h1m, zpow_add₀ (Units.ne_zero (uniformizerUnit F hϖ)),
        zpow_one]
    rw [hexp] at hii
    have hv := (nonneg_dvrValuation_iff_mem_range (uniformizerUnit F hϖ ^ (1 - μ i))).mpr hii
    rw [dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one] at hv
    omega
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ μ i = 1)
  have hμ_eq : μ = indicatorCoweight S := by
    funext i
    dsimp only [indicatorCoweight_def]
    have h0 := hμ_ge0 i
    have h1 := hμ_le1 i
    by_cases hi1 : μ i = 1
    · simp [S, hi1]
    · have hi0 : μ i = 0 := by omega
      simp [S, hi0]
  have hcard_S : S.card = k := by
    rw [map_mul, dvrValuation_mul, dvrValuation_det_uniformizerDiag,
      dvrValuation_det_unipotent hu, add_zero, hμ_eq] at hdet_g
    dsimp only [indicatorCoweight_def] at hdet_g
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hdet_g
    have hfilter_eq : Finset.univ.filter (fun x : Fin n ↦ x ∈ S) = S := by
      ext x
      simp
    rw [hfilter_eq] at hdet_g
    exact Nat.cast_inj.mp hdet_g
  refine ⟨S, ⟨hcard_S, hμ_eq⟩, fun T ⟨_, hT_eq⟩ ↦ ?_⟩
  ext i
  have hi := congrFun (hμ_eq.symm.trans hT_eq) i
  dsimp only [indicatorCoweight_def] at hi
  by_cases hiS : i ∈ S
  · by_cases hiT : i ∈ T
    · simp [hiS, hiT]
    · simp [hiS, hiT] at hi
  · by_cases hiT : i ∈ T
    · simp [hiS, hiT] at hi
    · simp [hiS, hiT]

/-- Exact miniscule orbital cardinality: for every `S : Finset (Fin n)`, the unipotent orbital
fiber `𝒪_{1_S}(ϖ^(ω_{|S|}))` has cardinality `q ^ A(S)`. -/
theorem natCard_unipotentOrbitalSet_miniscule {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ∀ {n : ℕ} (S : Finset (Fin n)),
      Nat.card
        (unipotentOrbitalSet 𝒪 F hϖ
          (uniformizerDiag F hϖ (minisculeCoweight n S.card)) (indicatorCoweight S)) =
      residueCard 𝒪 ^ subsetInversionCount S := by
  intro n
  induction n with
  | zero =>
    intro S
    have h0 : subsetInversionCount S = 0 := by simp [subsetInversionCount_def]
    rw [h0, pow_zero]
    let q₀ : unipotentGL F 0 ⧸ integralUnipotentGL 𝒪 F 0 := QuotientGroup.mk 1
    have hq₀ :
        q₀ ∈ unipotentOrbitalSet 𝒪 F hϖ
          (uniformizerDiag F hϖ (minisculeCoweight 0 S.card)) (indicatorCoweight S) := by
      rw [mem_unipotentOrbitalSet_mk]
      have heq_diag :
          uniformizerDiag F hϖ (indicatorCoweight S) * (1 : unipotentGL F 0).1 =
            uniformizerDiag F hϖ (minisculeCoweight 0 S.card) :=
        Subsingleton.elim _ _
      rw [heq_diag]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨q₀, hq₀⟩, fun x ↦ Subtype.ext ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.1
    rw [← hu]
    have hu1 : u = 1 := Subsingleton.elim u 1
    rw [hu1]
  | succ m ih =>
    intro S
    let S' : Finset (Fin m) := S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    have hk_le : S.card ≤ m + 1 := by
      have hc := Finset.card_le_univ S
      simpa using hc
    have hk'_le : S'.card ≤ m := by
      have hc := Finset.card_le_univ S'
      simpa using hc
    let S_base :=
      unipotentOrbitalSet 𝒪 F hϖ
        (uniformizerDiag F hϖ (minisculeCoweight m S'.card)) (indicatorCoweight S')
    let δ : ℤ := indicatorCoweight S (Fin.last m)
    let ColMat : S_base → GL (Fin m) F := fun q' ↦
      if Fin.last m ∈ S then 1
      else uniformizerDiag F hϖ (indicatorCoweight S') * (Quotient.out q'.1).1
    let FiberSet : S_base → Set (Fin m → (F ⧸ intAddSubgroup 𝒪 F)) := fun q' ↦
      integralCosetVecSet 𝒪 F (ColMat q' : Matrix (Fin m) (Fin m) F)
    let Fiber : S_base → Type _ := fun q' ↦ ↥(FiberSet q')
    have hmem_step :
        ∀ (q' : unipotentGL F m ⧸ integralUnipotentGL 𝒪 F m)
          (r : Fin m → (F ⧸ intAddSubgroup 𝒪 F)),
          unipStepEquiv 𝒪 F m (q', r) ∈
              unipotentOrbitalSet 𝒪 F hϖ
                (uniformizerDiag F hϖ (minisculeCoweight (m + 1) S.card))
                (indicatorCoweight S) ↔
            ∃ hq' : q' ∈ S_base, r ∈ FiberSet ⟨q', hq'⟩ := by
      intro q' r
      let u₀ := Quotient.out q'
      let z : Fin m → F := fun i ↦ ∑ a : Fin m, (u₀.1 : Matrix (Fin m) (Fin m) F) i a *
        Quotient.out (r a)
      let A' : GL (Fin m) F := uniformizerDiag F hϖ (indicatorCoweight S') * u₀.1
      let A_big : GL (Fin (m + 1)) F :=
        uniformizerDiag F hϖ (indicatorCoweight S) * (blockUnipElem u₀ z).1
      change QuotientGroup.mk (blockUnipElem u₀ z) ∈
          unipotentOrbitalSet 𝒪 F hϖ
            (uniformizerDiag F hϖ (minisculeCoweight (m + 1) S.card))
            (indicatorCoweight S) ↔ _
      rw [mem_unipotentOrbitalSet_mk, mem_miniscule_doubleCoset_iff hϖ hk_le A_big]
      have hdet_A_big : dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det A_big) = (S.card : ℤ) := by
        rw [map_mul, dvrValuation_mul, dvrValuation_det_uniformizerDiag,
          dvrValuation_det_unipotent (blockUnipElem u₀ z).2, add_zero]
        dsimp only [indicatorCoweight_def]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext x
        simp
      have hdet_A' : dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det A') = (S'.card : ℤ) := by
        rw [map_mul, dvrValuation_mul, dvrValuation_det_uniformizerDiag,
          dvrValuation_det_unipotent u₀.2, add_zero]
        dsimp only [indicatorCoweight_def]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext x
        simp
      have hA_big_tl : ∀ i j : Fin m,
          (A_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc j.castSucc =
            (A' : Matrix (Fin m) (Fin m) F) i j := by
        intro i j
        simp only [A_big, A', Units.val_mul, coe_blockUnipElem, blockUnipMat_def,
          uniformizerDiag_def,
          TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.of_apply, Fin.lastCases_castSucc,
          indicatorCoweight_def, Finset.mem_preimage, S']
      have hA_big_col : ∀ i : Fin m,
          (A_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc (Fin.last m) =
            ∑ a : Fin m, (A' : Matrix (Fin m) (Fin m) F) i a * Quotient.out (r a) := by
        intro i
        simp only [A_big, A', Units.val_mul, coe_blockUnipElem, blockUnipMat_def,
          uniformizerDiag_def,
          TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.of_apply, Fin.lastCases_castSucc,
          Fin.lastCases_last, indicatorCoweight_def, Finset.mem_preimage, S', z, Finset.mul_sum,
          ← mul_assoc]
      have hA_big_inv :
          ((A_big⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
            Matrix.of (Fin.lastCases
              (Pi.single (Fin.last m) ((uniformizerUnit F hϖ : F) ^ (-δ)))
              fun i ↦ Fin.lastCases
                (- ((uniformizerUnit F hϖ : F) ^ (-δ) * Quotient.out (r i)))
                (fun j ↦ ((A'⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i j)) := by
        let M_cand : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
          Matrix.of (Fin.lastCases
            (Pi.single (Fin.last m) ((uniformizerUnit F hϖ : F) ^ (-δ)))
            fun i ↦ Fin.lastCases
              (- ((uniformizerUnit F hϖ : F) ^ (-δ) * Quotient.out (r i)))
              (fun j ↦ ((A'⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i j))
        have hbot :
            (A_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (Fin.last m) (Fin.last m) =
              (uniformizerUnit F hϖ : F) ^ δ := by
          simp only [A_big, Units.val_mul, coe_blockUnipElem, blockUnipMat_def, uniformizerDiag_def,
            TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.of_apply, Fin.lastCases_last,
            Pi.single_eq_same, mul_one, Units.val_zpow_eq_zpow_val, δ]
        have hbot_z : ∀ x : Fin m,
            (A_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (Fin.last m) x.castSucc = 0 := by
          intro x
          simp only [A_big, Units.val_mul, coe_blockUnipElem, blockUnipMat_def, uniformizerDiag_def,
            TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.of_apply, Fin.lastCases_last,
            Pi.single_eq_of_ne (Fin.castSucc_lt_last x).ne, mul_zero]
        have hmul_one : (A_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * M_cand = 1 := by
          ext a b
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · simp only [M_cand, Matrix.of_apply, Fin.lastCases_last, Pi.single_eq_same,
                hbot, hbot_z, zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply,
                ite_true]
              rw [← zpow_add₀ (Units.ne_zero (uniformizerUnit F hϖ)), add_neg_cancel, zpow_zero]
            · simp [M_cand, hbot_z, (Fin.castSucc_lt_last b').ne']
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · simp only [M_cand, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
                Pi.single_eq_same, hA_big_tl, hA_big_col, Matrix.one_apply,
                (Fin.castSucc_lt_last a').ne, ite_false]
              have hcancel_r :
                  (∑ x : Fin m,
                    (A' : Matrix (Fin m) (Fin m) F) a' x *
                      (- ((uniformizerUnit F hϖ : F) ^ (-δ) * Quotient.out (r x)))) =
                  - ((uniformizerUnit F hϖ : F) ^ (-δ) *
                    ∑ x : Fin m, (A' : Matrix (Fin m) (Fin m) F) a' x * Quotient.out (r x)) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                ring
              rw [hcancel_r]
              ring
            · simp only [M_cand, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
                Pi.single_eq_of_ne (Fin.castSucc_lt_last b').ne, mul_zero, add_zero,
                hA_big_tl, Matrix.one_apply, Fin.castSucc_inj]
              have hij := congrFun (congrFun (Units.mul_inv A') a') b'
              simpa [Matrix.mul_apply, Matrix.one_apply] using hij
        have hinv_cand :
            ((A_big⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
              ((A_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * M_cand) =
            ((A_big⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
          rw [hmul_one, mul_one]
        rw [← Matrix.mul_assoc, Units.inv_mul, one_mul] at hinv_cand
        exact hinv_cand.symm
      constructor
      · rintro ⟨hint_big, hint_big_inv, -⟩
        have hq'_mem : q' ∈ S_base := by
          change A' ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (minisculeCoweight m S'.card))
          rw [mem_miniscule_doubleCoset_iff hϖ hk'_le A']
          refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, hdet_A'⟩
          · rw [← hA_big_tl]
            exact hint_big i.castSucc j.castSucc
          · have h1 := hint_big_inv i.castSucc j.castSucc
            rw [hA_big_inv] at h1
            simpa using h1
        refine ⟨hq'_mem, ?_⟩
        change r ∈ integralCosetVecSet 𝒪 F
          (((if Fin.last m ∈ S then (1 : GL (Fin m) F) else A') : GL (Fin m) F) :
            Matrix (Fin m) (Fin m) F)
        by_cases hlast : Fin.last m ∈ S
        · simp only [hlast, ite_true]
          intro i
          have h1 := hint_big_inv i.castSucc (Fin.last m)
          rw [hA_big_inv] at h1
          have hδ1 : δ = 1 := by simp [δ, indicatorCoweight_def, hlast]
          obtain ⟨c, hc⟩ := h1
          have hsimp_c : algebraMap 𝒪 F (-c) = Quotient.out (r i) := by
            simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, hδ1,
              zpow_neg, zpow_one] at hc
            have hne_u := Units.ne_zero (uniformizerUnit F hϖ)
            rw [map_neg]
            field_simp [hne_u] at hc
            linear_combination -hc
          refine ⟨-c, ?_⟩
          rw [hsimp_c]
          simp [Matrix.one_apply]
        · simp only [hlast, ite_false]
          intro i
          rw [← hA_big_col]
          exact hint_big i.castSucc (Fin.last m)
      · rintro ⟨hq'_mem, hr_fib⟩
        have hA'_dc : A' ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (minisculeCoweight m S'.card)) :=
          hq'_mem
        have hr_fib' : r ∈ integralCosetVecSet 𝒪 F
            (((if Fin.last m ∈ S then (1 : GL (Fin m) F) else A') : GL (Fin m) F) :
              Matrix (Fin m) (Fin m) F) :=
          hr_fib
        obtain ⟨hint_A', hint_A'_inv, -⟩ :=
          (mem_miniscule_doubleCoset_iff hϖ hk'_le A').mp hA'_dc
        refine ⟨?_, ?_, hdet_A_big⟩
        · intro a b
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · by_cases hlast : Fin.last m ∈ S
              · refine ⟨ϖ, ?_⟩
                simp [A_big, coe_blockUnipElem, blockUnipMat_def, uniformizerDiag_def,
                  TauCeti.diagGL_coe, Matrix.diagonal_mul, indicatorCoweight_def, hlast,
                  val_uniformizerUnit]
              · refine ⟨1, ?_⟩
                simp [A_big, coe_blockUnipElem, blockUnipMat_def, uniformizerDiag_def,
                  TauCeti.diagGL_coe, Matrix.diagonal_mul, indicatorCoweight_def, hlast]
            · refine ⟨0, ?_⟩
              simp [A_big, coe_blockUnipElem, blockUnipMat_def, uniformizerDiag_def,
                TauCeti.diagGL_coe, Matrix.diagonal_mul, (Fin.castSucc_lt_last b').ne]
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · rw [hA_big_col]
              by_cases hlast : Fin.last m ∈ S
              · have hr_one : r ∈ integralCosetVecSet 𝒪 F (1 : Matrix (Fin m) (Fin m) F) := by
                  simpa [hlast] using hr_fib'
                have hr_int : ∀ x : Fin m, Quotient.out (r x) ∈ Set.range (algebraMap 𝒪 F) := by
                  intro x
                  simpa [Matrix.one_apply] using hr_one x
                refine ⟨∑ x : Fin m, Classical.choose (hint_A' a' x) *
                  Classical.choose (hr_int x), ?_⟩
                rw [map_sum]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [map_mul, Classical.choose_spec (hint_A' a' x),
                  Classical.choose_spec (hr_int x)]
              · have hr_A' : r ∈ integralCosetVecSet 𝒪 F (A' : Matrix (Fin m) (Fin m) F) := by
                  simpa [hlast] using hr_fib'
                exact hr_A' a'
            · rw [hA_big_tl]
              exact hint_A' a' b'
        · intro a b
          rw [hA_big_inv]
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · by_cases hlast : Fin.last m ∈ S
              · refine ⟨1, ?_⟩
                have hδ1 : δ = 1 := by simp [δ, indicatorCoweight_def, hlast]
                have hϖ_ne : algebraMap 𝒪 F ϖ ≠ 0 :=
                  (map_ne_zero_iff (algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)).mpr hϖ.ne_zero
                simp [hδ1, val_uniformizerUnit, mul_inv_cancel₀ hϖ_ne]
              · refine ⟨ϖ, ?_⟩
                have hδ0 : δ = 0 := by simp [δ, indicatorCoweight_def, hlast]
                simp [hδ0, val_uniformizerUnit]
            · refine ⟨0, ?_⟩
              simp [(Fin.castSucc_lt_last b').ne]
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
              by_cases hlast : Fin.last m ∈ S
              · have hr_one : r ∈ integralCosetVecSet 𝒪 F (1 : Matrix (Fin m) (Fin m) F) := by
                  simpa [hlast] using hr_fib'
                have hr_int : Quotient.out (r a') ∈ Set.range (algebraMap 𝒪 F) := by
                  simpa [Matrix.one_apply] using hr_one a'
                obtain ⟨c, hc⟩ := hr_int
                have hδ1 : δ = 1 := by simp [δ, indicatorCoweight_def, hlast]
                refine ⟨-c, ?_⟩
                rw [hδ1, map_neg, hc, zpow_neg, zpow_one, mul_neg,
                  mul_inv_cancel_left₀ (Units.ne_zero (uniformizerUnit F hϖ))]
              · have hr_A' : r ∈ integralCosetVecSet 𝒪 F (A' : Matrix (Fin m) (Fin m) F) := by
                  simpa [hlast] using hr_fib'
                have hδ0 : δ = 0 := by simp [δ, indicatorCoweight_def, hlast]
                rw [hδ0, neg_zero, zpow_zero, one_mul, mul_neg]
                let v_col : Fin m → 𝒪 := fun x ↦ Classical.choose (hr_A' x)
                let E_inv : Matrix (Fin m) (Fin m) 𝒪 :=
                  Matrix.of fun x y ↦ Classical.choose (hint_A'_inv x y)
                refine ⟨- ∑ x : Fin m, E_inv a' x * v_col x, ?_⟩
                have hA'_inv_A' :
                    ((A'⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
                      (A' : Matrix (Fin m) (Fin m) F) = 1 :=
                  Units.inv_mul A'
                have hprod_r :
                    (uniformizerUnit F hϖ : F) * Quotient.out (r a') =
                      ∑ x : Fin m,
                        ((uniformizerUnit F hϖ : F) *
                          ((A'⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a' x) *
                        (∑ y : Fin m,
                          (A' : Matrix (Fin m) (Fin m) F) x y * Quotient.out (r y)) := by
                  simp_rw [Finset.mul_sum, ← mul_assoc]
                  rw [Finset.sum_comm]
                  have hy : ∀ y : Fin m,
                      (∑ x : Fin m,
                        (uniformizerUnit F hϖ : F) *
                          ((A'⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a' x *
                          (A' : Matrix (Fin m) (Fin m) F) x y * Quotient.out (r y)) =
                      (uniformizerUnit F hϖ : F) *
                        ((1 : Matrix (Fin m) (Fin m) F) a' y * Quotient.out (r y)) := by
                    intro y
                    simp_rw [mul_assoc (uniformizerUnit F hϖ : F), ← Finset.mul_sum,
                      ← Finset.sum_mul, ← Matrix.mul_apply, hA'_inv_A']
                  simp_rw [hy, Matrix.one_apply]
                  simp
                rw [map_neg, hprod_r, map_sum]
                congr 1
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                dsimp only [E_inv, v_col, Matrix.of_apply]
                rw [map_mul, Classical.choose_spec (hint_A'_inv a' x),
                  Classical.choose_spec (hr_A' x)]
            · simp only [Matrix.of_apply, Fin.lastCases_castSucc]
              exact hint_A'_inv a' b'
    let e_sigma :
        (Σ q' : S_base, Fiber q') ≃
          unipotentOrbitalSet 𝒪 F hϖ
            (uniformizerDiag F hϖ (minisculeCoweight (m + 1) S.card)) (indicatorCoweight S) :=
      Equiv.ofBijective
        (fun s ↦ ⟨unipStepEquiv 𝒪 F m (s.1.1, s.2.1), (hmem_step s.1.1 s.2.1).mpr ⟨s.1.2, s.2.2⟩⟩)
        ⟨fun s₁ s₂ h ↦ by
          rcases s₁ with ⟨q₁, r₁⟩
          rcases s₂ with ⟨q₂, r₂⟩
          have hp := (unipStepEquiv 𝒪 F m).injective (congrArg Subtype.val h)
          have hq : q₁ = q₂ := Subtype.ext (congrArg Prod.fst hp)
          subst hq
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.snd hp))),
        fun y ↦ by
          obtain ⟨⟨q', r⟩, hqr⟩ := (unipStepEquiv 𝒪 F m).surjective y.1
          have hy_mem : unipStepEquiv 𝒪 F m (q', r) ∈
              unipotentOrbitalSet 𝒪 F hϖ
                (uniformizerDiag F hϖ (minisculeCoweight (m + 1) S.card)) (indicatorCoweight S) :=
            hqr ▸ y.2
          obtain ⟨hq', hr⟩ := (hmem_step q' r).mp hy_mem
          exact ⟨⟨⟨q', hq'⟩, ⟨r, hr⟩⟩, Subtype.ext hqr⟩⟩
    let stepExp : ℕ := if Fin.last m ∈ S then 0 else S'.card
    have hcard_fiber : ∀ q' : S_base, Nat.card (Fiber q') = residueCard 𝒪 ^ stepExp := by
      intro q'
      dsimp only [Fiber, FiberSet, ColMat, stepExp]
      by_cases hlast : Fin.last m ∈ S
      · simp only [hlast, ite_true]
        have h1_dc : (1 : GL (Fin m) F) ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ 0) := by
          rw [uniformizerDiag_zero]
          exact DoubleCoset.mem_doubleCoset_self _ _ _
        have hc := natCard_integralCosetVecSet_of_mem_doubleCoset hϖ (fun _ ↦ le_rfl) h1_dc
        simpa using hc
      · simp only [hlast, ite_false]
        have hmin_nonneg : ∀ i : Fin m, 0 ≤ minisculeCoweight m S'.card i := by
          intro i
          dsimp only [minisculeCoweight_def]
          split_ifs
          · exact zero_le_one
          · exact le_rfl
        have hc := natCard_integralCosetVecSet_of_mem_doubleCoset hϖ hmin_nonneg q'.2
        have hsum_min : (∑ i : Fin m, (minisculeCoweight m S'.card i).toNat) = S'.card := by
          have htoNat : ∀ i : Fin m,
              (minisculeCoweight m S'.card i).toNat = if i.val < S'.card then 1 else 0 := by
            intro i
            dsimp only [minisculeCoweight_def]
            split_ifs
            · rfl
            · rfl
          simp_rw [htoNat, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          symm
          conv_lhs => rw [← Finset.card_fin S'.card]
          refine Finset.card_bij (fun a _ ↦ Fin.castLE hk'_le a)
            (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.castLE_injective hk'_le h)
            (fun b hb ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rwa [hsum_min] at hc
    have hfin_base : Finite S_base := finite_unipotentOrbitalSet hϖ _ (indicatorCoweight S')
    have hfin_fib : ∀ q' : S_base, Finite (Fiber q') := by
      intro q'
      apply Nat.finite_of_card_ne_zero
      rw [hcard_fiber q']
      exact pow_ne_zero _ (Nat.ne_zero_of_lt (two_le_residueCard 𝒪))
    let ftB : Fintype S_base := @Fintype.ofFinite S_base hfin_base
    have hsigma : Nat.card (Σ q' : S_base, Fiber q') =
        ∑ q' ∈ @Finset.univ S_base ftB, Nat.card (Fiber q') :=
      @Nat.card_sigma S_base Fiber ftB hfin_fib
    have hcard_univ : (@Finset.univ S_base ftB).card = Nat.card S_base :=
      (@Nat.card_eq_fintype_card S_base ftB).symm
    have hcard_base : Nat.card S_base = residueCard 𝒪 ^ subsetInversionCount S' :=
      ih S'
    rw [← Nat.card_congr e_sigma, hsigma]
    simp_rw [hcard_fiber]
    rw [Finset.sum_const, hcard_univ, hcard_base, smul_eq_mul, ← pow_add]
    congr 1
    have hinv_rec : subsetInversionCount S = subsetInversionCount S' + stepExp := by
      let U_big := (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S)
      have hpart := Finset.card_filter_add_card_filter_not (s := U_big)
        (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.2 = Fin.last m)
      have hnot_last :
          (U_big.filter (fun p ↦ ¬ p.2 = Fin.last m)).card = subsetInversionCount S' := by
        symm
        refine Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
        · rintro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_preimage, S'] at hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Fin.castSucc_lt_castSucc_iff.mpr hp.1, hp.2.1, hp.2.2⟩,
            (Fin.castSucc_lt_last b).ne⟩
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.castSucc_injective m h.1) (Fin.castSucc_injective m h.2)
        · rintro ⟨x, y⟩ hxy
          obtain ⟨hU, hy_ne⟩ := Finset.mem_filter.mp hxy
          obtain ⟨_, hlt, hxS, hyS⟩ := Finset.mem_filter.mp hU
          obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last hy_ne
          have hx_ne : x ≠ Fin.last m := (hlt.trans (Fin.castSucc_lt_last b)).ne
          obtain ⟨a, rfl⟩ := Fin.eq_castSucc_of_ne_last hx_ne
          refine ⟨(a, b), ?_, rfl⟩
          simp [S', Fin.castSucc_lt_castSucc_iff.mp hlt, hxS, hyS]
      have his_last : (U_big.filter (fun p ↦ p.2 = Fin.last m)).card = stepExp := by
        dsimp only [stepExp]
        by_cases hlast : Fin.last m ∈ S
        · simp only [hlast, ite_true]
          have hempty : U_big.filter (fun p ↦ p.2 = Fin.last m) = ∅ := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, U_big, Finset.notMem_empty, iff_false]
            rintro ⟨⟨_, _, _, hy_not⟩, rfl⟩
            exact hy_not hlast
          rw [hempty, Finset.card_empty]
        · simp only [hlast, ite_false]
          symm
          refine Finset.card_bij (fun a _ ↦ (a.castSucc, Fin.last m))
            (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              Fin.castSucc_lt_last a, (Finset.mem_preimage (f := Fin.castSucc)).mp ha, hlast⟩,
              rfl⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_injective m (congrArg Prod.fst h))
            (fun ⟨x, y⟩ hxy ↦ by
              obtain ⟨hU, rfl⟩ := Finset.mem_filter.mp hxy
              obtain ⟨_, hlt, hxS, _⟩ := Finset.mem_filter.mp hU
              obtain ⟨a, rfl⟩ := Fin.eq_castSucc_of_ne_last hlt.ne
              exact ⟨a, Finset.mem_preimage.mpr hxS, rfl⟩)
      change U_big.card = _
      omega
    exact hinv_rec.symm

/-- The unipotent orbital fiber `𝒪_{1_S}(ϖ^(ω_{|S|}))` attached to `S : Finset (Fin n)` inside
`N_n(F) ⧸ N_n(𝒪)`. -/
def minisculeOrbitalSet (𝒪 F : Type*) [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    [IsFractionRing 𝒪 F] {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (S : Finset (Fin n)) :
    Set (unipotentGL F n ⧸ integralUnipotentGL 𝒪 F n) :=
  unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ (minisculeCoweight n S.card))
    (indicatorCoweight S)

/-- Unfolding evaluation of `minisculeOrbitalSet` as `unipotentOrbitalSet`. -/
@[scoped simp]
theorem minisculeOrbitalSet_eq (𝒪 F : Type*) [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    [IsFractionRing 𝒪 F] {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (S : Finset (Fin n)) :
    minisculeOrbitalSet 𝒪 F hϖ S =
      unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ (minisculeCoweight n S.card))
        (indicatorCoweight S) :=
  rfl

/-- General `p`-adic rank-`2` miniscule orbital count: for any prime `p`, the orbital fiber
`𝒪_{(1, 0)}(diag(p, 1))` in `N_2(ℚ_[p]) ⧸ N_2(ℤ_[p])` has cardinality `p`. -/
theorem padicPrime_miniscule_orbital_card (p : ℕ) [Fact p.Prime] :
    Nat.card
      (unipotentOrbitalSet ℤ_[p] ℚ_[p] (PadicInt.irreducible_p (p := p))
        (uniformizerDiag ℚ_[p] (PadicInt.irreducible_p (p := p)) (minisculeCoweight 2 1))
        (indicatorCoweight ({0} : Finset (Fin 2)))) = p := by
  let finInst : Finite (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) :=
    Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  have hcard_S : ({0} : Finset (Fin 2)).card = 1 := rfl
  have hinv_S : subsetInversionCount ({0} : Finset (Fin 2)) = 1 := by decide
  have hres : residueCard ℤ_[p] = p :=
    (Nat.card_congr (PadicInt.residueField (p := p)).toEquiv).trans (Nat.card_zmod p)
  have hc := @natCard_unipotentOrbitalSet_miniscule ℤ_[p] ℚ_[p] _ _ _ finInst _ _ _ _
    (PadicInt.irreducible_p (p := p)) 2 ({0} : Finset (Fin 2))
  rw [hcard_S, hinv_S, hres, pow_one] at hc
  exact hc

/-- Concrete `2`-adic rank-`2` miniscule orbital count (`q = 2`, fiber size `2`). -/
theorem padicTwo_miniscule_orbital_card :
    Nat.card
      (unipotentOrbitalSet ℤ_[2] ℚ_[2] (@PadicInt.irreducible_p 2 ⟨Nat.prime_two⟩)
        (uniformizerDiag ℚ_[2] (@PadicInt.irreducible_p 2 ⟨Nat.prime_two⟩) (minisculeCoweight 2 1))
        (indicatorCoweight ({0} : Finset (Fin 2)))) = 2 :=
  @padicPrime_miniscule_orbital_card 2 ⟨Nat.prime_two⟩

/-- Concrete `3`-adic rank-`2` miniscule orbital count (`q = 3`, fiber size `3`). -/
theorem padicThree_miniscule_orbital_card :
    Nat.card
      (unipotentOrbitalSet ℤ_[3] ℚ_[3] (@PadicInt.irreducible_p 3 ⟨Nat.prime_three⟩)
        (uniformizerDiag ℚ_[3] (@PadicInt.irreducible_p 3 ⟨Nat.prime_three⟩)
          (minisculeCoweight 2 1))
        (indicatorCoweight ({0} : Finset (Fin 2)))) = 3 :=
  @padicPrime_miniscule_orbital_card 3 ⟨Nat.prime_three⟩

end SphericalHecke
