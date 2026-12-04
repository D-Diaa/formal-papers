module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.CayleyDoublingEmbedding

import Mathlib.Tactic.Group

/-!
# Split Siegel Iwasawa Decomposition and Doubling Compact Compatibility

This module develops the split-place compact open subgroups $K_{2n}, K_n$, Cayley doubling
integrality compatibility, the split Siegel Iwasawa decomposition
$\mathrm{U}(n, n)(F \times F) = P_S(F \times F) \cdot K_{2n}$, and uniqueness of the Levi
determinant valuation over non-Archimedean local fields, proved unconditionally from standard Lean
axioms.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open UnitarySimilitude PaperLib.UnitarySiegelEisenstein

namespace UnitaryDoubling

private def sumToFinGL (n : ℕ) (F : Type*) [CommRing F] :
    GL (Fin n ⊕ Fin n) F ≃* GL (Fin (n + n)) F where
  toFun g :=
    { val := g.val.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      inv := (g⁻¹).val.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      val_inv := by
        rw [submatrix_mul_equiv, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          submatrix_one_equiv]
      inv_val := by
        rw [submatrix_mul_equiv, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          submatrix_one_equiv] }
  invFun g :=
    { val := g.val.submatrix finSumFinEquiv finSumFinEquiv
      inv := (g⁻¹).val.submatrix finSumFinEquiv finSumFinEquiv
      val_inv := by
        rw [submatrix_mul_equiv, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          submatrix_one_equiv]
      inv_val := by
        rw [submatrix_mul_equiv, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          submatrix_one_equiv] }
  left_inv g := Units.ext <| by ext i j; simp
  right_inv g := Units.ext <| by ext i j; simp
  map_mul' a b := Units.ext <| by simp [submatrix_mul_equiv]

theorem cayleyDoublingGL_split_mem_integral (n : ℕ) (F : Type*) [Field F] [ValuativeRel F] :
    cayleyDoublingGL (splitUnitaryForm n F) (splitTraceOne F) (splitTraceOne_add_star F) ∈
      GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) (swapProdIntegerSubring F) := by
  have hH : ∀ i j, (splitUnitaryForm n F).val i j ∈ swapProdIntegerSubring F := fun i j ↦ by
    rw [coe_splitUnitaryForm, SwapProd.skewForm_def, mem_swapProdIntegerSubring_iff,
      SwapProd.fst_pairMatrix, SwapProd.snd_pairMatrix]
    refine ⟨?_, ?_⟩
    · rw [Matrix.one_apply]; split_ifs <;> [exact (𝒪[F]).one_mem; exact (𝒪[F]).zero_mem]
    · rw [Matrix.neg_apply, Matrix.transpose_one, Matrix.one_apply]
      split_ifs <;> [exact neg_mem (𝒪[F]).one_mem; exact neg_mem (𝒪[F]).zero_mem]
  have hH_inv_eq : ((splitUnitaryForm n F)⁻¹).val = (splitUnitaryForm n F).val := by
    have hmul : splitUnitaryForm n F * splitUnitaryForm n F = 1 :=
      Units.ext (by
        rw [Units.val_mul, Units.val_one, coe_splitUnitaryForm, SwapProd.skewForm_def,
          Matrix.transpose_one, SwapProd.pairMatrix_mul, mul_one, neg_mul, mul_neg, neg_neg,
          one_mul, SwapProd.pairMatrix_one])
    exact congrArg Units.val (inv_eq_of_mul_eq_one_right hmul)
  have hHinv : ∀ i j, ((splitUnitaryForm n F)⁻¹).val i j ∈
      swapProdIntegerSubring F := fun i j ↦ by
    rw [hH_inv_eq]; exact hH i j
  have hδ : splitTraceOne F ∈ swapProdIntegerSubring F := splitTraceOne_mem_swapProdIntegerSubring F
  have hδs : star (splitTraceOne F) ∈ swapProdIntegerSubring F :=
    star_mem_swapProdIntegerSubring hδ
  have h1 : ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) (SwapProd F)) i j ∈
      swapProdIntegerSubring F := fun i j ↦ by
    rw [Matrix.one_apply]; split_ifs
    · exact (swapProdIntegerSubring F).one_mem
    · exact (swapProdIntegerSubring F).zero_mem
  rw [GeneralLinearGroup.mem_integralSubgroup_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [coe_cayleyDoublingGL, cayleyDoublingMatrix_def]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    · exact h1 i j
    · exact neg_mem (mul_mem hδ (hH i j))
    · exact neg_mem (h1 i j)
    · exact neg_mem (mul_mem hδs (hH i j))
  · rw [coe_cayleyDoublingGL_inv]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    · exact mul_mem hδs (h1 i j)
    · exact neg_mem (mul_mem hδ (h1 i j))
    · exact neg_mem (hHinv i j)
    · exact neg_mem (hHinv i j)

section SplitSiegelIwasawa

variable (n : ℕ) (F : Type*) [Field F] [ValuativeRel F]

/-- Maximal compact subgroup $K_{2n} = \mathrm{U}(n, n)(\mathcal{O}_E)$ at a split place
$E = F \times F$. -/
noncomputable def splitSiegelCompact : Subgroup (unitaryGroupNN n (SwapProd F)) :=
  (GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) (swapProdIntegerSubring F)).subgroupOf
    (unitaryGroupNN n (SwapProd F))

/-- Maximal compact subgroup $K_n = \mathrm{U}(H)(\mathcal{O}_E)$ at a split place
$E = F \times F$. -/
noncomputable def splitUnitaryCompact : Subgroup (U (splitUnitaryForm n F).val) :=
  (GeneralLinearGroup.integralSubgroup (Fin n) (swapProdIntegerSubring F)).subgroupOf
    (U (splitUnitaryForm n F).val)

variable {n F}

@[simp, grind =] theorem mem_splitSiegelCompact_iff {g : unitaryGroupNN n (SwapProd F)} :
    g ∈ splitSiegelCompact n F ↔
      g.1 ∈ GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) (swapProdIntegerSubring F) :=
  Iff.rfl

@[simp, grind =] theorem mem_splitUnitaryCompact_iff {g : U (splitUnitaryForm n F).val} :
    g ∈ splitUnitaryCompact n F ↔
      g.1 ∈ GeneralLinearGroup.integralSubgroup (Fin n) (swapProdIntegerSubring F) :=
  Iff.rfl

theorem mem_splitUnitaryCompact_iff_equiv (g : U (splitUnitaryForm n F).val) :
    g ∈ splitUnitaryCompact n F ↔
      splitUnitaryEquivGL n F g ∈ GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] :=
  splitUnitaryEquivGL_mem_integral_iff g

theorem cayleyDoublingEmbed_split_mem_compact {k₁ k₂ : U (splitUnitaryForm n F).val}
    (hk₁ : k₁ ∈ splitUnitaryCompact n F) (hk₂ : k₂ ∈ splitUnitaryCompact n F) :
    cayleyDoublingEmbed (splitUnitaryForm n F) (conjTranspose_splitUnitaryForm n F)
      (splitTraceOne F) (splitTraceOne_add_star F) (k₁, k₂) ∈ splitSiegelCompact n F := by
  rw [mem_splitSiegelCompact_iff]
  set S := cayleyDoublingGL (splitUnitaryForm n F) (splitTraceOne F) (splitTraceOne_add_star F)
  have hS : S ∈ GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) (swapProdIntegerSubring F) :=
    cayleyDoublingGL_split_mem_integral n F
  have hbinv : (blockDiagPairGL k₁.1 k₂.1)⁻¹ = blockDiagPairGL k₁.1⁻¹ k₂.1⁻¹ := by
    have hmul : blockDiagPairGL k₁.1 k₂.1 * blockDiagPairGL k₁.1⁻¹ k₂.1⁻¹ = 1 := by
      rw [← blockDiagPairGL_mul, mul_inv_cancel, mul_inv_cancel]
      exact Units.ext <| by
        rw [coe_blockDiagPairGL, Units.val_one, Units.val_one, fromBlocks_one]
    exact inv_eq_of_mul_eq_one_right hmul
  have hblk : blockDiagPairGL k₁.1 k₂.1 ∈
      GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) (swapProdIntegerSubring F) := by
    rw [mem_splitUnitaryCompact_iff, GeneralLinearGroup.mem_integralSubgroup_iff] at hk₁ hk₂
    rw [GeneralLinearGroup.mem_integralSubgroup_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rcases i with i | i <;> rcases j with j | j <;>
        simp only [coe_blockDiagPairGL, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      · exact hk₁.1 i j
      · exact (swapProdIntegerSubring F).zero_mem
      · exact (swapProdIntegerSubring F).zero_mem
      · exact hk₂.1 i j
    · rw [hbinv]
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [coe_blockDiagPairGL, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      · exact hk₁.2 i j
      · exact (swapProdIntegerSubring F).zero_mem
      · exact (swapProdIntegerSubring F).zero_mem
      · exact hk₂.2 i j
  have hcoe : (cayleyDoublingEmbed (splitUnitaryForm n F) (conjTranspose_splitUnitaryForm n F)
      (splitTraceOne F) (splitTraceOne_add_star F) (k₁, k₂)).1 =
      S⁻¹ * blockDiagPairGL k₁.1 k₂.1 * S := Units.ext <| by
    rw [cayleyDoublingEmbed_coe, Units.val_mul, Units.val_mul, coe_blockDiagPairGL,
      coe_cayleyDoublingGL]
  rw [hcoe]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hS) hblk) hS

theorem unitaryGroupNNSwapProdEquiv_mem_integral_iff (g : unitaryGroupNN n (SwapProd F)) :
    g ∈ splitSiegelCompact n F ↔
      unitaryGroupNNSwapProdEquiv n F g ∈
        GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[F] := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [unitaryGroupNNSwapProdEquiv_apply]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hmem := (mem_swapProdIntegerSubring_iff.mp (h1 i j)).1
      simpa [GeneralLinearGroup.map, Units.coe_map, RingHom.mapMatrix_apply,
        SwapProd.fstRingHom_apply] using hmem
    · rw [← map_inv]
      have hmem := (mem_swapProdIntegerSubring_iff.mp (h2 i j)).1
      simpa [GeneralLinearGroup.map, Units.coe_map, RingHom.mapMatrix_apply,
        SwapProd.fstRingHom_apply] using hmem
  · set g₁ := unitaryGroupNNSwapProdEquiv n F g
    set g₂ := splitCompanionGL (splitSkewFormGL n F) g₁ 1
    have hJ : splitSkewFormGL n F ∈ GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[F] := by
      have hblk : ∀ (A B C D : Matrix (Fin n) (Fin n) F),
          (∀ i j, A i j ∈ 𝒪[F]) → (∀ i j, B i j ∈ 𝒪[F]) →
          (∀ i j, C i j ∈ 𝒪[F]) → (∀ i j, D i j ∈ 𝒪[F]) →
          ∀ i j, Matrix.fromBlocks A B C D i j ∈ 𝒪[F] := fun A B C D hA hB hC hD i j ↦ by
        rcases i with i | i <;> rcases j with j | j <;>
          [exact hA i j; exact hB i j; exact hC i j; exact hD i j]
      have h1 : ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := fun i j ↦ by
        rw [Matrix.one_apply]; split_ifs <;> [exact (𝒪[F]).one_mem; exact (𝒪[F]).zero_mem]
      have hJinv : ((splitSkewFormGL n F)⁻¹).val = -splitSkewForm n F := by
        have hmul : (splitSkewFormGL n F).val * (-splitSkewForm n F) = 1 := by
          rw [coe_splitSkewFormGL, Matrix.mul_neg, splitSkewForm_mul_self, neg_neg]
        have hm := congrArg (fun M ↦ ((splitSkewFormGL n F)⁻¹).val * M) hmul
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
          Matrix.mul_one] at hm
        exact hm.symm
      refine ⟨?_, ?_⟩
      · rw [coe_splitSkewFormGL, splitSkewForm_def]
        exact hblk 0 1 (-1) 0 (fun _ _ ↦ (𝒪[F]).zero_mem) h1 (fun i j ↦ neg_mem (h1 i j))
          (fun _ _ ↦ (𝒪[F]).zero_mem)
      · rw [hJinv, splitSkewForm_def, fromBlocks_neg, neg_zero, neg_neg]
        exact hblk 0 (-1) 1 0 (fun _ _ ↦ (𝒪[F]).zero_mem) (fun i j ↦ neg_mem (h1 i j)) h1
          (fun _ _ ↦ (𝒪[F]).zero_mem)
    have hcomp : g₂ ∈ GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[F] := by
      have hsymm_mem := ((unitaryGroupNNSwapProdEquiv n F).symm g₁).2
      have hsymm_coe : ((unitaryGroupNNSwapProdEquiv n F).symm g₁).1 =
          SwapProd.pairGL g₁ g₂ :=
        unitaryGroupNNSwapProdEquiv_symm_coe g₁
      rw [mem_unitaryGroupNN_iff, hsymm_coe] at hsymm_mem
      have hform : g₁.val * splitSkewForm n F * g₂.valᵀ = splitSkewForm n F := by
        have h1 := congrArg (Matrix.map · (SwapProd.fstRingHom (R := F))) hsymm_mem
        have hlhs : (SwapProd.pairGL g₁ g₂).val * splitSkewForm n (SwapProd F) *
            (SwapProd.pairGL g₁ g₂).valᴴ =
            SwapProd.pairMatrix (g₁.val * splitSkewForm n F * g₂.valᵀ)
              (g₂.val * (-(splitSkewForm n F)ᵀ) * g₁.valᵀ) := by
          rw [splitSkewForm_swapProd_eq, SwapProd.coe_pairGL, SwapProd.skewForm_def,
            SwapProd.conjTranspose_pairMatrix, SwapProd.pairMatrix_mul, SwapProd.pairMatrix_mul]
        rw [hlhs, splitSkewForm_swapProd_eq, SwapProd.skewForm_def,
          SwapProd.map_fstRingHom_pairMatrix, SwapProd.map_fstRingHom_pairMatrix] at h1
        exact h1
      have hval : (g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
          (splitSkewForm n F)ᵀ * ((g₁⁻¹).val)ᵀ * ((-splitSkewForm n F)ᵀ) := by
        have hm := congrArg (fun M ↦
          (-splitSkewForm n F) * ((g₁⁻¹).val * M)) hform
        have hJ1 : (-splitSkewForm n F) * (splitSkewForm n F) = 1 := by
          rw [Matrix.neg_mul, splitSkewForm_mul_self, neg_neg]
        rw [← Matrix.mul_assoc ((g₁⁻¹).val) (g₁.val * splitSkewForm n F),
          ← Matrix.mul_assoc ((g₁⁻¹).val) g₁.val, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.one_mul, ← Matrix.mul_assoc (-splitSkewForm n F)
            (splitSkewForm n F), hJ1, Matrix.one_mul] at hm
        have htr := congrArg Matrix.transpose hm
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at htr
        simpa [Matrix.mul_assoc] using htr
      have hinv_val : ((g₂⁻¹ : GL (Fin n ⊕ Fin n) F) :
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
          (-splitSkewForm n F)ᵀ * (g₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)ᵀ *
            (splitSkewForm n F)ᵀ := by
        have hmul : g₂.val * ((-splitSkewForm n F)ᵀ * g₁.valᵀ * (splitSkewForm n F)ᵀ) = 1 := by
          rw [hval]
          have hJJ2 : (splitSkewForm n F)ᵀ * (-splitSkewForm n F)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, Matrix.neg_mul, splitSkewForm_mul_self, neg_neg,
              Matrix.transpose_one]
          have hgg : ((g₁⁻¹).val)ᵀ * g₁.valᵀ = 1 := by
            rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              Matrix.transpose_one]
          calc ((splitSkewForm n F)ᵀ * ((g₁⁻¹).val)ᵀ * (-splitSkewForm n F)ᵀ) *
                  ((-splitSkewForm n F)ᵀ * g₁.valᵀ * (splitSkewForm n F)ᵀ)
              = (splitSkewForm n F)ᵀ * ((g₁⁻¹).val)ᵀ *
                  (((-splitSkewForm n F)ᵀ * (-splitSkewForm n F)ᵀ) * g₁.valᵀ) *
                  (splitSkewForm n F)ᵀ := by simp only [Matrix.mul_assoc]
            _ = (splitSkewForm n F)ᵀ * ((g₁⁻¹).val)ᵀ *
                  ((-1) * g₁.valᵀ) * (splitSkewForm n F)ᵀ := by
                  have : (-splitSkewForm n F)ᵀ * (-splitSkewForm n F)ᵀ = -1 := by
                    rw [← Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
                      splitSkewForm_mul_self, Matrix.transpose_neg, Matrix.transpose_one]
                  rw [this]
            _ = (splitSkewForm n F)ᵀ * (((g₁⁻¹).val)ᵀ * g₁.valᵀ) *
                  (-splitSkewForm n F)ᵀ := by
                  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.transpose_neg,
                    Matrix.mul_assoc]
            _ = 1 := by rw [hgg, Matrix.mul_one, hJJ2]
        have hin := congrArg (fun M ↦ ((g₂⁻¹ : GL _ F) : Matrix _ _ F) * M) hmul
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
          Matrix.mul_one] at hin
        exact hin.symm
      have hJ' : ∀ a b, splitSkewForm n F a b ∈ 𝒪[F] := fun a b ↦ by
        rw [← coe_splitSkewFormGL]; exact hJ.1 a b
      have hJinv'' : ((splitSkewFormGL n F)⁻¹).val = -splitSkewForm n F := by
        have hmul : (splitSkewFormGL n F).val * (-splitSkewForm n F) = 1 := by
          rw [coe_splitSkewFormGL, Matrix.mul_neg, splitSkewForm_mul_self, neg_neg]
        have hm := congrArg (fun M ↦ ((splitSkewFormGL n F)⁻¹).val * M) hmul
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
          Matrix.mul_one] at hm
        exact hm.symm
      have hJ2' : ∀ a b, (-splitSkewForm n F) a b ∈ 𝒪[F] := fun a b ↦ by
        rw [← hJinv'']; exact hJ.2 a b
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [hval]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact (𝒪[F]).sum_mem fun k _ ↦ (𝒪[F]).mul_mem
          ((𝒪[F]).sum_mem fun l _ ↦ (𝒪[F]).mul_mem (hJ' l i) (h.2 k l)) (hJ2' j k)
      · rw [hinv_val]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact (𝒪[F]).sum_mem fun k _ ↦ (𝒪[F]).mul_mem
          ((𝒪[F]).sum_mem fun l _ ↦ (𝒪[F]).mul_mem (hJ2' l i) (h.1 k l)) (hJ' j k)
    have hg_eq : g = (unitaryGroupNNSwapProdEquiv n F).symm g₁ :=
      ((unitaryGroupNNSwapProdEquiv n F).symm_apply_apply g).symm
    have hpair : g.1 = SwapProd.pairGL g₁ g₂ := by
      conv_lhs => rw [hg_eq]
      exact unitaryGroupNNSwapProdEquiv_symm_coe g₁
    rw [mem_splitSiegelCompact_iff, hpair, GeneralLinearGroup.mem_integralSubgroup_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [SwapProd.coe_pairGL, mem_swapProdIntegerSubring_iff, SwapProd.fst_pairMatrix,
        SwapProd.snd_pairMatrix]
      exact ⟨h.1 i j, hcomp.1 i j⟩
    · have hpinv : ((SwapProd.pairGL g₁ g₂)⁻¹ : GL (Fin n ⊕ Fin n) (SwapProd F)).val =
          SwapProd.pairMatrix (g₁⁻¹).val (g₂⁻¹).val := by
        have hm1 : SwapProd.pairMatrix g₁.val g₂.val *
            SwapProd.pairMatrix (g₁⁻¹).val (g₂⁻¹).val = 1 := by
          rw [SwapProd.pairMatrix_mul, ← Units.val_mul, mul_inv_cancel, ← Units.val_mul,
            mul_inv_cancel, Units.val_one, SwapProd.pairMatrix_one]
        have h1 := congrArg (fun M ↦ ((SwapProd.pairGL g₁ g₂)⁻¹ : GL _ (SwapProd F)).val * M) hm1
        rw [← Matrix.mul_assoc, ← SwapProd.coe_pairGL, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.one_mul, Matrix.mul_one] at h1
        exact h1.symm
      rw [hpinv, mem_swapProdIntegerSubring_iff, SwapProd.fst_pairMatrix, SwapProd.snd_pairMatrix]
      exact ⟨h.2 i j, hcomp.2 i j⟩

omit [ValuativeRel F] in
theorem symm_unitaryGroupNNSwapProdEquiv_mem_siegelParabolic_of_toBlocks₂₁
    (p₁ : GL (Fin n ⊕ Fin n) F) (hp₁ : p₁.val.toBlocks₂₁ = 0) :
    (unitaryGroupNNSwapProdEquiv n F).symm p₁ ∈ siegelParabolic n (SwapProd F) := by
  set p := (unitaryGroupNNSwapProdEquiv n F).symm p₁
  have hp_fst : GeneralLinearGroup.map (SwapProd.fstRingHom (R := F)) p.1 = p₁ := by
    rw [← unitaryGroupNNSwapProdEquiv_apply, MulEquiv.apply_symm_apply]
  have hfst_block : ∀ i j, (p.1.val.toBlocks₂₁ i j).fst = 0 := fun i j ↦ by
    have h0 : p₁.val.toBlocks₂₁ i j = 0 := by simpa using congrFun (congrFun hp₁ i) j
    rw [← hp_fst] at h0
    change SwapProd.fstRingHom (p.1.val.toBlocks₂₁ i j) = 0 at h0
    rw [SwapProd.fstRingHom_apply] at h0
    exact h0
  have hsnd_block : ∀ i j, (p.1.val.toBlocks₂₁ i j).snd = 0 := by
    let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
      p.1.val.map (SwapProd.sndRingHom (R := F))
    have hunit : p₁.val * splitSkewForm n F * Mᵀ = splitSkewForm n F := by
      have hmem := mem_unitaryGroupNN_iff.mp p.2
      have hmap := congrArg (Matrix.map · (SwapProd.fstRingHom (R := F))) hmem
      have hmap_M : (p.1.valᴴ).map (SwapProd.fstRingHom (R := F)) = Mᵀ := by
        ext i j
        simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
          SwapProd.fstRingHom_apply, M, SwapProd.sndRingHom_apply]
        rfl
      have hmap_J : (splitSkewForm n (SwapProd F)).map (SwapProd.fstRingHom (R := F)) =
          splitSkewForm n F := by
        rw [splitSkewForm_swapProd_eq, SwapProd.skewForm_def, SwapProd.map_fstRingHom_pairMatrix]
      have hmap_p : p.1.val.map (SwapProd.fstRingHom (R := F)) = p₁.val := by
        simpa [GeneralLinearGroup.map, Units.coe_map] using
          congrArg (fun x : GL (Fin n ⊕ Fin n) F ↦ x.val) hp_fst
      simpa only [Matrix.map_mul, hmap_M, hmap_J, hmap_p] using hmap
    let A₁ := p₁.val.toBlocks₁₁; let B₁ := p₁.val.toBlocks₁₂; let D₁ := p₁.val.toBlocks₂₂
    have hp₁_blk : p₁.val = Matrix.fromBlocks A₁ B₁ 0 D₁ := by
      rw [← hp₁]; exact (fromBlocks_toBlocks p₁.val).symm
    let A₂ := M.toBlocks₁₁; let B₂ := M.toBlocks₁₂
    let C₂ := M.toBlocks₂₁; let D₂ := M.toBlocks₂₂
    have hM_blk : M = Matrix.fromBlocks A₂ B₂ C₂ D₂ := (fromBlocks_toBlocks M).symm
    rw [hp₁_blk, hM_blk, fromBlocks_transpose, splitSkewForm_def, fromBlocks_multiply,
      fromBlocks_multiply] at hunit
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
      Matrix.neg_mul, fromBlocks_inj] at hunit
    have h21 : -(D₁ * A₂ᵀ) = -1 := hunit.2.2.1
    have h22 : -(D₁ * C₂ᵀ) = 0 := hunit.2.2.2
    have hDA : D₁ * A₂ᵀ = 1 := neg_inj.mp h21
    have hAD : A₂ᵀ * D₁ = 1 := mul_eq_one_comm.mp hDA
    have hDC : D₁ * C₂ᵀ = 0 := neg_eq_zero.mp h22
    have hC2T : C₂ᵀ = 0 := by
      have hm := congrArg (A₂ᵀ * ·) hDC
      rw [← Matrix.mul_assoc, hAD, Matrix.one_mul, Matrix.mul_zero] at hm
      exact hm
    intro i j
    have h0 := congrFun (congrFun hC2T j) i
    change SwapProd.sndRingHom (p.1.val.toBlocks₂₁ i j) = 0 at h0
    rw [SwapProd.sndRingHom_apply] at h0
    exact h0
  rw [PaperLib.UnitarySiegelEisenstein.mem_siegelParabolic_iff]
  refine Matrix.ext fun i j ↦ SwapProd.ext ?_ ?_
  · rw [Matrix.zero_apply, ← SwapProd.fstRingHom_apply (0 : SwapProd F), map_zero]
    exact hfst_block i j
  · rw [Matrix.zero_apply, ← SwapProd.sndRingHom_apply (0 : SwapProd F), map_zero]
    exact hsnd_block i j

section SplitTopological

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Split Siegel Iwasawa decomposition**:
$\mathrm{U}(n, n)(F \times F) = P_S(F \times F) \cdot K_{2n}$. -/
theorem exists_split_siegel_iwasawa (g : unitaryGroupNN n (SwapProd F)) :
    ∃ p ∈ siegelParabolic n (SwapProd F), ∃ k ∈ splitSiegelCompact n F, g = p * k := by
  let g₁ := sumToFinGL n F (unitaryGroupNNSwapProdEquiv n F g)
  obtain ⟨b, hb_mem, k₀, hk₀_mem, hgbk⟩ :=
    GeneralLinearGroup.exists_iwasawa_upper F (n + n) g₁
  let p₁ : GL (Fin n ⊕ Fin n) F := (sumToFinGL n F).symm b
  let k₁ : GL (Fin n ⊕ Fin n) F := (sumToFinGL n F).symm k₀
  have hp₁_21 : p₁.val.toBlocks₂₁ = 0 := by
    ext i j
    change (b.val.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inr i) (Sum.inl j) = 0
    rw [Matrix.submatrix_apply]
    refine (TauCeti.UpperTriangularGroup.mem_iff.mp hb_mem) ?_
    rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    change (Fin.castAdd n j).val < (Fin.natAdd n i).val
    rw [Fin.val_castAdd, Fin.val_natAdd]
    omega
  have hk₁_mem : k₁ ∈ GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[F] := by
    rw [GeneralLinearGroup.mem_integralSubgroup_iff] at hk₀_mem ⊢
    exact ⟨fun i j ↦ hk₀_mem.1 _ _, fun i j ↦ hk₀_mem.2 _ _⟩
  refine ⟨(unitaryGroupNNSwapProdEquiv n F).symm p₁,
    symm_unitaryGroupNNSwapProdEquiv_mem_siegelParabolic_of_toBlocks₂₁ p₁ hp₁_21,
    (unitaryGroupNNSwapProdEquiv n F).symm k₁,
    (unitaryGroupNNSwapProdEquiv_mem_integral_iff _).mpr ?_,
    ?_⟩
  · simpa only [MulEquiv.apply_symm_apply] using hk₁_mem
  · apply (unitaryGroupNNSwapProdEquiv n F).injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply (sumToFinGL n F).injective
    simpa [g₁, p₁, k₁, map_mul] using hgbk

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Well-definedness of the split Levi determinant valuation under Siegel Iwasawa decomposition. -/
theorem split_siegel_iwasawa_levi_det_valuation
    {p₁ p₂ : siegelParabolic n (SwapProd F)} {k₁ k₂ : splitSiegelCompact n F}
    (heq : (p₁ : unitaryGroupNN n (SwapProd F)) * k₁ = p₂ * k₂)
    {b₁ b₂ : HermitianMat n (SwapProd F)} {a₁ a₂ : GL (Fin n) (SwapProd F)}
    (hp₁ : (p₁ : unitaryGroupNN n (SwapProd F)) = siegelUnipotent b₁ * siegelLeviHom n _ a₁)
    (hp₂ : (p₂ : unitaryGroupNN n (SwapProd F)) = siegelUnipotent b₂ * siegelLeviHom n _ a₂) :
    valuation F a₁.val.det.fst = valuation F a₂.val.det.fst ∧
      valuation F a₁.val.det.snd = valuation F a₂.val.det.snd := by
  have hcomp : (p₂⁻¹ * p₁ : unitaryGroupNN n (SwapProd F)) ∈ splitSiegelCompact n F := by
    have hmul : (p₂ : unitaryGroupNN n (SwapProd F))⁻¹ * p₁ = k₂ * k₁⁻¹ :=
      eq_mul_inv_of_mul_eq <| by rw [mul_assoc, heq, inv_mul_cancel_left]
    change (p₂ : unitaryGroupNN n (SwapProd F))⁻¹ * p₁ ∈ splitSiegelCompact n F
    rw [hmul]
    exact (splitSiegelCompact n F).mul_mem k₂.2 ((splitSiegelCompact n F).inv_mem k₁.2)
  have hq : (p₂⁻¹ * p₁ : unitaryGroupNN n (SwapProd F)) =
      siegelUnipotent (hermCongruence (a₂⁻¹).val (b₁ - b₂)) *
        siegelLeviHom n _ (a₂⁻¹ * a₁) := by
    have h1 : (p₂ : unitaryGroupNN n (SwapProd F))⁻¹ * p₁ =
        ((siegelLeviHom n _ a₂)⁻¹ * siegelUnipotent (-b₂)) *
          (siegelUnipotent b₁ * siegelLeviHom n _ a₁) := by
      rw [hp₁, hp₂, _root_.mul_inv_rev, ← siegelUnipotent_neg]
    change (p₂ : unitaryGroupNN n (SwapProd F))⁻¹ * p₁ = _
    rw [h1, ← map_inv, mul_assoc (siegelLeviHom n _ a₂⁻¹),
      ← mul_assoc (siegelUnipotent (-b₂)), ← siegelUnipotent_add,
      show (-b₂ + b₁ : HermitianMat n (SwapProd F)) = b₁ - b₂ by abel,
      ← mul_assoc (siegelLeviHom n _ a₂⁻¹),
      show siegelLeviHom n _ a₂⁻¹ * siegelUnipotent (b₁ - b₂) * siegelLeviHom n _ a₁ =
        (siegelLeviHom n _ a₂⁻¹ * siegelUnipotent (b₁ - b₂) * (siegelLeviHom n _ a₂⁻¹)⁻¹) *
          (siegelLeviHom n _ a₂⁻¹ * siegelLeviHom n _ a₁) by
        rw [mul_assoc (_ * siegelUnipotent (b₁ - b₂)), inv_mul_cancel_left],
      siegelLeviHom_conj_siegelUnipotent, ← map_mul]
  have ha_mem :
      a₂⁻¹ * a₁ ∈ GeneralLinearGroup.integralSubgroup (Fin n) (swapProdIntegerSubring F) := by
    rw [GeneralLinearGroup.mem_integralSubgroup_iff]
    rw [mem_splitSiegelCompact_iff, hq, GeneralLinearGroup.mem_integralSubgroup_iff] at hcomp
    have h11 : ((siegelUnipotent (hermCongruence (a₂⁻¹).val (b₁ - b₂)) *
        siegelLeviHom n _ (a₂⁻¹ * a₁)).1.val.toBlocks₁₁) = (a₂⁻¹ * a₁).val := by
      change ((siegelUnipotent (hermCongruence (a₂⁻¹).val (b₁ - b₂))).1.val *
        (siegelLeviHom n _ (a₂⁻¹ * a₁)).1.val).toBlocks₁₁ = _
      rw [siegelUnipotent_coe, siegelLeviHom_coe, fromBlocks_multiply]
      simp
    have h11_inv : (((siegelUnipotent (hermCongruence (a₂⁻¹).val (b₁ - b₂)) *
        siegelLeviHom n _ (a₂⁻¹ * a₁)).1⁻¹).val.toBlocks₁₁) =
        ((a₂⁻¹ * a₁)⁻¹).val := by
      rw [← Subgroup.coe_inv, _root_.mul_inv_rev, ← map_inv, ← siegelUnipotent_neg,
        Subgroup.coe_mul, Units.val_mul, siegelLeviHom_coe, siegelUnipotent_coe,
        fromBlocks_multiply]
      simp
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have := hcomp.1 (Sum.inl i) (Sum.inl j)
      simpa only [← h11, toBlocks₁₁, Matrix.of_apply] using this
    · have := hcomp.2 (Sum.inl i) (Sum.inl j)
      simpa only [← h11_inv, toBlocks₁₁, Matrix.of_apply] using this
  have hval_one : ∀ (u : GL (Fin n) (SwapProd F)),
      u ∈ GeneralLinearGroup.integralSubgroup (Fin n) (swapProdIntegerSubring F) →
      valuation F u.val.det.fst = 1 ∧ valuation F u.val.det.snd = 1 := by
    intro u hu
    have hdet_mem : ∀ (v : GL (Fin n) (SwapProd F)),
        v ∈ GeneralLinearGroup.integralSubgroup (Fin n) (swapProdIntegerSubring F) →
        v.val.det ∈ swapProdIntegerSubring F := by
      intro v hv
      rw [Matrix.det_apply]
      exact (swapProdIntegerSubring F).sum_mem fun σ _ ↦
        (swapProdIntegerSubring F).zsmul_mem
          ((swapProdIntegerSubring F).prod_mem fun i _ ↦ hv.1 (σ i) i) _
    have hdm := mem_swapProdIntegerSubring_iff.mp (hdet_mem u hu)
    have hdim := mem_swapProdIntegerSubring_iff.mp
      (hdet_mem u⁻¹ ((GeneralLinearGroup.integralSubgroup (Fin n) _).inv_mem hu))
    have hmul : u.val.det * (u⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have hmfst : u.val.det.fst * (u⁻¹).val.det.fst = 1 :=
      congrArg SwapProd.fst hmul
    have hmsnd : u.val.det.snd * (u⁻¹).val.det.snd = 1 :=
      congrArg SwapProd.snd hmul
    have hval1 : ∀ {x y : F}, x ∈ 𝒪[F] → y ∈ 𝒪[F] → x * y = 1 → valuation F x = 1 := by
      intro x y hx hy hxy
      have hvx : valuation F x ≤ 1 := (Valuation.mem_integer_iff _ _).mp hx
      have hvy : valuation F y ≤ 1 := (Valuation.mem_integer_iff _ _).mp hy
      have hprod : valuation F x * valuation F y = 1 := by
        rw [← map_mul, hxy, map_one]
      have hy_pos : 0 < valuation F y :=
        pos_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
      by_contra hne
      have hlt : valuation F x < 1 := lt_of_le_of_ne hvx hne
      have : valuation F x * valuation F y < 1 := by
        calc valuation F x * valuation F y < 1 * valuation F y :=
              mul_lt_mul_of_pos_right hlt hy_pos
          _ = valuation F y := one_mul _
          _ ≤ 1 := hvy
      exact this.ne hprod
    exact ⟨hval1 hdm.1 hdim.1 hmfst, hval1 hdm.2 hdim.2 hmsnd⟩
  have ⟨hfst, hsnd⟩ := hval_one (a₂⁻¹ * a₁) ha_mem
  have hfst_eq : (a₂⁻¹ * a₁).val.det.fst = (a₂.val.det.fst)⁻¹ * a₁.val.det.fst := by
    have ha2 : a₂.val.det.fst * (a₂⁻¹).val.det.fst = 1 :=
      congrArg SwapProd.fst (show a₂.val.det * (a₂⁻¹).val.det = 1 by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one])
    have hinv : (a₂⁻¹).val.det.fst = (a₂.val.det.fst)⁻¹ :=
      (inv_eq_of_mul_eq_one_right ha2).symm
    rw [← hinv, Units.val_mul, Matrix.det_mul]; rfl
  have hsnd_eq : (a₂⁻¹ * a₁).val.det.snd = (a₂.val.det.snd)⁻¹ * a₁.val.det.snd := by
    have ha2 : a₂.val.det.snd * (a₂⁻¹).val.det.snd = 1 :=
      congrArg SwapProd.snd (show a₂.val.det * (a₂⁻¹).val.det = 1 by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one])
    have hinv : (a₂⁻¹).val.det.snd = (a₂.val.det.snd)⁻¹ :=
      (inv_eq_of_mul_eq_one_right ha2).symm
    rw [← hinv, Units.val_mul, Matrix.det_mul]; rfl
  constructor
  · have h1 : (valuation F a₂.val.det.fst)⁻¹ * valuation F a₁.val.det.fst = 1 := by
      rw [← map_inv₀, ← map_mul, ← hfst_eq, hfst]
    exact (eq_of_inv_mul_eq_one h1).symm
  · have h1 : (valuation F a₂.val.det.snd)⁻¹ * valuation F a₁.val.det.snd = 1 := by
      rw [← map_inv₀, ← map_mul, ← hsnd_eq, hsnd]
    exact (eq_of_inv_mul_eq_one h1).symm

end SplitTopological

end SplitSiegelIwasawa

end UnitaryDoubling
