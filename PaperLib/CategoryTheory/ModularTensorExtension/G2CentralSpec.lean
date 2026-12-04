module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2GenericCharacter

/-!
# Base-Change Specialization of Central Operators $C_1$ and $C_2$

This module establishes the base-change compatibility of the associator linear maps `assocLin` and
`assocLinInv`, the braiding maps of `V = g2FundMod` and `V ⊗ V` against tensor powers `P_n`, and
the central double-braid operators `g2Char1PowHom` ($C_1$) and `g2Char2PowHom` ($C_2$) under
specialization at `v₀ = g2RootOfUnityUnit k` via `evalAt (g2RootOfUnity k)`.

The main outputs are:
- `g2Char1PowHom_hasMatEntries`, `mapMat_g2Char1PowHom`, `g2Char1SpecHom`, `g2Char1SpecHom_toFun`;
- `g2Char2PowHom_hasMatEntries`, `mapMat_g2Char2PowHom`, `g2Char2SpecHom`, `g2Char2SpecHom_toFun`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section CentralSpec

/-! ### Local Unfolding Helpers for Imported Definitions -/

private lemma g2AdjProjDenom_eq {F : Type*} [Field F] (v : Fˣ) :
    g2AdjProjDenom v =
      (-1 - (v : F) ^ 2) * (-1 + (v : F) ^ (-6 : ℤ)) * (-1 - (v : F) ^ (-12 : ℤ)) := rfl

private lemma g2Char1OpHom_eq {F : Type*} [Field F] {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (M : G2WeightMod F v) :
    g2Char1OpHom hv hv2 M =
      leftPartialTraceDoubleBraidHom hv (g2FundMod v hv hv2) M
        (g2FundEvHom hv hv2) (g2FundCoevHom hv hv2) := rfl

private lemma g2Char2OpHom_eq {F : Type*} [Field F] {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (M : G2WeightMod F v) :
    g2Char2OpHom hv hv2 M =
      leftPartialTraceDoubleBraidHom hv
        ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) M
        (g2Fund2EvHom hv hv2) (g2AdjCoevHom hv hv2) := rfl

private lemma g2Char1PowHom_toFun_eq (n : ℕ) :
    (g2Char1PowHom n).toFun =
      (g2Char1OpHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)).toFun := rfl

private lemma g2Char2PowHom_toFun_eq (n : ℕ) :
    (g2Char2PowHom n).toFun =
      (g2Char2OpHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)).toFun := by
  let f : IsDomain ℂ → Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) := fun p ↦
    (@g2Char2OpHom _ (@RatFunc.instField ℂ _ p) g2RatParam
      g2RatParam_valid g2RatParam_sq_add_one_ne_zero
      (@g2FundPow _ (@RatFunc.instField ℂ _ p) g2RatParam
        g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)).toFun
  exact congrArg f (Subsingleton.elim _ _)

/-! ### 1. Associator Base-Change Helpers -/

lemma hasMatEntries_assocLin {F : Type*} [Field F] {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (R : Subring F) :
    HasMatEntries R (assocLin (F := F) (ι := α) (κ := β) (τ := γ)) := by
  rw [← permLin_prodAssoc]
  exact hasMatEntries_permLin R (Equiv.prodAssoc α β γ)

lemma hasMatEntries_assocLinInv {F : Type*} [Field F] {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (R : Subring F) :
    HasMatEntries R (assocLinInv (F := F) (ι := α) (κ := β) (τ := γ)) := by
  rw [← permLin_prodAssoc_symm]
  exact hasMatEntries_permLin R (Equiv.prodAssoc α β γ).symm

@[simp] lemma mapMat_assocLin {F F' : Type*} [Field F] [Field F'] {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {R : Subring F} (φ : R →+* F') :
    mapMat φ (assocLin (F := F) (ι := α) (κ := β) (τ := γ)) (hasMatEntries_assocLin R) =
      assocLin :=
  (mapMat_congr φ _ (hasMatEntries_permLin R (Equiv.prodAssoc α β γ))
    permLin_prodAssoc.symm).trans ((mapMat_permLin φ _).trans permLin_prodAssoc)

@[simp] lemma mapMat_assocLinInv {F F' : Type*} [Field F] [Field F'] {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {R : Subring F} (φ : R →+* F') :
    mapMat φ (assocLinInv (F := F) (ι := α) (κ := β) (τ := γ)) (hasMatEntries_assocLinInv R) =
      assocLinInv :=
  (mapMat_congr φ _ (hasMatEntries_permLin R (Equiv.prodAssoc α β γ).symm)
    permLin_prodAssoc_symm.symm).trans ((mapMat_permLin φ _).trans permLin_prodAssoc_symm)

/-! ### 2. Scalar Regularity at `v₀ = g2RootOfUnityUnit k` -/

lemma evalAt_g2RatParam_eq (k : ℕ) :
    evalAt (g2RootOfUnity k)
      ⟨(g2RatParam : RatFunc ℂ), mem_ratFuncAt_X (g2RootOfUnity k)⟩ =
    (g2RootOfUnityUnit k : ℂ) :=
  evalAt_X (g2RootOfUnity k)

lemma mem_ratFuncAt_g2RatParam_inv (k : ℕ) :
    (g2RatParam : RatFunc ℂ)⁻¹ ∈ ratFuncAt (g2RootOfUnity k) :=
  mem_ratFuncAt_X_inv (g2RootOfUnity_ne_zero k)

lemma mem_ratFuncAt_sq_add_one_inv (k : ℕ) :
    ((g2RatParam : RatFunc ℂ) ^ 2 + 1)⁻¹ ∈ ratFuncAt (g2RootOfUnity k) := by
  have hv := mem_ratFuncAt_X (g2RootOfUnity k)
  have hmem : (g2RatParam : RatFunc ℂ) ^ 2 + 1 ∈ ratFuncAt (g2RootOfUnity k) :=
    (ratFuncAt _).add_mem ((ratFuncAt _).pow_mem hv 2) (ratFuncAt _).one_mem
  refine mem_ratFuncAt_inv hmem ?_
  have heq : (⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1, hmem⟩ : ratFuncAt (g2RootOfUnity k)) =
      ⟨(g2RatParam : RatFunc ℂ), hv⟩ ^ 2 + 1 := rfl
  rw [heq, map_add, map_pow, map_one, evalAt_g2RatParam_eq]
  exact g2RootOfUnityUnit_sq_add_one_ne_zero k

lemma mem_ratFuncAt_adjProjDenom_inv (k : ℕ) (hk : 1 ≤ k) :
    (g2AdjProjDenom g2RatParam)⁻¹ ∈ ratFuncAt (g2RootOfUnity k) := by
  have hv := mem_ratFuncAt_X (g2RootOfUnity k)
  have hvi := mem_ratFuncAt_g2RatParam_inv k
  have hle := laurentSubring_le_of_mem hv hvi
  have hz (n : ℤ) : (g2RatParam : RatFunc ℂ) ^ n ∈ ratFuncAt (g2RootOfUnity k) :=
    hle (mem_laurentSubring_zpow g2RatParam n)
  have h2 : (g2RatParam : RatFunc ℂ) ^ 2 ∈ ratFuncAt (g2RootOfUnity k) :=
    (ratFuncAt _).pow_mem hv 2
  have hmem : g2AdjProjDenom g2RatParam ∈ ratFuncAt (g2RootOfUnity k) := by
    rw [g2AdjProjDenom_eq]
    refine (ratFuncAt _).mul_mem ((ratFuncAt _).mul_mem ?_ ?_) ?_
    · exact (ratFuncAt _).sub_mem ((ratFuncAt _).neg_mem (ratFuncAt _).one_mem) h2
    · exact (ratFuncAt _).add_mem ((ratFuncAt _).neg_mem (ratFuncAt _).one_mem) (hz (-6))
    · exact (ratFuncAt _).sub_mem ((ratFuncAt _).neg_mem (ratFuncAt _).one_mem) (hz (-12))
  refine mem_ratFuncAt_inv hmem ?_
  have hsub : (⟨g2AdjProjDenom g2RatParam, hmem⟩ : ratFuncAt (g2RootOfUnity k)) =
      (-1 - ⟨(g2RatParam : RatFunc ℂ), hv⟩ ^ 2) *
      (-1 + ⟨(g2RatParam : RatFunc ℂ) ^ (-6 : ℤ), hz (-6)⟩) *
      (-1 - ⟨(g2RatParam : RatFunc ℂ) ^ (-12 : ℤ), hz (-12)⟩) := by
    apply Subtype.ext; exact g2AdjProjDenom_eq g2RatParam
  rw [hsub, map_mul, map_mul, map_sub, map_add, map_sub, map_neg, map_one, map_pow,
    evalAt_g2RatParam_eq,
    map_zpow_of_map_v (evalAt (g2RootOfUnity k)) hv hvi (evalAt_g2RatParam_eq k) (-6),
    map_zpow_of_map_v (evalAt (g2RootOfUnity k)) hv hvi (evalAt_g2RatParam_eq k) (-12),
    ← g2AdjProjDenom_eq (g2RootOfUnityUnit k)]
  exact g2AdjProjDenom_ne_zero (g2RootOfUnityUnit_valid k)
    (g2RootOfUnityUnit_sq_add_one_ne_zero k) (g2RootOfUnityUnit_pow12_add_one_ne_zero k hk)

lemma g2Char1_mem_ratFuncAt (k : ℕ) (μ : ℤ × ℤ) :
    g2Char1 (g2RatParam : RatFunc ℂ) μ ∈ ratFuncAt (g2RootOfUnity k) :=
  laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k) (g2Char1_mem_laurent μ)

lemma g2Char2_mem_ratFuncAt (k : ℕ) (μ : ℤ × ℤ) :
    g2Char2 (g2RatParam : RatFunc ℂ) μ ∈ ratFuncAt (g2RootOfUnity k) :=
  laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k) (g2Char2_mem_laurent μ)

lemma evalAt_g2Char1 (k : ℕ) (μ : ℤ × ℤ) :
    evalAt (g2RootOfUnity k)
      ⟨g2Char1 (g2RatParam : RatFunc ℂ) μ, g2Char1_mem_ratFuncAt k μ⟩ =
    g2Char1 (g2RootOfUnity k) μ := by
  have h := evalAt_eq_laurentSpec (g2RootOfUnity_ne_zero k)
    ⟨g2Char1 (g2RatParam : RatFunc ℂ) μ, g2Char1_mem_laurent μ⟩
  rw [h]
  exact laurentSpec_g2Char1 (g2RootOfUnityUnit k) μ

lemma evalAt_g2Char2 (k : ℕ) (μ : ℤ × ℤ) :
    evalAt (g2RootOfUnity k)
      ⟨g2Char2 (g2RatParam : RatFunc ℂ) μ, g2Char2_mem_ratFuncAt k μ⟩ =
    g2Char2 (g2RootOfUnity k) μ := by
  have h := evalAt_eq_laurentSpec (g2RootOfUnity_ne_zero k)
    ⟨g2Char2 (g2RatParam : RatFunc ℂ) μ, g2Char2_mem_laurent μ⟩
  rw [h]
  exact laurentSpec_g2Char2 (g2RootOfUnityUnit k) μ

/-! ### 3. Base-Change of `g2Braiding` for `V` and `V ⊗ V` against `P_n` -/

private lemma mapMat_braid_left_aux {F F' : Type*} [Field F] [Field F']
    {R : Subring F} (φ : R →+* F')
    {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    {f : (α × γ → F) →ₗ[F] (γ × α → F)} {g : (β × γ → F) →ₗ[F] (γ × β → F)}
    {f' : (α × γ → F') →ₗ[F'] (γ × α → F')} {g' : (β × γ → F') →ₗ[F'] (γ × β → F')}
    {hf : HasMatEntries R f} {hg : HasMatEntries R g}
    (hmap_f : mapMat φ f hf = f') (hmap_g : mapMat φ g hg = g')
    {B : ((α × β) × γ → F) →ₗ[F] (γ × (α × β) → F)} (hB : HasMatEntries R B)
    (heq : B = assocLin ∘ₗ kronMap f LinearMap.id ∘ₗ assocLinInv ∘ₗ
      kronMap LinearMap.id g ∘ₗ assocLin) :
    mapMat φ B hB =
      assocLin ∘ₗ kronMap f' LinearMap.id ∘ₗ assocLinInv ∘ₗ
        kronMap LinearMap.id g' ∘ₗ assocLin := by
  have h1 : HasMatEntries R (assocLin (F := F) (ι := α) (κ := β) (τ := γ)) :=
    hasMatEntries_assocLin R
  have h2 : HasMatEntries R (kronMap (LinearMap.id (R := F) (M := α → F)) g) :=
    (hasMatEntries_id R).kronMap hg
  have h3 : HasMatEntries R (assocLinInv (F := F) (ι := α) (κ := γ) (τ := β)) :=
    hasMatEntries_assocLinInv R
  have h4 : HasMatEntries R (kronMap f (LinearMap.id (R := F) (M := β → F))) :=
    hf.kronMap (hasMatEntries_id R)
  have h5 : HasMatEntries R (assocLin (F := F) (ι := γ) (κ := α) (τ := β)) :=
    hasMatEntries_assocLin R
  refine (mapMat_congr φ hB (h5.comp (h4.comp (h3.comp (h2.comp h1)))) heq).trans ?_
  rw [mapMat_comp φ h5 (h4.comp (h3.comp (h2.comp h1))),
    mapMat_comp φ h4 (h3.comp (h2.comp h1)),
    mapMat_comp φ h3 (h2.comp h1), mapMat_comp φ h2 h1,
    mapMat_kronMap φ hf (hasMatEntries_id R), mapMat_kronMap φ (hasMatEntries_id R) hg,
    mapMat_assocLin, mapMat_assocLinInv, mapMat_assocLin, mapMat_id, mapMat_id, hmap_f, hmap_g]

private lemma mapMat_braid_right_aux {F F' : Type*} [Field F] [Field F']
    {R : Subring F} (φ : R →+* F')
    {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    {f : (α × β → F) →ₗ[F] (β × α → F)} {g : (α × γ → F) →ₗ[F] (γ × α → F)}
    {f' : (α × β → F') →ₗ[F'] (β × α → F')} {g' : (α × γ → F') →ₗ[F'] (γ × α → F')}
    {hf : HasMatEntries R f} {hg : HasMatEntries R g}
    (hmap_f : mapMat φ f hf = f') (hmap_g : mapMat φ g hg = g')
    {B : (α × (β × γ) → F) →ₗ[F] ((β × γ) × α → F)} (hB : HasMatEntries R B)
    (heq : B = assocLinInv ∘ₗ kronMap LinearMap.id g ∘ₗ assocLin ∘ₗ
      kronMap f LinearMap.id ∘ₗ assocLinInv) :
    mapMat φ B hB =
      assocLinInv ∘ₗ kronMap LinearMap.id g' ∘ₗ assocLin ∘ₗ
        kronMap f' LinearMap.id ∘ₗ assocLinInv := by
  have h1 : HasMatEntries R (assocLinInv (F := F) (ι := α) (κ := β) (τ := γ)) :=
    hasMatEntries_assocLinInv R
  have h2 : HasMatEntries R (kronMap f (LinearMap.id (R := F) (M := γ → F))) :=
    hf.kronMap (hasMatEntries_id R)
  have h3 : HasMatEntries R (assocLin (F := F) (ι := β) (κ := α) (τ := γ)) :=
    hasMatEntries_assocLin R
  have h4 : HasMatEntries R (kronMap (LinearMap.id (R := F) (M := β → F)) g) :=
    (hasMatEntries_id R).kronMap hg
  have h5 : HasMatEntries R (assocLinInv (F := F) (ι := β) (κ := γ) (τ := α)) :=
    hasMatEntries_assocLinInv R
  refine (mapMat_congr φ hB (h5.comp (h4.comp (h3.comp (h2.comp h1)))) heq).trans ?_
  rw [mapMat_comp φ h5 (h4.comp (h3.comp (h2.comp h1))),
    mapMat_comp φ h4 (h3.comp (h2.comp h1)),
    mapMat_comp φ h3 (h2.comp h1), mapMat_comp φ h2 h1,
    mapMat_kronMap φ (hasMatEntries_id R) hg, mapMat_kronMap φ hf (hasMatEntries_id R),
    mapMat_assocLinInv, mapMat_assocLin, mapMat_assocLinInv, mapMat_id, mapMat_id, hmap_f, hmap_g]

private lemma g2Braiding_pow_fund_laurent {F : Type*} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    ∀ n : ℕ, IsLaurentMap v (g2Braiding (g2FundPow v hv hv2 n) (g2FundMod v hv hv2))
  | 0 => by
      change HasMatEntries (laurentSubring v) (g2Braiding (G2WeightMod.trivial F v) _)
      rw [g2Braiding_trivial_left]; exact hasMatEntries_swapLin _
  | n + 1 => by
      change HasMatEntries (laurentSubring v)
        (g2Braiding ((g2FundPow v hv hv2 n).tensor (g2FundMod v hv hv2)) (g2FundMod v hv hv2))
      rw [g2Braiding_tensor_left]
      exact (hasMatEntries_assocLin _).comp <|
        ((g2Braiding_pow_fund_laurent hv hv2 n).kronMap (hasMatEntries_id _)).comp <|
        (hasMatEntries_assocLinInv _).comp <|
        ((hasMatEntries_id _).kronMap (g2Braiding_fund_laurent hv hv2)).comp
        (hasMatEntries_assocLin _)

private lemma mapMat_g2Braiding_pow_fund {F F' : Type*} [Field F] [Field F']
    {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) :
    ∀ n : ℕ,
      mapMat φ (g2Braiding (g2FundPow v hv hv2 n) (g2FundMod v hv hv2))
          ((g2Braiding_pow_fund_laurent hv hv2 n).of_le
            (laurentSubring_le_of_mem hvR hvInvR)) =
        g2Braiding (g2FundPow v' hv' hv2' n) (g2FundMod v' hv' hv2')
  | 0 => by
      have hL : (g2Braiding (g2FundPow v hv hv2 0) (g2FundMod v hv hv2) :
          (Unit × Fin 7 → F) →ₗ[F] (Fin 7 × Unit → F)) = swapLin :=
        g2Braiding_trivial_left _
      have hR : (g2Braiding (g2FundPow v' hv' hv2' 0) (g2FundMod v' hv' hv2') :
          (Unit × Fin 7 → F') →ₗ[F'] (Fin 7 × Unit → F')) = swapLin :=
        g2Braiding_trivial_left _
      exact (mapMat_congr φ _ (hasMatEntries_swapLin R) hL).trans
        ((mapMat_swapLin φ).trans hR.symm)
  | n + 1 => by
      have ih := mapMat_g2Braiding_pow_fund φ hv hv2 hv' hv2' hvR hvInvR hφ n
      have hff := mapMat_g2Braiding_fund φ hv hv2 hv' hv2' hvR hvInvR hφ
      have heq1 := g2Braiding_tensor_left (g2FundPow v hv hv2 n) (g2FundMod v hv hv2)
        (g2FundMod v hv hv2)
      have heq2 := g2Braiding_tensor_left (g2FundPow v' hv' hv2' n) (g2FundMod v' hv' hv2')
        (g2FundMod v' hv' hv2')
      exact (mapMat_braid_left_aux φ ih hff _ heq1).trans heq2.symm

private lemma g2Braiding_fund_pow_laurent {F : Type*} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    ∀ n : ℕ, IsLaurentMap v (g2Braiding (g2FundMod v hv hv2) (g2FundPow v hv hv2 n))
  | 0 => by
      change HasMatEntries (laurentSubring v) (g2Braiding _ (G2WeightMod.trivial F v))
      rw [g2Braiding_trivial_right]; exact hasMatEntries_swapLin _
  | n + 1 => by
      change HasMatEntries (laurentSubring v)
        (g2Braiding (g2FundMod v hv hv2) ((g2FundPow v hv hv2 n).tensor (g2FundMod v hv hv2)))
      rw [g2Braiding_tensor_right]
      exact (hasMatEntries_assocLinInv _).comp <|
        ((hasMatEntries_id _).kronMap (g2Braiding_fund_laurent hv hv2)).comp <|
        (hasMatEntries_assocLin _).comp <|
        ((g2Braiding_fund_pow_laurent hv hv2 n).kronMap (hasMatEntries_id _)).comp
        (hasMatEntries_assocLinInv _)

private lemma mapMat_g2Braiding_fund_pow {F F' : Type*} [Field F] [Field F']
    {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) :
    ∀ n : ℕ,
      mapMat φ (g2Braiding (g2FundMod v hv hv2) (g2FundPow v hv hv2 n))
          ((g2Braiding_fund_pow_laurent hv hv2 n).of_le
            (laurentSubring_le_of_mem hvR hvInvR)) =
        g2Braiding (g2FundMod v' hv' hv2') (g2FundPow v' hv' hv2' n)
  | 0 => by
      have hL : (g2Braiding (g2FundMod v hv hv2) (g2FundPow v hv hv2 0) :
          (Fin 7 × Unit → F) →ₗ[F] (Unit × Fin 7 → F)) = swapLin :=
        g2Braiding_trivial_right _
      have hR : (g2Braiding (g2FundMod v' hv' hv2') (g2FundPow v' hv' hv2' 0) :
          (Fin 7 × Unit → F') →ₗ[F'] (Unit × Fin 7 → F')) = swapLin :=
        g2Braiding_trivial_right _
      exact (mapMat_congr φ _ (hasMatEntries_swapLin R) hL).trans
        ((mapMat_swapLin φ).trans hR.symm)
  | n + 1 => by
      have ih := mapMat_g2Braiding_fund_pow φ hv hv2 hv' hv2' hvR hvInvR hφ n
      have hff := mapMat_g2Braiding_fund φ hv hv2 hv' hv2' hvR hvInvR hφ
      have heq1 := g2Braiding_tensor_right (g2FundMod v hv hv2) (g2FundPow v hv hv2 n)
        (g2FundMod v hv hv2)
      have heq2 := g2Braiding_tensor_right (g2FundMod v' hv' hv2') (g2FundPow v' hv' hv2' n)
        (g2FundMod v' hv' hv2')
      exact (mapMat_braid_right_aux φ ih hff _ heq1).trans heq2.symm

private lemma g2Braiding_fund2_pow_laurent {F : Type*} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    IsLaurentMap v
      (g2Braiding ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))
        (g2FundPow v hv hv2 n)) := by
  rw [g2Braiding_tensor_left]
  exact (hasMatEntries_assocLin _).comp <|
    ((g2Braiding_fund_pow_laurent hv hv2 n).kronMap (hasMatEntries_id _)).comp <|
    (hasMatEntries_assocLinInv _).comp <|
    ((hasMatEntries_id _).kronMap (g2Braiding_fund_pow_laurent hv hv2 n)).comp
    (hasMatEntries_assocLin _)

private lemma mapMat_g2Braiding_fund2_pow {F F' : Type*} [Field F] [Field F']
    {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (n : ℕ) :
    mapMat φ
        (g2Braiding ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))
          (g2FundPow v hv hv2 n))
        ((g2Braiding_fund2_pow_laurent hv hv2 n).of_le
          (laurentSubring_le_of_mem hvR hvInvR)) =
      g2Braiding ((g2FundMod v' hv' hv2').tensor (g2FundMod v' hv' hv2'))
        (g2FundPow v' hv' hv2' n) := by
  have h1 := mapMat_g2Braiding_fund_pow φ hv hv2 hv' hv2' hvR hvInvR hφ n
  have heq1 := g2Braiding_tensor_left (g2FundMod v hv hv2) (g2FundMod v hv hv2)
    (g2FundPow v hv hv2 n)
  have heq2 := g2Braiding_tensor_left (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2')
    (g2FundPow v' hv' hv2' n)
  exact (mapMat_braid_left_aux φ h1 h1 _ heq1).trans heq2.symm

private lemma g2Braiding_pow_fund2_laurent {F : Type*} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    IsLaurentMap v
      (g2Braiding (g2FundPow v hv hv2 n)
        ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))) := by
  rw [g2Braiding_tensor_right]
  exact (hasMatEntries_assocLinInv _).comp <|
    ((hasMatEntries_id _).kronMap (g2Braiding_pow_fund_laurent hv hv2 n)).comp <|
    (hasMatEntries_assocLin _).comp <|
    ((g2Braiding_pow_fund_laurent hv hv2 n).kronMap (hasMatEntries_id _)).comp
    (hasMatEntries_assocLinInv _)

private lemma mapMat_g2Braiding_pow_fund2 {F F' : Type*} [Field F] [Field F']
    {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (n : ℕ) :
    mapMat φ
        (g2Braiding (g2FundPow v hv hv2 n)
          ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)))
        ((g2Braiding_pow_fund2_laurent hv hv2 n).of_le
          (laurentSubring_le_of_mem hvR hvInvR)) =
      g2Braiding (g2FundPow v' hv' hv2' n)
        ((g2FundMod v' hv' hv2').tensor (g2FundMod v' hv' hv2')) := by
  have h1 := mapMat_g2Braiding_pow_fund φ hv hv2 hv' hv2' hvR hvInvR hφ n
  have heq1 := g2Braiding_tensor_right (g2FundPow v hv hv2 n)
    (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  have heq2 := g2Braiding_tensor_right (g2FundPow v' hv' hv2' n)
    (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2')
  exact (mapMat_braid_right_aux φ h1 h1 _ heq1).trans heq2.symm

/-! ### 4. Entrywise Partial-Trace Base-Change Engine -/

private lemma single_prod_eq {F : Type*} [Field F] {β α : Type*}
    [DecidableEq β] [DecidableEq α] (c : β) (a : α) :
    (fun p : β × α ↦ (Pi.single c (1 : F) : β → F) p.1 * (Pi.single a (1 : F) : α → F) p.2) =
      Pi.single (c, a) (1 : F) := by
  funext ⟨x, y⟩
  by_cases hx : x = c <;> by_cases hy : y = a <;> simp [hx, hy]

private lemma leftPartialTrace_entry {F : Type*} [Field F] {v : Fˣ} (hv : ValidParam v)
    (N M : G2WeightMod F v)
    (evHom : G2ModHom (N.tensor N) (G2WeightMod.trivial F v))
    (coevHom : G2ModHom (G2WeightMod.trivial F v) (N.tensor N))
    (a a' : M.ι) :
    (leftPartialTraceDoubleBraidHom hv N M evHom coevHom).toFun (Pi.single a 1) a' =
      ∑ b : N.ι, ∑ c : N.ι, ∑ c' : N.ι,
        g2CoevVec coevHom (b, c) * g2EvFun evHom (Pi.single (b, c') 1) *
          (g2Braiding M N ∘ₗ g2Braiding N M) (Pi.single (c, a) 1) (c', a') := by
  rw [leftPartialTraceDoubleBraidHom_toFun, leftPartialTraceDoubleBraid_apply]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [single_prod_eq c a]

private lemma hasMatEntries_of_partialTrace {F : Type*} [Field F] {R : Subring F}
    {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    {L : Module.End F (α → F)} {ev : (β × β → F) →ₗ[F] F} {coev : β × β → F}
    {D : Module.End F (β × α → F)}
    (hL : ∀ a a', L (Pi.single a 1) a' =
      ∑ b : β, ∑ c : β, ∑ c' : β,
        coev (b, c) * ev (Pi.single (b, c') 1) * D (Pi.single (c, a) 1) (c', a'))
    (hco : ∀ p, coev p ∈ R) (hev : ∀ p, ev (Pi.single p 1) ∈ R) (hD : HasMatEntries R D) :
    HasMatEntries R L := by
  intro a a'
  rw [hL]
  exact R.sum_mem fun b _ ↦ R.sum_mem fun c _ ↦ R.sum_mem fun c' _ ↦
    R.mul_mem (R.mul_mem (hco (b, c)) (hev (b, c'))) (hD (c, a) (c', a'))

private lemma mapMat_of_partialTrace {F F' : Type*} [Field F] [Field F'] {R : Subring F}
    (φ : R →+* F') {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L : Module.End F (α → F)} {L' : Module.End F' (α → F')}
    {ev : (β × β → F) →ₗ[F] F} {ev' : (β × β → F') →ₗ[F'] F'}
    {coev : β × β → F} {coev' : β × β → F'}
    {D : Module.End F (β × α → F)} {D' : Module.End F' (β × α → F')}
    (hL_eq : ∀ a a', L (Pi.single a 1) a' =
      ∑ b : β, ∑ c : β, ∑ c' : β,
        coev (b, c) * ev (Pi.single (b, c') 1) * D (Pi.single (c, a) 1) (c', a'))
    (hL'_eq : ∀ a a', L' (Pi.single a 1) a' =
      ∑ b : β, ∑ c : β, ∑ c' : β,
        coev' (b, c) * ev' (Pi.single (b, c') 1) * D' (Pi.single (c, a) 1) (c', a'))
    (hco : ∀ p, coev p ∈ R) (hco_m : ∀ p, φ ⟨coev p, hco p⟩ = coev' p)
    (hev : ∀ p, ev (Pi.single p 1) ∈ R)
    (hev_m : ∀ p, φ ⟨ev (Pi.single p 1), hev p⟩ = ev' (Pi.single p 1))
    (hD : HasMatEntries R D) (hD_m : mapMat φ D hD = D')
    (hL : HasMatEntries R L) :
    mapMat φ L hL = L' := by
  refine mapMat_eq_of_entries φ L hL L' fun a a' ↦ ?_
  have hsub : (⟨L (Pi.single a 1) a', hL a a'⟩ : R) =
      ∑ b : β, ∑ c : β, ∑ c' : β,
        ⟨coev (b, c), hco (b, c)⟩ * ⟨ev (Pi.single (b, c') 1), hev (b, c')⟩ *
          ⟨D (Pi.single (c, a) 1) (c', a'), hD (c, a) (c', a')⟩ := by
    apply Subtype.ext
    change L (Pi.single a 1) a' = R.subtype _
    simp_rw [map_sum, map_mul]
    exact hL_eq a a'
  rw [hsub, hL'_eq a a']
  simp_rw [map_sum, map_mul, hco_m, hev_m]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun c' _ ↦ ?_
  congr 1
  have hm := congrFun (congrArg (fun M ↦ M (Pi.single (c, a) (1 : F'))) hD_m) (c', a')
  rw [mapMat_single] at hm
  exact hm.symm

/-! ### 5. Base-Change of `g2FundEv`, `g2FundCoev`, and `g2Char1PowHom` ($C_1$) -/

private lemma g2FundEv_mem {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) (p : Fin 7 × Fin 7) :
    g2FundEv v (Pi.single p 1) ∈ R := by
  have h := (g2FundEvLin_laurent v).of_le (laurentSubring_le_of_mem hvR hvInvR) p ()
  exact h

private lemma map_g2FundEv {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (p : Fin 7 × Fin 7) :
    φ ⟨g2FundEv v (Pi.single p 1), g2FundEv_mem hvR hvInvR p⟩ = g2FundEv v' (Pi.single p 1) := by
  have hm := congrFun (congrArg (fun L ↦ L (Pi.single p (1 : F')))
    (mapMat_g2FundEvLin φ hvR hvInvR hφ)) ()
  rw [mapMat_single] at hm
  exact hm

private lemma g2FundCoev_mem {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) (p : Fin 7 × Fin 7) :
    g2FundCoev v p ∈ R := by
  have h := g2FundCoevLin_hasMatEntries hvR hvInvR hv2InvR () p
  rwa [g2FundCoevLin_single] at h

private lemma map_g2FundCoev {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (p : Fin 7 × Fin 7) :
    φ ⟨g2FundCoev v p, g2FundCoev_mem hvR hvInvR hv2InvR p⟩ = g2FundCoev v' p := by
  have hm := congrFun (congrArg (fun L ↦ L (Pi.single () (1 : F')))
    (mapMat_g2FundCoevLin φ hv2' hvR hvInvR hv2InvR hφ)) p
  rw [mapMat_single] at hm
  have hsub : (⟨g2FundCoev v p, g2FundCoev_mem hvR hvInvR hv2InvR p⟩ : R) =
      ⟨g2FundCoevLin v (Pi.single () 1) p, g2FundCoevLin_hasMatEntries hvR hvInvR hv2InvR () p⟩ :=
    Subtype.ext (congrFun (g2FundCoevLin_single v) p).symm
  rw [hsub, hm, g2FundCoevLin_single]

private lemma g2Char1OpHom_entry {F : Type*} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) (a a' : g2FundPowIdx n) :
    (g2Char1OpHom hv hv2 (g2FundPow v hv hv2 n)).toFun (Pi.single a 1) a' =
      ∑ b : Fin 7, ∑ c : Fin 7, ∑ c' : Fin 7,
        g2FundCoev v (b, c) * g2FundEv v (Pi.single (b, c') 1) *
          (g2Braiding (g2FundPow v hv hv2 n) (g2FundMod v hv hv2) ∘ₗ
            g2Braiding (g2FundMod v hv hv2) (g2FundPow v hv hv2 n))
          (Pi.single (c, a) 1) (c', a') := by
  rw [g2Char1OpHom_eq]
  have h := leftPartialTrace_entry hv (g2FundMod v hv hv2) (g2FundPow v hv hv2 n)
    (g2FundEvHom hv hv2) (g2FundCoevHom hv hv2) a a'
  have hco : g2CoevVec (g2FundCoevHom hv hv2) = g2FundCoev v := g2FundCoevLin_single v
  have hev : g2EvFun (g2FundEvHom hv hv2) = g2FundEv v := LinearMap.ext fun _ ↦ rfl
  rw [hco, hev] at h
  exact h

/-- `g2Char1PowHom n` has all matrix entries in `ratFuncAt (g2RootOfUnity k)`. -/
theorem g2Char1PowHom_hasMatEntries (k n : ℕ) :
    HasMatEntries (ratFuncAt (g2RootOfUnity k)) (g2Char1PowHom n).toFun := by
  have hv := mem_ratFuncAt_X (g2RootOfUnity k)
  have hvi := mem_ratFuncAt_g2RatParam_inv k
  have hle := laurentSubring_le_of_mem hv hvi
  have hv2 := mem_ratFuncAt_sq_add_one_inv k
  rw [g2Char1PowHom_toFun_eq]
  exact hasMatEntries_of_partialTrace
    (g2Char1OpHom_entry g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)
    (g2FundCoev_mem hv hvi hv2)
    (g2FundEv_mem hv hvi)
    (((g2Braiding_pow_fund_laurent g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).of_le hle).comp
      ((g2Braiding_fund_pow_laurent g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).of_le hle))

/-- Base-change of `g2Char1PowHom n` at `v₀ = g2RootOfUnityUnit k` equals `g2Char1OpHom` on
`P_n(v₀)`. -/
theorem mapMat_g2Char1PowHom (k n : ℕ) :
    mapMat (evalAt (g2RootOfUnity k)) (g2Char1PowHom n).toFun
        (g2Char1PowHom_hasMatEntries k n) =
      (g2Char1OpHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
        (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
          (g2RootOfUnityUnit_sq_add_one_ne_zero k) n)).toFun := by
  have hv := mem_ratFuncAt_X (g2RootOfUnity k)
  have hvi := mem_ratFuncAt_g2RatParam_inv k
  have hle := laurentSubring_le_of_mem hv hvi
  have hv2 := mem_ratFuncAt_sq_add_one_inv k
  have hφ := evalAt_g2RatParam_eq k
  have hB1 : HasMatEntries (ratFuncAt (g2RootOfUnity k))
      (g2Braiding (g2FundMod g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero)
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)) :=
    (g2Braiding_fund_pow_laurent g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).of_le hle
  have hB2 : HasMatEntries (ratFuncAt (g2RootOfUnity k))
      (g2Braiding (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)
        (g2FundMod g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero)) :=
    (g2Braiding_pow_fund_laurent g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).of_le hle
  have hD_map : mapMat (evalAt (g2RootOfUnity k))
      (g2Braiding (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)
          (g2FundMod g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero) ∘ₗ
        g2Braiding (g2FundMod g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero)
          (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n))
      (hB2.comp hB1) =
      g2Braiding (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
          (g2RootOfUnityUnit_sq_add_one_ne_zero k) n)
        (g2FundMod (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
          (g2RootOfUnityUnit_sq_add_one_ne_zero k)) ∘ₗ
      g2Braiding (g2FundMod (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
          (g2RootOfUnityUnit_sq_add_one_ne_zero k))
        (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
          (g2RootOfUnityUnit_sq_add_one_ne_zero k) n) := by
    rw [mapMat_comp (evalAt (g2RootOfUnity k)) hB2 hB1]
    exact congrArg₂ LinearMap.comp
      (mapMat_g2Braiding_pow_fund (evalAt (g2RootOfUnity k))
        g2RatParam_valid g2RatParam_sq_add_one_ne_zero
        (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k) hv hvi hφ n)
      (mapMat_g2Braiding_fund_pow (evalAt (g2RootOfUnity k))
        g2RatParam_valid g2RatParam_sq_add_one_ne_zero
        (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k) hv hvi hφ n)
  exact mapMat_of_partialTrace (evalAt (g2RootOfUnity k))
    (fun a a' ↦ by rw [g2Char1PowHom_toFun_eq]; exact g2Char1OpHom_entry _ _ n a a')
    (g2Char1OpHom_entry (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k) n)
    (g2FundCoev_mem hv hvi hv2)
    (map_g2FundCoev (evalAt (g2RootOfUnity k)) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
      hv hvi hv2 hφ)
    (g2FundEv_mem hv hvi)
    (map_g2FundEv (evalAt (g2RootOfUnity k)) hv hvi hφ)
    (hB2.comp hB1) hD_map (g2Char1PowHom_hasMatEntries k n)

/-- Specialized central operator $C_1$ on $P_n(v_0)$ as a `G2LusModHom`. -/
noncomputable def g2Char1SpecHom (k n : ℕ) :
    G2LusModHom (g2RootOfUnityUnit k) n n :=
  (g2Char1PowHom n).mapMat (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k))
    (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k)
    (g2Char1PowHom_hasMatEntries k n)

@[simp] lemma g2Char1SpecHom_toFun (k n : ℕ) :
    (g2Char1SpecHom k n).toFun =
      (g2Char1OpHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
        (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
          (g2RootOfUnityUnit_sq_add_one_ne_zero k) n)).toFun :=
  mapMat_g2Char1PowHom k n

/-! ### 6. Base-Change of `g2Fund2Ev`, `g2AdjCoev`, and `g2Char2PowHom` ($C_2$) -/

private lemma g2AdjCoev_entry {F : Type*} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (a b c d : Fin 7) :
    g2CoevVec (g2AdjCoevHom hv hv2) ((a, b), (c, d)) =
      g2FundCoev v (a, g2FundRev a) * g2FundCoev v (b, g2FundRev b) *
        g2AdjProj hv hv2 (Pi.single (g2FundRev b, g2FundRev a) 1) (c, d) := by
  let id49 : Module.End F (Fin 7 × Fin 7 → F) := LinearMap.id
  let co2 : (Fin 7 × Fin 7) × (Fin 7 × Fin 7) → F := g2CoevVec (g2Fund2CoevHom hv hv2)
  change kronMap id49 (g2AdjProj hv hv2) co2 ((a, b), (c, d)) = _
  have hco2 (x y z w : Fin 7) : co2 ((x, y), (z, w)) =
      g2FundCoev v (x, w) * g2FundCoev v (y, z) := g2Fund2CoevHom_single hv hv2 x y z w
  have hexp : co2 =
      ∑ p : Fin 7 × Fin 7, ∑ q : Fin 7 × Fin 7, co2 (p, q) • Pi.single (p, q) 1 := by
    funext ⟨p, q⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
    · simp
    · intro q' _ hq; simp [Ne.symm hq]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro p' _ hp; refine Finset.sum_eq_zero fun q' _ ↦ by simp [Ne.symm hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hexp, map_sum, Finset.sum_apply]
  simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kronMap_single,
    id49, LinearMap.id_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (a, b)]
  · simp only [↓reduceIte, one_mul]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (g2FundRev b)]
    · rw [Finset.sum_eq_single (g2FundRev a)]
      · simp only [hco2]
      · intro y _ hya; simp [hco2, g2FundCoev_apply, hya]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hxb; refine Finset.sum_eq_zero fun y _ ↦ by simp [hco2, g2FundCoev_apply, hxb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ by simp [Ne.symm hp]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma g2Fund2Ev_mem {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (p : (Fin 7 × Fin 7) × (Fin 7 × Fin 7)) :
    g2EvFun (g2Fund2EvHom hv hv2) (Pi.single p 1) ∈ R := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have heq : g2EvFun (g2Fund2EvHom hv hv2) (Pi.single ((a, b), (c, d)) 1) =
      g2FundEv v (Pi.single (b, c) 1) * g2FundEv v (Pi.single (a, d) 1) :=
    g2Fund2EvHom_single hv hv2 a b c d
  exact heq.symm ▸ R.mul_mem (g2FundEv_mem hvR hvInvR (b, c)) (g2FundEv_mem hvR hvInvR (a, d))

private lemma map_g2Fund2Ev {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F'))
    (p : (Fin 7 × Fin 7) × (Fin 7 × Fin 7)) :
    φ ⟨g2EvFun (g2Fund2EvHom hv hv2) (Pi.single p 1),
        g2Fund2Ev_mem hv hv2 hvR hvInvR p⟩ =
      g2EvFun (g2Fund2EvHom hv' hv2') (Pi.single p 1) := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hsub : (⟨g2EvFun (g2Fund2EvHom hv hv2) (Pi.single ((a, b), (c, d)) 1),
      g2Fund2Ev_mem hv hv2 hvR hvInvR ((a, b), (c, d))⟩ : R) =
      ⟨g2FundEv v (Pi.single (b, c) 1), g2FundEv_mem hvR hvInvR (b, c)⟩ *
      ⟨g2FundEv v (Pi.single (a, d) 1), g2FundEv_mem hvR hvInvR (a, d)⟩ :=
    Subtype.ext (g2Fund2EvHom_single hv hv2 a b c d)
  refine (congrArg φ hsub).trans ?_
  rw [map_mul, map_g2FundEv φ hvR hvInvR hφ (b, c), map_g2FundEv φ hvR hvInvR hφ (a, d)]
  exact (g2Fund2EvHom_single hv' hv2' a b c d).symm

private lemma g2AdjCoev_mem {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) (hdInvR : (g2AdjProjDenom v)⁻¹ ∈ R)
    (p : (Fin 7 × Fin 7) × (Fin 7 × Fin 7)) :
    g2CoevVec (g2AdjCoevHom hv hv2) p ∈ R := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have heq := g2AdjCoev_entry hv hv2 a b c d
  exact heq.symm ▸ R.mul_mem
    (R.mul_mem (g2FundCoev_mem hvR hvInvR hv2InvR (a, g2FundRev a))
      (g2FundCoev_mem hvR hvInvR hv2InvR (b, g2FundRev b)))
    (g2AdjProj_hasMatEntries hv hv2 hvR hvInvR hdInvR (g2FundRev b, g2FundRev a) (c, d))

private lemma map_g2AdjCoev {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hv12' : (v' : F') ^ 12 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) (hdInvR : (g2AdjProjDenom v)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F'))
    (p : (Fin 7 × Fin 7) × (Fin 7 × Fin 7)) :
    φ ⟨g2CoevVec (g2AdjCoevHom hv hv2) p,
        g2AdjCoev_mem hv hv2 hvR hvInvR hv2InvR hdInvR p⟩ =
      g2CoevVec (g2AdjCoevHom hv' hv2') p := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hAdj := g2AdjProj_hasMatEntries hv hv2 hvR hvInvR hdInvR
  have hsub : (⟨g2CoevVec (g2AdjCoevHom hv hv2) ((a, b), (c, d)),
      g2AdjCoev_mem hv hv2 hvR hvInvR hv2InvR hdInvR ((a, b), (c, d))⟩ : R) =
      ⟨g2FundCoev v (a, g2FundRev a), g2FundCoev_mem hvR hvInvR hv2InvR (a, g2FundRev a)⟩ *
      ⟨g2FundCoev v (b, g2FundRev b), g2FundCoev_mem hvR hvInvR hv2InvR (b, g2FundRev b)⟩ *
      ⟨g2AdjProj hv hv2 (Pi.single (g2FundRev b, g2FundRev a) 1) (c, d),
        hAdj (g2FundRev b, g2FundRev a) (c, d)⟩ :=
    Subtype.ext (g2AdjCoev_entry hv hv2 a b c d)
  refine (congrArg φ hsub).trans ?_
  rw [map_mul, map_mul,
    map_g2FundCoev φ hv2' hvR hvInvR hv2InvR hφ (a, g2FundRev a),
    map_g2FundCoev φ hv2' hvR hvInvR hv2InvR hφ (b, g2FundRev b)]
  refine (Eq.trans ?_ (g2AdjCoev_entry hv' hv2' a b c d).symm)
  congr 1
  have hm := congrFun (congrArg (fun M ↦ M (Pi.single (g2FundRev b, g2FundRev a) (1 : F')))
    (mapMat_g2AdjProj φ hv hv2 hv' hv2' hv12' hvR hvInvR hdInvR hφ)) (c, d)
  rw [mapMat_single] at hm
  exact hm

private noncomputable def doubleBraidAdjPow {F : Type*} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    Module.End F ((Fin 7 × Fin 7) × g2FundPowIdx n → F) :=
  LinearMap.comp
    (g2Braiding (g2FundPow v hv hv2 n)
      ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) :
      (g2FundPowIdx n × (Fin 7 × Fin 7) → F) →ₗ[F] ((Fin 7 × Fin 7) × g2FundPowIdx n → F))
    (g2Braiding ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))
      (g2FundPow v hv hv2 n) :
      ((Fin 7 × Fin 7) × g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx n × (Fin 7 × Fin 7) → F))

private lemma doubleBraidAdjPow_hasMatEntries {F : Type*} [Field F] {R : Subring F}
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) (n : ℕ) :
    HasMatEntries R (doubleBraidAdjPow hv hv2 n) := by
  have hle := laurentSubring_le_of_mem hvR hvInvR
  have hB1 : HasMatEntries R
      (g2Braiding ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))
        (g2FundPow v hv hv2 n) :
        ((Fin 7 × Fin 7) × g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx n × (Fin 7 × Fin 7) → F)) :=
    (g2Braiding_fund2_pow_laurent hv hv2 n).of_le hle
  have hB2 : HasMatEntries R
      (g2Braiding (g2FundPow v hv hv2 n)
        ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) :
        (g2FundPowIdx n × (Fin 7 × Fin 7) → F) →ₗ[F] ((Fin 7 × Fin 7) × g2FundPowIdx n → F)) :=
    (g2Braiding_pow_fund2_laurent hv hv2 n).of_le hle
  exact hB2.comp hB1

private lemma mapMat_doubleBraidAdjPow {F F' : Type*} [Field F] [Field F'] {R : Subring F}
    (φ : R →+* F') {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (n : ℕ) :
    mapMat φ (doubleBraidAdjPow hv hv2 n)
        (doubleBraidAdjPow_hasMatEntries hv hv2 hvR hvInvR n) =
      doubleBraidAdjPow hv' hv2' n := by
  have hle := laurentSubring_le_of_mem hvR hvInvR
  have hB1 : HasMatEntries R
      (g2Braiding ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))
        (g2FundPow v hv hv2 n) :
        ((Fin 7 × Fin 7) × g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx n × (Fin 7 × Fin 7) → F)) :=
    (g2Braiding_fund2_pow_laurent hv hv2 n).of_le hle
  have hB2 : HasMatEntries R
      (g2Braiding (g2FundPow v hv hv2 n)
        ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) :
        (g2FundPowIdx n × (Fin 7 × Fin 7) → F) →ₗ[F] ((Fin 7 × Fin 7) × g2FundPowIdx n → F)) :=
    (g2Braiding_pow_fund2_laurent hv hv2 n).of_le hle
  have hm1 : mapMat φ _ hB1 =
      (g2Braiding ((g2FundMod v' hv' hv2').tensor (g2FundMod v' hv' hv2'))
        (g2FundPow v' hv' hv2' n) :
        ((Fin 7 × Fin 7) × g2FundPowIdx n → F') →ₗ[F'] (g2FundPowIdx n × (Fin 7 × Fin 7) → F')) :=
    mapMat_g2Braiding_fund2_pow φ hv hv2 hv' hv2' hvR hvInvR hφ n
  have hm2 : mapMat φ _ hB2 =
      (g2Braiding (g2FundPow v' hv' hv2' n)
        ((g2FundMod v' hv' hv2').tensor (g2FundMod v' hv' hv2')) :
        (g2FundPowIdx n × (Fin 7 × Fin 7) → F') →ₗ[F'] ((Fin 7 × Fin 7) × g2FundPowIdx n → F')) :=
    mapMat_g2Braiding_pow_fund2 φ hv hv2 hv' hv2' hvR hvInvR hφ n
  exact (mapMat_comp φ hB2 hB1).trans (congrArg₂ LinearMap.comp hm2 hm1)

private lemma single_eq_of_decEq {α F : Type*} [Zero F] {d₁ d₂ : DecidableEq α}
    (a : α) (x : F) :
    @Pi.single α (fun _ ↦ F) (fun _ ↦ inferInstance) d₁ a x =
      @Pi.single α (fun _ ↦ F) (fun _ ↦ inferInstance) d₂ a x := by
  funext b
  by_cases h : b = a
  · subst h
    rw [@Pi.single_eq_same α (fun _ ↦ F) (fun _ ↦ inferInstance) d₁,
      @Pi.single_eq_same α (fun _ ↦ F) (fun _ ↦ inferInstance) d₂]
  · rw [@Pi.single_eq_of_ne α (fun _ ↦ F) (fun _ ↦ inferInstance) d₁ _ _ h,
      @Pi.single_eq_of_ne α (fun _ ↦ F) (fun _ ↦ inferInstance) d₂ _ _ h]

private lemma leftPartialTrace_entry_any {F : Type*} [Field F] {v : Fˣ} (hv : ValidParam v)
    (N M : G2WeightMod F v)
    (evHom : G2ModHom (N.tensor N) (G2WeightMod.trivial F v))
    (coevHom : G2ModHom (G2WeightMod.trivial F v) (N.tensor N))
    (a a' : M.ι)
    (xM : M.ι → F) (hxM : xM = Pi.single a 1)
    (sN : Finset N.ι) (hsN : @Finset.univ N.ι N.fintype = sN)
    (eNN : N.ι → N.ι → (N.ι × N.ι → F)) (heNN : ∀ b c', Pi.single (b, c') (1 : F) = eNN b c')
    (eNM : N.ι → (N.ι × M.ι → F)) (heNM : ∀ c, Pi.single (c, a) (1 : F) = eNM c)
    (D : Module.End F (N.ι × M.ι → F)) (hD : g2Braiding M N ∘ₗ g2Braiding N M = D) :
    (leftPartialTraceDoubleBraidHom hv N M evHom coevHom).toFun xM a' =
      ∑ b ∈ sN, ∑ c ∈ sN, ∑ c' ∈ sN,
        g2CoevVec coevHom (b, c) * g2EvFun evHom (eNN b c') * D (eNM c) (c', a') := by
  subst hxM; subst hsN; subst hD
  have h1 := leftPartialTrace_entry hv N M evHom coevHom a a'
  refine h1.trans ?_
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [heNN b c', heNM c]

private lemma g2Char2OpHom_entry {F : Type*} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) (a a' : g2FundPowIdx n) :
    (g2Char2OpHom hv hv2 (g2FundPow v hv hv2 n)).toFun (Pi.single a 1) a' =
      ∑ b : Fin 7 × Fin 7, ∑ c : Fin 7 × Fin 7, ∑ c' : Fin 7 × Fin 7,
        g2CoevVec (g2AdjCoevHom hv hv2) (b, c) *
          g2EvFun (g2Fund2EvHom hv hv2) (Pi.single (b, c') 1) *
          doubleBraidAdjPow hv hv2 n (Pi.single (c, a) 1) (c', a') :=
  (congrFun (congrArg (fun f ↦ f.toFun (Pi.single a 1 : g2FundPowIdx n → F))
    (g2Char2OpHom_eq hv hv2 (g2FundPow v hv hv2 n))) a').trans
    (leftPartialTrace_entry_any hv
      ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) (g2FundPow v hv hv2 n)
      (g2Fund2EvHom hv hv2) (g2AdjCoevHom hv hv2) a a'
      (Pi.single a 1 : g2FundPowIdx n → F)
      (@single_eq_of_decEq (g2FundPowIdx n) F _ _ (g2FundPow v hv hv2 n).decEq a 1)
      (Finset.univ : Finset (Fin 7 × Fin 7))
      (by ext x; exact iff_of_true (@Finset.mem_univ _
        ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).fintype x) (Finset.mem_univ x))
      (fun b c' ↦ (Pi.single (b, c') 1 : (Fin 7 × Fin 7) × (Fin 7 × Fin 7) → F))
      (fun b c' ↦ @single_eq_of_decEq ((Fin 7 × Fin 7) × (Fin 7 × Fin 7)) F _
        (@instDecidableEqProd _ _
          ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).decEq
          ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).decEq) _ (b, c') 1)
      (fun c ↦ (Pi.single (c, a) 1 : (Fin 7 × Fin 7) × g2FundPowIdx n → F))
      (fun c ↦ @single_eq_of_decEq ((Fin 7 × Fin 7) × g2FundPowIdx n) F _
        (@instDecidableEqProd _ _
          ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).decEq
          (g2FundPow v hv hv2 n).decEq) _ (c, a) 1)
      (doubleBraidAdjPow hv hv2 n) rfl)

private lemma mapMat_g2Char2_aux {F F' : Type*} [Field F] [Field F'] {R : Subring F}
    (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hv12' : (v' : F') ^ 12 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) (hdInvR : (g2AdjProjDenom v)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (n : ℕ)
    (D : Module.End F ((Fin 7 × Fin 7) × g2FundPowIdx n → F))
    (D' : Module.End F' ((Fin 7 × Fin 7) × g2FundPowIdx n → F'))
    (hD : HasMatEntries R D) (hD_map : mapMat φ D hD = D')
    (L : Module.End F (g2FundPowIdx n → F))
    (L' : Module.End F' (g2FundPowIdx n → F'))
    (hL : HasMatEntries R L)
    (hL_eq : ∀ a a', L (Pi.single a 1) a' =
      ∑ b : Fin 7 × Fin 7, ∑ c : Fin 7 × Fin 7, ∑ c' : Fin 7 × Fin 7,
        g2CoevVec (g2AdjCoevHom hv hv2) (b, c) *
          g2EvFun (g2Fund2EvHom hv hv2) (Pi.single (b, c') 1) *
          D (Pi.single (c, a) 1) (c', a'))
    (hL'_eq : ∀ a a', L' (Pi.single a 1) a' =
      ∑ b : Fin 7 × Fin 7, ∑ c : Fin 7 × Fin 7, ∑ c' : Fin 7 × Fin 7,
        g2CoevVec (g2AdjCoevHom hv' hv2') (b, c) *
          g2EvFun (g2Fund2EvHom hv' hv2') (Pi.single (b, c') 1) *
          D' (Pi.single (c, a) 1) (c', a')) :
    mapMat φ L hL = L' := by
  refine mapMat_eq_of_entries φ L hL L' fun a a' ↦ ?_
  let s : R :=
    ∑ b : Fin 7 × Fin 7, ∑ c : Fin 7 × Fin 7, ∑ c' : Fin 7 × Fin 7,
      ⟨g2CoevVec (g2AdjCoevHom hv hv2) (b, c),
        g2AdjCoev_mem hv hv2 hvR hvInvR hv2InvR hdInvR (b, c)⟩ *
      ⟨g2EvFun (g2Fund2EvHom hv hv2) (Pi.single (b, c') 1),
        g2Fund2Ev_mem hv hv2 hvR hvInvR (b, c')⟩ *
      ⟨D (Pi.single (c, a) 1) (c', a'), hD (c, a) (c', a')⟩
  have hsub : (⟨L (Pi.single a 1) a', hL a a'⟩ : R) = s := by
    apply Subtype.ext
    refine (hL_eq a a').trans ?_
    symm
    change R.subtype s = _
    refine (map_sum R.subtype _ _).trans (Finset.sum_congr rfl fun b _ ↦ ?_)
    refine (map_sum R.subtype _ _).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
    refine (map_sum R.subtype _ _).trans (Finset.sum_congr rfl fun c' _ ↦ ?_)
    exact (map_mul R.subtype _ _).trans (congrArg (· * _) (map_mul R.subtype _ _))
  have hs_map : φ s = L' (Pi.single a 1) a' := by
    refine Eq.trans ?_ (hL'_eq a a').symm
    refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun b _ ↦ ?_)
    refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
    refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun c' _ ↦ ?_)
    refine (map_mul φ _ _).trans (congrArg₂ (· * ·)
      ((map_mul φ _ _).trans (congrArg₂ (· * ·)
        (map_g2AdjCoev φ hv hv2 hv' hv2' hv12' hvR hvInvR hv2InvR hdInvR hφ (b, c))
        (map_g2Fund2Ev φ hv hv2 hv' hv2' hvR hvInvR hφ (b, c')))) ?_)
    have hm : mapMat φ D hD (Pi.single (c, a) 1) (c', a') =
        D' (Pi.single (c, a) 1) (c', a') :=
      congrFun (congrArg (fun M ↦ M (Pi.single (c, a) 1)) hD_map) (c', a')
    rw [mapMat_single] at hm
    exact hm
  exact ((congrArg φ hsub).trans hs_map).symm

private lemma g2Char2OpHom_hasMatEntries {F : Type*} [Field F] {R : Subring F}
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) (hdInvR : (g2AdjProjDenom v)⁻¹ ∈ R) (n : ℕ) :
    HasMatEntries R (g2Char2OpHom hv hv2 (g2FundPow v hv hv2 n)).toFun := by
  have hD := doubleBraidAdjPow_hasMatEntries hv hv2 hvR hvInvR n
  intro a a'
  rw [g2Char2OpHom_entry hv hv2 n a a']
  refine R.sum_mem fun b _ ↦ R.sum_mem fun c _ ↦ R.sum_mem fun c' _ ↦ ?_
  exact R.mul_mem
    (R.mul_mem
      (g2AdjCoev_mem hv hv2 hvR hvInvR hv2InvR hdInvR (b, c))
      (g2Fund2Ev_mem hv hv2 hvR hvInvR (b, c')))
    (hD (c, a) (c', a'))

private lemma mapMat_g2Char2OpHom {F F' : Type*} [Field F] [Field F']
    {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hv12' : (v' : F') ^ 12 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) (hdInvR : (g2AdjProjDenom v)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (n : ℕ) :
    mapMat φ (g2Char2OpHom hv hv2 (g2FundPow v hv hv2 n)).toFun
        (g2Char2OpHom_hasMatEntries hv hv2 hvR hvInvR hv2InvR hdInvR n) =
      (g2Char2OpHom hv' hv2' (g2FundPow v' hv' hv2' n)).toFun :=
  mapMat_g2Char2_aux φ hv hv2 hv' hv2' hv12' hvR hvInvR hv2InvR hdInvR hφ n
    (doubleBraidAdjPow hv hv2 n) (doubleBraidAdjPow hv' hv2' n)
    (doubleBraidAdjPow_hasMatEntries hv hv2 hvR hvInvR n)
    (mapMat_doubleBraidAdjPow φ hv hv2 hv' hv2' hvR hvInvR hφ n)
    (g2Char2OpHom hv hv2 (g2FundPow v hv hv2 n)).toFun
    (g2Char2OpHom hv' hv2' (g2FundPow v' hv' hv2' n)).toFun
    (g2Char2OpHom_hasMatEntries hv hv2 hvR hvInvR hv2InvR hdInvR n)
    (g2Char2OpHom_entry hv hv2 n)
    (g2Char2OpHom_entry hv' hv2' n)

/-- `g2Char2PowHom n` has all matrix entries in `ratFuncAt (g2RootOfUnity k)` for `1 ≤ k`. -/
theorem g2Char2PowHom_hasMatEntries (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    HasMatEntries (ratFuncAt (g2RootOfUnity k)) (g2Char2PowHom n).toFun :=
  (g2Char2PowHom_toFun_eq n).symm ▸
    g2Char2OpHom_hasMatEntries g2RatParam_valid g2RatParam_sq_add_one_ne_zero
      (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
      (mem_ratFuncAt_sq_add_one_inv k) (mem_ratFuncAt_adjProjDenom_inv k hk) n

/-- Base-change of `g2Char2PowHom n` at `v₀ = g2RootOfUnityUnit k` equals `g2Char2OpHom` on
`P_n(v₀)`. -/
theorem mapMat_g2Char2PowHom (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    mapMat (evalAt (g2RootOfUnity k)) (g2Char2PowHom n).toFun
        (g2Char2PowHom_hasMatEntries k hk n) =
      (g2Char2OpHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
        (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
          (g2RootOfUnityUnit_sq_add_one_ne_zero k) n)).toFun :=
  (mapMat_congr (evalAt (g2RootOfUnity k)) (g2Char2PowHom_hasMatEntries k hk n)
    (g2Char2OpHom_hasMatEntries g2RatParam_valid g2RatParam_sq_add_one_ne_zero
      (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
      (mem_ratFuncAt_sq_add_one_inv k) (mem_ratFuncAt_adjProjDenom_inv k hk) n)
    (g2Char2PowHom_toFun_eq n)).trans
    (mapMat_g2Char2OpHom (evalAt (g2RootOfUnity k))
      g2RatParam_valid g2RatParam_sq_add_one_ne_zero
      (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
      (g2RootOfUnityUnit_pow12_add_one_ne_zero k hk)
      (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
      (mem_ratFuncAt_sq_add_one_inv k) (mem_ratFuncAt_adjProjDenom_inv k hk)
      (evalAt_g2RatParam_eq k) n)

/-- Specialized central operator $C_2$ on $P_n(v_0)$ as a `G2LusModHom`. -/
noncomputable def g2Char2SpecHom (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    G2LusModHom (g2RootOfUnityUnit k) n n :=
  (g2Char2PowHom n).mapMat (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k))
    (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k)
    (g2Char2PowHom_hasMatEntries k hk n)

@[simp] lemma g2Char2SpecHom_toFun (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (g2Char2SpecHom k hk n).toFun =
      (g2Char2OpHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
        (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
          (g2RootOfUnityUnit_sq_add_one_ne_zero k) n)).toFun :=
  mapMat_g2Char2PowHom k hk n

end CentralSpec

end G2Quantum

end CategoryTheory
