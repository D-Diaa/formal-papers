module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2GenericField
public import PaperLib.CategoryTheory.ModularTensorExtension.G2LusztigWeyl
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.RibbonEnvelopes

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Braided Monoidal Category of Tensor Powers $P_n = V(\omega_1)^{\otimes n}$

Constructs the universal monoidal `F`-linear category `G2PowCat v hv hv2` whose objects are tensor
powers $P_n = V(\omega_1)^{\otimes n}$ (`len : ℕ`) and whose morphisms are Lusztig-form
homomorphisms `G2LusModHom v m n`, for **any** field `F : Type` and unit `v : Fˣ` satisfying
`hv : ValidParam v` and `hv2 : (v : F) ^ 2 + 1 ≠ 0` (covering both the generic function field
`RatFunc ℂ` and every root-of-unity specialization `g2RootOfUnityUnit k` over `ℂ`).

## Main declarations

- `G2PowCat`: the universal category of tensor powers $P_n$, equipped with `Category.{0}`,
  `Preadditive`, `Linear F`, `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear F`,
  `BraidedCategory`, self-dual `RigidCategory`, strict `PivotalCategory`, and `SphericalCategory`.
- `braidLusHom`, `braidInvLusHom`, `evLusHom`, `coevLusHom`: Lusztig-form braiding, inverse
  braiding, evaluation, and coevaluation morphisms specialized via `laurentSpec`.
- `ribbonCategory_g2PowCat`: the balanced structure `balancedOfBraidedPivotal (G2PowCat v hv hv2)`
  is a ribbon category, proved by induction on `len` via `g2FundEv_comp_braiding` and
  `TauCeti.whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation`.
- `twist_singular`: the ribbon twist acts on any singular vector of weight `μ` by
  `v ^ g2WeightForm3 μ (μ + (2, 2))`.
- `hopfLinkPow`: closed-form Hopf link scalar for endomorphisms `p, q`, proved symmetric
  (`hopfLinkPow_symm`) and expressed via `leftPartialTraceDoubleBraid`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

namespace CategoryTheory

namespace G2Quantum

/-! ### 1. Universal Lusztig Morphisms: Inverses, Braiding, Evaluation, and Coevaluation -/

section LusztigStructural

variable {F : Type*} [Field F]

/-- Any two-sided linear inverse of a `G2LusModHom` is automatically a `G2LusModHom`. -/
def G2LusModHom.ofLinearInv {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n)
    (g : (g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx m → F))
    (hgf : g ∘ₗ f.toFun = LinearMap.id) (hfg : f.toFun ∘ₗ g = LinearMap.id) :
    G2LusModHom v n m where
  toFun := g
  map_wt a b h := by
    have hP : g ∘ₗ g2WtProj n (g2PowWt a) = g2WtProj m (g2PowWt a) ∘ₗ g := by
      calc g ∘ₗ g2WtProj n (g2PowWt a)
          = g ∘ₗ (g2WtProj n (g2PowWt a) ∘ₗ (f.toFun ∘ₗ g)) := by rw [hfg, LinearMap.comp_id]
        _ = g ∘ₗ ((g2WtProj n (g2PowWt a) ∘ₗ f.toFun) ∘ₗ g) := by simp only [LinearMap.comp_assoc]
        _ = (g ∘ₗ f.toFun) ∘ₗ g2WtProj m (g2PowWt a) ∘ₗ g := by
            rw [← f.map_wtProj (g2PowWt a)]; simp only [LinearMap.comp_assoc]
        _ = g2WtProj m (g2PowWt a) ∘ₗ g := by rw [hgf, LinearMap.id_comp]
    have hx := congrFun (congrArg (fun L ↦ L (Pi.single a (1 : F))) hP) b
    simp only [LinearMap.comp_apply] at hx
    have h1 : g2WtProj n (g2PowWt a) (Pi.single a (1 : F)) = Pi.single a 1 := by
      funext c
      rw [g2WtProj_apply]
      by_cases hca : c = a
      · subst hca; simp
      · simp [Pi.single_eq_of_ne hca]
    rw [h1, g2WtProj_apply] at hx
    by_contra hne
    simp only [hne, ↓reduceIte] at hx
    exact h hx
  map_divPowE i r := by
    calc g ∘ₗ divPowE v n i r
        = (g ∘ₗ (divPowE v n i r ∘ₗ f.toFun)) ∘ₗ g := by
          simp only [LinearMap.comp_assoc, hfg, LinearMap.comp_id]
      _ = (g ∘ₗ (f.toFun ∘ₗ divPowE v m i r)) ∘ₗ g := by rw [f.map_divPowE i r]
      _ = divPowE v m i r ∘ₗ g := by
          simp only [← LinearMap.comp_assoc, hgf, LinearMap.id_comp]
  map_divPowF i r := by
    calc g ∘ₗ divPowF v n i r
        = (g ∘ₗ (divPowF v n i r ∘ₗ f.toFun)) ∘ₗ g := by
          simp only [LinearMap.comp_assoc, hfg, LinearMap.comp_id]
      _ = (g ∘ₗ (f.toFun ∘ₗ divPowF v m i r)) ∘ₗ g := by rw [f.map_divPowF i r]
      _ = divPowF v m i r ∘ₗ g := by
          simp only [← LinearMap.comp_assoc, hgf, LinearMap.id_comp]

@[simp] lemma G2LusModHom.ofLinearInv_toFun {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n)
    (g : (g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx m → F))
    (hgf : g ∘ₗ f.toFun = LinearMap.id) (hfg : f.toFun ∘ₗ g = LinearMap.id) :
    (f.ofLinearInv g hgf hfg).toFun = g := rfl

/-- Replace the underlying linear map of a `G2LusModHom` with an equal linear map. -/
def G2LusModHom.copy {v : Fˣ} {m n : ℕ} (f : G2LusModHom v m n)
    (g : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F)) (h : f.toFun = g) :
    G2LusModHom v m n where
  toFun := g
  map_wt := h ▸ f.map_wt
  map_divPowE := h ▸ f.map_divPowE
  map_divPowF := h ▸ f.map_divPowF

lemma G2LusModHom.tensor_id_id (v : Fˣ) (m n : ℕ) :
    (G2LusModHom.id v m).tensor (G2LusModHom.id v n) = G2LusModHom.id v (m + n) := by
  apply G2LusModHom.ext
  refine LinearMap.ext fun x ↦ funext fun p ↦ ?_
  simp only [tensor_toFun, id_toFun, kronMap_id, LinearMap.id_comp, LinearMap.comp_apply]
  have h := congrArg (fun L ↦ L x) (permLin_symm_comp (F := F) (g2SplitEquiv m n))
  exact congrFun h p

lemma G2LusModHom.tensor_comp_tensor {v : Fˣ} {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (f₁ : G2LusModHom v m₁ n₁) (f₂ : G2LusModHom v m₂ n₂)
    (g₁ : G2LusModHom v n₁ k₁) (g₂ : G2LusModHom v n₂ k₂) :
    (g₁.tensor g₂).comp (f₁.tensor f₂) = (g₁.comp f₁).tensor (g₂.comp f₂) := by
  apply G2LusModHom.ext
  simp only [comp_toFun, tensor_toFun]
  calc (permLin (g2SplitEquiv k₁ k₂).symm ∘ₗ kronMap g₁.toFun g₂.toFun ∘ₗ
          permLin (g2SplitEquiv n₁ n₂)) ∘ₗ
        (permLin (g2SplitEquiv n₁ n₂).symm ∘ₗ kronMap f₁.toFun f₂.toFun ∘ₗ
          permLin (g2SplitEquiv m₁ m₂))
      = permLin (g2SplitEquiv k₁ k₂).symm ∘ₗ kronMap g₁.toFun g₂.toFun ∘ₗ
        (permLin (g2SplitEquiv n₁ n₂) ∘ₗ permLin (g2SplitEquiv n₁ n₂).symm) ∘ₗ
        kronMap f₁.toFun f₂.toFun ∘ₗ permLin (g2SplitEquiv m₁ m₂) := by
        simp only [LinearMap.comp_assoc]
    _ = permLin (g2SplitEquiv k₁ k₂).symm ∘ₗ (kronMap g₁.toFun g₂.toFun ∘ₗ
          kronMap f₁.toFun f₂.toFun) ∘ₗ permLin (g2SplitEquiv m₁ m₂) := by
        rw [permLin_comp_symm, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
    _ = permLin (g2SplitEquiv k₁ k₂).symm ∘ₗ
          kronMap (g₁.toFun ∘ₗ f₁.toFun) (g₂.toFun ∘ₗ f₂.toFun) ∘ₗ
          permLin (g2SplitEquiv m₁ m₂) := by
        rw [kronMap_comp]

lemma G2LusModHom.castHom_refl (v : Fˣ) (n : ℕ) :
    G2LusModHom.castHom v (rfl : n = n) = G2LusModHom.id v n := by
  apply G2LusModHom.ext
  refine linMap_ext_single fun a b ↦ ?_
  rw [castHom_toFun, id_toFun, permLin_single]
  rfl

lemma G2LusModHom.castHom_comp_castHom (v : Fˣ) {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) :
    (G2LusModHom.castHom v h₂).comp (G2LusModHom.castHom v h₁) =
      G2LusModHom.castHom v (h₁.trans h₂) := by
  subst h₁; subst h₂
  rw [castHom_refl, id_comp]

lemma G2LusModHom.castHom_tensor_id (v : Fˣ) {a b : ℕ} (h : a = b) (c : ℕ) :
    (G2LusModHom.castHom v h).tensor (G2LusModHom.id v c) =
      G2LusModHom.castHom v (congrArg (· + c) h) := by
  subst h
  rw [castHom_refl, castHom_refl, tensor_id_id]

lemma G2LusModHom.id_tensor_castHom (v : Fˣ) (c : ℕ) {a b : ℕ} (h : a = b) :
    (G2LusModHom.id v c).tensor (G2LusModHom.castHom v h) =
      G2LusModHom.castHom v (congrArg (c + ·) h) := by
  subst h
  rw [castHom_refl, castHom_refl, tensor_id_id]

private lemma g2FundCoevCoeff_scaled_mem (v : Fˣ) (a : Fin 7) :
    ((v : F) ^ 2 + 1) * g2FundCoevCoeff v a ∈ laurentSubring v := by
  have hz (k : ℤ) : (v : F) ^ k ∈ laurentSubring v := mem_laurentSubring_zpow v k
  have hp (k : ℕ) : (v : F) ^ k ∈ laurentSubring v := by simpa [zpow_natCast] using hz k
  have hfac : (v : F) ^ 2 + 1 ∈ laurentSubring v :=
    (laurentSubring v).add_mem (hp 2) (laurentSubring v).one_mem
  rw [g2FundCoevCoeff_def]
  fin_cases a
  · exact (laurentSubring v).mul_mem hfac (hz (-5))
  · exact (laurentSubring v).mul_mem hfac ((laurentSubring v).neg_mem (hz (-4)))
  · exact (laurentSubring v).mul_mem hfac (hz (-1))
  · have hv0 : (v : F) ≠ 0 := v.ne_zero
    change ((v : F) ^ 2 + 1) * -((1 + (v : F) ^ (-2 : ℤ))⁻¹) ∈ laurentSubring v
    by_cases h2 : (v : F) ^ 2 + 1 = 0
    · rw [h2, zero_mul]; exact (laurentSubring v).zero_mem
    · have heq : ((v : F) ^ 2 + 1) * -((1 + (v : F) ^ (-2 : ℤ))⁻¹) = -((v : F) ^ 2) := by
        rw [zpow_neg, zpow_ofNat]
        have hsum : 1 + ((v : F) ^ 2)⁻¹ = ((v : F) ^ 2 + 1) * ((v : F) ^ 2)⁻¹ := by field_simp
        rw [hsum, mul_inv, inv_inv]
        field_simp [h2]
      rw [heq]
      exact (laurentSubring v).neg_mem (hp 2)
  · exact (laurentSubring v).mul_mem hfac (mem_laurentSubring_v v)
  · exact (laurentSubring v).mul_mem hfac ((laurentSubring v).neg_mem (hp 4))
  · exact (laurentSubring v).mul_mem hfac (hp 5)

private lemma g2FundCoevCoeff_scaled_val {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (a : Fin 7) :
    ((v : F) ^ 2 + 1) * g2FundCoevCoeff v a =
      match a.1 with
      | 0 => ((v : F) ^ 2 + 1) * (v : F) ^ (-5 : ℤ)
      | 1 => ((v : F) ^ 2 + 1) * -((v : F) ^ (-4 : ℤ))
      | 2 => ((v : F) ^ 2 + 1) * (v : F) ^ (-1 : ℤ)
      | 3 => -((v : F) ^ 2)
      | 4 => ((v : F) ^ 2 + 1) * (v : F)
      | 5 => ((v : F) ^ 2 + 1) * -((v : F) ^ 4)
      | _ => ((v : F) ^ 2 + 1) * (v : F) ^ 5 := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  rw [g2FundCoevCoeff_def]
  fin_cases a
  · rfl
  · rfl
  · rfl
  · change ((v : F) ^ 2 + 1) * -((1 + (v : F) ^ (-2 : ℤ))⁻¹) = -((v : F) ^ 2)
    rw [zpow_neg, zpow_ofNat]
    have hsum : 1 + ((v : F) ^ 2)⁻¹ = ((v : F) ^ 2 + 1) * ((v : F) ^ 2)⁻¹ := by field_simp
    rw [hsum, mul_inv, inv_inv]
    field_simp [hv2]
  · rfl
  · rfl
  · rfl

private lemma coevPowCoeff_scaled_mem (v : Fˣ) :
    ∀ {n : ℕ} (p : g2FundPowIdx n),
      ((v : F) ^ 2 + 1) ^ n * coevPowCoeff v p ∈ laurentSubring v
  | 0, () => by
    rw [pow_zero, one_mul]
    exact (laurentSubring v).one_mem
  | n + 1, (p, a) => by
    change ((v : F) ^ 2 + 1) ^ (n + 1) * (coevPowCoeff v p * g2FundCoevCoeff v a) ∈
      laurentSubring v
    have heq : ((v : F) ^ 2 + 1) ^ (n + 1) * (coevPowCoeff v p * g2FundCoevCoeff v a) =
        (((v : F) ^ 2 + 1) ^ n * coevPowCoeff v p) * (((v : F) ^ 2 + 1) * g2FundCoevCoeff v a) := by
      ring
    rw [heq]
    exact (laurentSubring v).mul_mem (coevPowCoeff_scaled_mem v p) (g2FundCoevCoeff_scaled_mem v a)

private lemma laurentSpec_g2FundCoevCoeff_scaled (v : Fˣ) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (a : Fin 7) :
    laurentSpec v ⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam a,
      g2FundCoevCoeff_scaled_mem g2RatParam a⟩ = ((v : F) ^ 2 + 1) * g2FundCoevCoeff v a := by
  have hL : ∀ n : ℤ, laurentSpec v
      ⟨(g2RatParam : RatFunc ℂ) ^ n, mem_laurentSubring_zpow g2RatParam n⟩ = (v : F) ^ n :=
    laurentSpec_zpow v
  have h1 : laurentSpec v ⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1,
      (laurentSubring g2RatParam).add_mem (pow_mem (mem_laurentSubring_v _) 2)
        (laurentSubring g2RatParam).one_mem⟩ = (v : F) ^ 2 + 1 := by
    have heq : (⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1,
        (laurentSubring g2RatParam).add_mem (pow_mem (mem_laurentSubring_v _) 2)
          (laurentSubring g2RatParam).one_mem⟩ : laurentSubring g2RatParam) =
        ⟨(g2RatParam : RatFunc ℂ), mem_laurentSubring_v g2RatParam⟩ ^ 2 + 1 := Subtype.ext rfl
    rw [heq, map_add, map_pow, map_one, laurentSpec_v]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
    fin_cases a <;> simp
  have hfac_mem : (g2RatParam : RatFunc ℂ) ^ 2 + 1 ∈ laurentSubring g2RatParam :=
    (laurentSubring g2RatParam).add_mem (pow_mem (mem_laurentSubring_v _) 2)
      (laurentSubring g2RatParam).one_mem
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hrat := g2FundCoevCoeff_scaled_val g2RatParam_sq_add_one_ne_zero (0 : Fin 7)
    rw [g2FundCoevCoeff_scaled_val hv2 (0 : Fin 7)]
    have heq : (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam 0,
        g2FundCoevCoeff_scaled_mem g2RatParam 0⟩ : laurentSubring g2RatParam) =
        ⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1, hfac_mem⟩ *
        ⟨(g2RatParam : RatFunc ℂ) ^ (-5 : ℤ), mem_laurentSubring_zpow g2RatParam (-5)⟩ :=
      Subtype.ext (by exact hrat)
    rw [heq, map_mul, h1, hL (-5)]; rfl
  · have hrat := g2FundCoevCoeff_scaled_val g2RatParam_sq_add_one_ne_zero (1 : Fin 7)
    rw [g2FundCoevCoeff_scaled_val hv2 (1 : Fin 7)]
    have heq : (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam 1,
        g2FundCoevCoeff_scaled_mem g2RatParam 1⟩ : laurentSubring g2RatParam) =
        ⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1, hfac_mem⟩ *
        -⟨(g2RatParam : RatFunc ℂ) ^ (-4 : ℤ), mem_laurentSubring_zpow g2RatParam (-4)⟩ :=
      Subtype.ext (by exact hrat)
    rw [heq, map_mul, map_neg, h1, hL (-4)]; rfl
  · have hrat := g2FundCoevCoeff_scaled_val g2RatParam_sq_add_one_ne_zero (2 : Fin 7)
    rw [g2FundCoevCoeff_scaled_val hv2 (2 : Fin 7)]
    have heq : (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam 2,
        g2FundCoevCoeff_scaled_mem g2RatParam 2⟩ : laurentSubring g2RatParam) =
        ⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1, hfac_mem⟩ *
        ⟨(g2RatParam : RatFunc ℂ) ^ (-1 : ℤ), mem_laurentSubring_zpow g2RatParam (-1)⟩ :=
      Subtype.ext (by exact hrat)
    rw [heq, map_mul, h1, hL (-1)]; rfl
  · have hrat := g2FundCoevCoeff_scaled_val g2RatParam_sq_add_one_ne_zero (3 : Fin 7)
    rw [g2FundCoevCoeff_scaled_val hv2 (3 : Fin 7)]
    have heq : (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam 3,
        g2FundCoevCoeff_scaled_mem g2RatParam 3⟩ : laurentSubring g2RatParam) =
        -(⟨(g2RatParam : RatFunc ℂ), mem_laurentSubring_v g2RatParam⟩ ^ 2) :=
      Subtype.ext (by exact hrat)
    rw [heq, map_neg, map_pow, laurentSpec_v]; rfl
  · have hrat := g2FundCoevCoeff_scaled_val g2RatParam_sq_add_one_ne_zero (4 : Fin 7)
    rw [g2FundCoevCoeff_scaled_val hv2 (4 : Fin 7)]
    have heq : (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam 4,
        g2FundCoevCoeff_scaled_mem g2RatParam 4⟩ : laurentSubring g2RatParam) =
        ⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1, hfac_mem⟩ *
        ⟨(g2RatParam : RatFunc ℂ), mem_laurentSubring_v g2RatParam⟩ :=
      Subtype.ext (by exact hrat)
    rw [heq, map_mul, h1, laurentSpec_v]; rfl
  · have hrat := g2FundCoevCoeff_scaled_val g2RatParam_sq_add_one_ne_zero (5 : Fin 7)
    rw [g2FundCoevCoeff_scaled_val hv2 (5 : Fin 7)]
    have heq : (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam 5,
        g2FundCoevCoeff_scaled_mem g2RatParam 5⟩ : laurentSubring g2RatParam) =
        ⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1, hfac_mem⟩ *
        -(⟨(g2RatParam : RatFunc ℂ), mem_laurentSubring_v g2RatParam⟩ ^ 4) :=
      Subtype.ext (by exact hrat)
    rw [heq, map_mul, map_neg, map_pow, h1, laurentSpec_v]; rfl
  · have hrat := g2FundCoevCoeff_scaled_val g2RatParam_sq_add_one_ne_zero (6 : Fin 7)
    rw [g2FundCoevCoeff_scaled_val hv2 (6 : Fin 7)]
    have heq : (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam 6,
        g2FundCoevCoeff_scaled_mem g2RatParam 6⟩ : laurentSubring g2RatParam) =
        ⟨(g2RatParam : RatFunc ℂ) ^ 2 + 1, hfac_mem⟩ *
        (⟨(g2RatParam : RatFunc ℂ), mem_laurentSubring_v g2RatParam⟩ ^ 5) :=
      Subtype.ext (by exact hrat)
    rw [heq, map_mul, map_pow, h1, laurentSpec_v]; rfl

private lemma laurentSpec_coevPowCoeff_scaled (v : Fˣ) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    ∀ {n : ℕ} (p : g2FundPowIdx n),
      laurentSpec v ⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n * coevPowCoeff g2RatParam p,
        coevPowCoeff_scaled_mem g2RatParam p⟩ =
        ((v : F) ^ 2 + 1) ^ n * coevPowCoeff v p
  | 0, () => by
    have h0 : (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ 0 * coevPowCoeff g2RatParam (n := 0) (),
        coevPowCoeff_scaled_mem g2RatParam (n := 0) ()⟩ : laurentSubring g2RatParam) = 1 := by
      apply Subtype.ext
      change ((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ 0 * (1 : RatFunc ℂ) = 1
      rw [pow_zero, one_mul]
    rw [h0, map_one]
    change (1 : F) = ((v : F) ^ 2 + 1) ^ 0 * 1
    rw [pow_zero, one_mul]
  | n + 1, (p, a) => by
    have heq :
        (⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ (n + 1) *
            coevPowCoeff g2RatParam (n := n + 1) (p, a),
          coevPowCoeff_scaled_mem g2RatParam (n := n + 1) (p, a)⟩ :
            laurentSubring g2RatParam) =
        ⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n * coevPowCoeff g2RatParam p,
          coevPowCoeff_scaled_mem g2RatParam p⟩ *
        ⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam a,
          g2FundCoevCoeff_scaled_mem g2RatParam a⟩ := by
      apply Subtype.ext
      change ((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ (n + 1) *
          (coevPowCoeff g2RatParam p * g2FundCoevCoeff g2RatParam a) =
        (((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n * coevPowCoeff g2RatParam p) *
          (((g2RatParam : RatFunc ℂ) ^ 2 + 1) * g2FundCoevCoeff g2RatParam a)
      ring
    rw [heq, map_mul, laurentSpec_coevPowCoeff_scaled v hv2 p,
      laurentSpec_g2FundCoevCoeff_scaled v hv2 a]
    change (((v : F) ^ 2 + 1) ^ n * coevPowCoeff v p) *
        (((v : F) ^ 2 + 1) * g2FundCoevCoeff v a) =
      ((v : F) ^ 2 + 1) ^ (n + 1) * (coevPowCoeff v p * g2FundCoevCoeff v a)
    ring

private lemma coevPowLin_scaled_laurent (v : Fˣ) (n : ℕ) :
    IsLaurentMap v ((((v : F) ^ 2 + 1) ^ n) • coevPowLin v n) := by
  intro () ⟨p, q⟩
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, coevPowLin_single]
  split_ifs
  · exact coevPowCoeff_scaled_mem v p
  · rw [mul_zero]; exact (laurentSubring v).zero_mem

private lemma mapMat_laurentSpec_coevPowLin_scaled (v : Fˣ) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    mapMat (laurentSpec v)
      ((((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n) • coevPowLin g2RatParam n)
      (coevPowLin_scaled_laurent g2RatParam n) =
      (((v : F) ^ 2 + 1) ^ n) • coevPowLin v n := by
  refine mapMat_eq_of_entries (laurentSpec v) _ (coevPowLin_scaled_laurent g2RatParam n) _
    fun () ⟨p, q⟩ ↦ ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, coevPowLin_single]
  by_cases hq : q = revPow n p
  · subst hq
    simp only [↓reduceIte]
    have heq : (⟨((((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n) • coevPowLin g2RatParam n)
        (Pi.single () 1) (p, revPow n p),
        coevPowLin_scaled_laurent g2RatParam n () (p, revPow n p)⟩ :
          laurentSubring g2RatParam) =
        ⟨((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n * coevPowCoeff g2RatParam p,
          coevPowCoeff_scaled_mem g2RatParam p⟩ :=
      Subtype.ext (by simp [LinearMap.smul_apply, smul_eq_mul, coevPowLin_single])
    rw [heq, laurentSpec_coevPowCoeff_scaled v hv2 p]
  · simp only [hq, ↓reduceIte, mul_zero]
    have h0 : (⟨((((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n) • coevPowLin g2RatParam n)
        (Pi.single () 1) (p, q),
        coevPowLin_scaled_laurent g2RatParam n () (p, q)⟩ :
          laurentSubring g2RatParam) = 0 :=
      Subtype.ext (by simp [LinearMap.smul_apply, smul_eq_mul, coevPowLin_single, hq])
    rw [h0, map_zero]

lemma braidLusHom_aux {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (m n : ℕ) :
    let fRat : G2LusModHom g2RatParam (m + n) (n + m) :=
      G2LusModHom.ofRatModHom
        (g2BraidingPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m n)
    ∃ hf : HasMatEntries (laurentSubring g2RatParam) fRat.toFun,
      (fRat.mapMat (laurentSpec v) (mem_laurentSubring_v g2RatParam)
        (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) hf).toFun =
        permLin (g2SplitEquiv n m).symm ∘ₗ
          g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) ∘ₗ
          permLin (g2SplitEquiv m n) := by
  intro fRat
  have h1 : HasMatEntries (laurentSubring g2RatParam)
      (permLin (F := RatFunc ℂ) (g2SplitEquiv n m).symm) := hasMatEntries_permLin _ _
  have h2 : HasMatEntries (laurentSubring g2RatParam)
      (g2Braiding
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m)
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)) :=
    g2Braiding_fundPow_laurent g2RatParam_valid g2RatParam_sq_add_one_ne_zero m n
  have h3 : HasMatEntries (laurentSubring g2RatParam)
      (permLin (F := RatFunc ℂ) (g2SplitEquiv m n)) := hasMatEntries_permLin _ _
  have heq_rat : fRat.toFun =
      permLin (g2SplitEquiv n m).symm ∘ₗ
        g2Braiding
          (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m)
          (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n) ∘ₗ
        permLin (g2SplitEquiv m n) := by
    refine LinearMap.ext fun x ↦ ?_
    have hS := g2SplitHom_toFun g2RatParam_valid g2RatParam_sq_add_one_ne_zero m n
    exact congrArg (fun z ↦ permLin (F := RatFunc ℂ) (g2SplitEquiv n m).symm
      (g2Braiding
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero m)
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero n) z))
      (LinearMap.congr_fun hS x)
  have hf : HasMatEntries (laurentSubring g2RatParam) fRat.toFun := by
    rw [heq_rat]; exact h1.comp (h2.comp h3)
  refine ⟨hf, ?_⟩
  have hmc1 : mapMat (laurentSpec v) _ (h1.comp (h2.comp h3)) =
      mapMat (laurentSpec v) _ h1 ∘ₗ mapMat (laurentSpec v) _ (h2.comp h3) :=
    mapMat_comp (laurentSpec v) h1 (h2.comp h3)
  have hmc2 : mapMat (laurentSpec v) _ (h2.comp h3) =
      mapMat (laurentSpec v) _ h2 ∘ₗ mapMat (laurentSpec v) _ h3 :=
    mapMat_comp (laurentSpec v) h2 h3
  have hbr : mapMat (laurentSpec v) _ h2 =
      g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) :=
    mapMat_g2Braiding_fundPow (laurentSpec v)
      g2RatParam_valid g2RatParam_sq_add_one_ne_zero hv hv2
      (mem_laurentSubring_v g2RatParam) (mem_laurentSubring_v_inv g2RatParam)
      (laurentSpec_v v) m n
  have hpm1 : mapMat (laurentSpec v) (permLin (F := RatFunc ℂ) (g2SplitEquiv n m).symm) h1 =
      permLin (g2SplitEquiv n m).symm := mapMat_permLin _ _
  have hpm3 : mapMat (laurentSpec v) (permLin (F := RatFunc ℂ) (g2SplitEquiv m n)) h3 =
      permLin (g2SplitEquiv m n) := mapMat_permLin _ _
  refine (mapMat_congr (laurentSpec v) hf (h1.comp (h2.comp h3)) heq_rat).trans
    (hmc1.trans (LinearMap.ext fun x ↦ ?_))
  have hx1 := LinearMap.congr_fun hpm1 (mapMat (laurentSpec v) _ (h2.comp h3) x)
  have hx2 := LinearMap.congr_fun hmc2 x
  have hx3 := LinearMap.congr_fun hpm3 x
  have hxbr := LinearMap.congr_fun hbr (permLin (g2SplitEquiv m n) x)
  exact hx1.trans ((congrArg (permLin (F := F) (g2SplitEquiv n m).symm)
    (hx2.trans ((congrArg (mapMat (laurentSpec v) _ h2) hx3).trans hxbr))))

/-- Braiding `P_{m + n} → P_{n + m}` as a `G2LusModHom` for any valid `v`. -/
def braidLusHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m n : ℕ) :
    G2LusModHom v (m + n) (n + m) :=
  let fRat : G2LusModHom g2RatParam (m + n) (n + m) :=
    G2LusModHom.ofRatModHom
      (g2BraidingPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m n)
  let hf := (braidLusHom_aux hv hv2 m n).choose
  let hbase := fRat.mapMat (laurentSpec v) (mem_laurentSubring_v g2RatParam)
    (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) hf
  hbase.copy
    (permLin (g2SplitEquiv n m).symm ∘ₗ
      g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) ∘ₗ
      permLin (g2SplitEquiv m n))
    (braidLusHom_aux hv hv2 m n).choose_spec

@[simp] lemma braidLusHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (m n : ℕ) :
    (braidLusHom hv hv2 m n).toFun =
      permLin (g2SplitEquiv n m).symm ∘ₗ
        g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) ∘ₗ
        permLin (g2SplitEquiv m n) := rfl

/-- Inverse braiding `P_{n + m} → P_{m + n}` as a `G2LusModHom` for any valid `v`. -/
def braidInvLusHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m n : ℕ) :
    G2LusModHom v (n + m) (m + n) :=
  (braidLusHom hv hv2 m n).ofLinearInv
    (permLin (g2SplitEquiv m n).symm ∘ₗ
      g2BraidingInv (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) ∘ₗ
      permLin (g2SplitEquiv n m))
    (by
      refine LinearMap.ext fun x ↦ ?_
      let M := g2FundPow v hv hv2 m
      let N := g2FundPow v hv hv2 n
      have h1 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv n m))
        (g2Braiding M N (permLin (g2SplitEquiv m n) x))
      have h2 := LinearMap.congr_fun (g2BraidingInv_comp M N) (permLin (g2SplitEquiv m n) x)
      have h3 := LinearMap.congr_fun (permLin_symm_comp (F := F) (g2SplitEquiv m n)) x
      exact (congrArg (fun z ↦ permLin (F := F) (g2SplitEquiv m n).symm (g2BraidingInv M N z))
        h1).trans ((congrArg (permLin (F := F) (g2SplitEquiv m n).symm) h2).trans h3))
    (by
      refine LinearMap.ext fun x ↦ ?_
      let M := g2FundPow v hv hv2 m
      let N := g2FundPow v hv hv2 n
      have h1 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv m n))
        (g2BraidingInv M N (permLin (g2SplitEquiv n m) x))
      have h2 := LinearMap.congr_fun (g2Braiding_comp_inv M N) (permLin (g2SplitEquiv n m) x)
      have h3 := LinearMap.congr_fun (permLin_symm_comp (F := F) (g2SplitEquiv n m)) x
      exact (congrArg (fun z ↦ permLin (F := F) (g2SplitEquiv n m).symm (g2Braiding M N z))
        h1).trans ((congrArg (permLin (F := F) (g2SplitEquiv n m).symm) h2).trans h3))

@[simp] lemma braidInvLusHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (m n : ℕ) :
    (braidInvLusHom hv hv2 m n).toFun =
      permLin (g2SplitEquiv m n).symm ∘ₗ
        g2BraidingInv (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) ∘ₗ
        permLin (g2SplitEquiv n m) := rfl

lemma evLusHom_aux (v : Fˣ) (n : ℕ) :
    let fMod : G2ModHom
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero (n + n))
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero 0) :=
      (evPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).comp
        (g2SplitHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n n)
    let fRat : G2LusModHom g2RatParam (n + n) 0 := G2LusModHom.ofRatModHom fMod
    ∃ hf : HasMatEntries (laurentSubring g2RatParam) fRat.toFun,
      (fRat.mapMat (laurentSpec v) (mem_laurentSubring_v g2RatParam)
        (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) hf).toFun =
        evPowLin v n ∘ₗ permLin (g2SplitEquiv n n) := by
  intro fMod fRat
  have heq_rat : fRat.toFun =
      (evPowLin g2RatParam n ∘ₗ permLin (g2SplitEquiv n n) :
        (g2FundPowIdx (n + n) → RatFunc ℂ) →ₗ[RatFunc ℂ] (g2FundPowIdx 0 → RatFunc ℂ)) := by
    refine LinearMap.ext fun x ↦ ?_
    have hE := evPowHom_toFun g2RatParam_valid g2RatParam_sq_add_one_ne_zero n
    have hS := g2SplitHom_toFun g2RatParam_valid g2RatParam_sq_add_one_ne_zero n n
    exact (LinearMap.congr_fun hE _).trans (congrArg (evPowLin g2RatParam n)
      (LinearMap.congr_fun hS x))
  have h1 : HasMatEntries (laurentSubring g2RatParam) (evPowLin g2RatParam n) :=
    evPowLin_laurent g2RatParam n
  have h2 : HasMatEntries (laurentSubring g2RatParam)
      (permLin (F := RatFunc ℂ) (g2SplitEquiv n n)) := hasMatEntries_permLin _ _
  have hf : HasMatEntries (laurentSubring g2RatParam) fRat.toFun :=
    heq_rat.symm ▸ h1.comp h2
  refine ⟨hf, ?_⟩
  have hmc : mapMat (laurentSpec v) (evPowLin g2RatParam n ∘ₗ permLin (g2SplitEquiv n n))
      (h1.comp h2) = mapMat (laurentSpec v) (evPowLin g2RatParam n) h1 ∘ₗ
        mapMat (laurentSpec v) (permLin (g2SplitEquiv n n)) h2 :=
    mapMat_comp (laurentSpec v) h1 h2
  have hev : mapMat (laurentSpec v) (evPowLin g2RatParam n) h1 = evPowLin v n :=
    mapMat_evPowLin (laurentSpec v) (mem_laurentSubring_v g2RatParam)
      (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) n
  have hpm : mapMat (laurentSpec v) (permLin (g2SplitEquiv n n)) h2 =
      permLin (g2SplitEquiv n n) := mapMat_permLin _ _
  have hcongr : (fRat.mapMat (laurentSpec v) (mem_laurentSubring_v g2RatParam)
        (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) hf).toFun =
      mapMat (laurentSpec v) (evPowLin g2RatParam n ∘ₗ permLin (g2SplitEquiv n n))
        (h1.comp h2) :=
    mapMat_congr (laurentSpec v) hf (h1.comp h2) heq_rat
  refine hcongr.trans (hmc.trans ?_)
  rw [hev, hpm]

/-- Nested self-duality evaluation `P_{n + n} → P_0` as a `G2LusModHom` for any unit `v`. -/
def evLusHom (v : Fˣ) (n : ℕ) : G2LusModHom v (n + n) 0 :=
  let fMod : G2ModHom
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero (n + n))
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero 0) :=
    (evPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).comp
      (g2SplitHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n n)
  let fRat : G2LusModHom g2RatParam (n + n) 0 := G2LusModHom.ofRatModHom fMod
  let hf := (evLusHom_aux v n).choose
  let hbase := fRat.mapMat (laurentSpec v) (mem_laurentSubring_v g2RatParam)
    (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) hf
  hbase.copy (evPowLin v n ∘ₗ permLin (g2SplitEquiv n n)) (evLusHom_aux v n).choose_spec

@[simp] lemma evLusHom_toFun (v : Fˣ) (n : ℕ) :
    (evLusHom v n).toFun = evPowLin v n ∘ₗ permLin (g2SplitEquiv n n) := rfl

lemma coevLusHom_aux {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    let cRat : RatFunc ℂ := ((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n
    let fMod : G2ModHom
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero 0)
        (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero (n + n)) :=
      (g2SplitInvHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n n).comp
        (coevPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)
    let fRat : G2LusModHom g2RatParam 0 (n + n) := cRat • G2LusModHom.ofRatModHom fMod
    ∃ hf : HasMatEntries (laurentSubring g2RatParam) fRat.toFun,
      (fRat.mapMat (laurentSpec v) (mem_laurentSubring_v g2RatParam)
        (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) hf).toFun =
        (((v : F) ^ 2 + 1) ^ n) • (permLin (g2SplitEquiv n n).symm ∘ₗ coevPowLin v n) := by
  intro cRat fMod fRat
  have heq_rat : fRat.toFun =
      (permLin (g2SplitEquiv n n).symm ∘ₗ (cRat • coevPowLin g2RatParam n) :
        (g2FundPowIdx 0 → RatFunc ℂ) →ₗ[RatFunc ℂ] (g2FundPowIdx (n + n) → RatFunc ℂ)) := by
    refine LinearMap.ext fun x ↦ ?_
    have hC := coevPowHom_toFun g2RatParam_valid g2RatParam_sq_add_one_ne_zero n
    have hstep := congrArg (fun z ↦ cRat • permLin (F := RatFunc ℂ) (g2SplitEquiv n n).symm z)
      (LinearMap.congr_fun hC x)
    exact hstep.trans (map_smul (permLin (F := RatFunc ℂ) (g2SplitEquiv n n).symm) cRat
      (coevPowLin g2RatParam n x)).symm
  have h1 : HasMatEntries (laurentSubring g2RatParam)
      (permLin (F := RatFunc ℂ) (g2SplitEquiv n n).symm) := hasMatEntries_permLin _ _
  have h2 : HasMatEntries (laurentSubring g2RatParam) (cRat • coevPowLin g2RatParam n) :=
    coevPowLin_scaled_laurent g2RatParam n
  have hf : HasMatEntries (laurentSubring g2RatParam) fRat.toFun :=
    heq_rat.symm ▸ h1.comp h2
  refine ⟨hf, ?_⟩
  have hmc : mapMat (laurentSpec v)
      (permLin (g2SplitEquiv n n).symm ∘ₗ (cRat • coevPowLin g2RatParam n)) (h1.comp h2) =
      mapMat (laurentSpec v) (permLin (g2SplitEquiv n n).symm) h1 ∘ₗ
        mapMat (laurentSpec v) (cRat • coevPowLin g2RatParam n) h2 :=
    mapMat_comp (laurentSpec v) h1 h2
  have hcongr : (fRat.mapMat (laurentSpec v) (mem_laurentSubring_v g2RatParam)
        (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) hf).toFun =
      mapMat (laurentSpec v)
        (permLin (g2SplitEquiv n n).symm ∘ₗ (cRat • coevPowLin g2RatParam n)) (h1.comp h2) :=
    mapMat_congr (laurentSpec v) hf (h1.comp h2) heq_rat
  have hpm : mapMat (laurentSpec v) (permLin (g2SplitEquiv n n).symm) h1 =
      permLin (g2SplitEquiv n n).symm := mapMat_permLin _ _
  have hcoev : mapMat (laurentSpec v) (cRat • coevPowLin g2RatParam n) h2 =
      (((v : F) ^ 2 + 1) ^ n) • coevPowLin v n :=
    mapMat_laurentSpec_coevPowLin_scaled v hv2 n
  refine hcongr.trans (hmc.trans ?_)
  rw [hpm, hcoev, LinearMap.comp_smul]
  rfl

/-- Nested self-duality coevaluation `P_0 → P_{n + n}` as a `G2LusModHom` for any `v` with
`v² + 1 ≠ 0`. -/
def coevLusHom {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) : G2LusModHom v 0 (n + n) :=
  let cRat : RatFunc ℂ := ((g2RatParam : RatFunc ℂ) ^ 2 + 1) ^ n
  let fMod : G2ModHom
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero 0)
      (g2FundPow g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero (n + n)) :=
    (g2SplitInvHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n n).comp
      (coevPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n)
  let fRat : G2LusModHom g2RatParam 0 (n + n) := cRat • G2LusModHom.ofRatModHom fMod
  let hf := (coevLusHom_aux hv2 n).choose
  let hbase := ((((v : F) ^ 2 + 1) ^ n)⁻¹) •
    fRat.mapMat (laurentSpec v) (mem_laurentSubring_v g2RatParam)
      (mem_laurentSubring_v_inv g2RatParam) (laurentSpec_v v) hf
  hbase.copy (permLin (g2SplitEquiv n n).symm ∘ₗ coevPowLin v n) (by
    dsimp only [hbase]
    refine LinearMap.ext fun x ↦ funext fun p ↦ ?_
    have hsp := congrFun (LinearMap.congr_fun (coevLusHom_aux hv2 n).choose_spec x) p
    change ((((v : F) ^ 2 + 1) ^ n)⁻¹) * _ = _
    rw [hsp]
    change (((v : F) ^ 2 + 1) ^ n)⁻¹ *
        (((v : F) ^ 2 + 1) ^ n * (permLin (g2SplitEquiv n n).symm ∘ₗ coevPowLin v n) x p) = _
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hv2), one_mul]
    rfl)

@[simp] lemma coevLusHom_toFun {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    (coevLusHom hv2 n).toFun = permLin (g2SplitEquiv n n).symm ∘ₗ coevPowLin v n := rfl

end LusztigStructural

/-! ### 2. Index-Level Monoidal Equivalence Lemmas -/

section PermHelpers

variable {F : Type*} [Field F]

lemma g2CastIdx_symm {a b : ℕ} (h : a = b) :
    (g2CastIdx h).symm = g2CastIdx h.symm := by
  subst h; rfl

lemma g2CastIdx_comp_symm {a b : ℕ} (h : a = b) (p : g2FundPowIdx b) :
    g2CastIdx h (g2CastIdx h.symm p) = p := by
  subst h; rfl

lemma permLin_split_assoc (m n p : ℕ) :
    permLin (F := F) (g2SplitEquiv m (n + p)) ∘ₗ permLin (g2CastIdx (Nat.add_assoc m n p)) =
      kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm) ∘ₗ assocLin ∘ₗ
        kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv (m + n) p) := by
  refine linMap_ext_single fun x ⟨a, bc⟩ ↦ ?_
  rw [← g2AssocIdx_eq_castIdx]
  simp only [LinearMap.comp_apply, permLin_single]
  have h1 : kronMap (permLin (F := F) (g2SplitEquiv m n))
      (LinearMap.id : Module.End F (g2FundPowIdx p → F))
      (Pi.single (g2SplitEquiv (m + n) p x) 1) =
      Pi.single (g2SplitEquiv m n (g2SplitEquiv (m + n) p x).1,
        (g2SplitEquiv (m + n) p x).2) 1 := by
    funext ⟨u, v⟩
    rw [kronMap_single, permLin_single, LinearMap.id_apply]
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h1, assocLin_single]
  have h2 : kronMap (LinearMap.id : Module.End F (g2FundPowIdx m → F))
      (permLin (F := F) (g2SplitEquiv n p).symm)
      (Pi.single ((g2SplitEquiv m n (g2SplitEquiv (m + n) p x).1).1,
        ((g2SplitEquiv m n (g2SplitEquiv (m + n) p x).1).2,
          (g2SplitEquiv (m + n) p x).2)) 1) =
      Pi.single ((g2SplitEquiv m n (g2SplitEquiv (m + n) p x).1).1,
        (g2SplitEquiv n p).symm ((g2SplitEquiv m n (g2SplitEquiv (m + n) p x).1).2,
          (g2SplitEquiv (m + n) p x).2)) 1 := by
    funext ⟨u, v⟩
    rw [kronMap_single, permLin_single, LinearMap.id_apply]
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h2, g2SplitEquiv_assoc m n p x]

lemma permLin_assoc_split_symm (m n p : ℕ) :
    permLin (F := F) (g2CastIdx (Nat.add_assoc m n p)) ∘ₗ
      permLin (g2SplitEquiv (m + n) p).symm ∘ₗ
      kronMap (permLin (g2SplitEquiv m n).symm) LinearMap.id =
      permLin (g2SplitEquiv m (n + p)).symm ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm) ∘ₗ assocLin := by
  have h := permLin_split_assoc (F := F) m n p
  have hL : (permLin (F := F) (g2SplitEquiv m (n + p)).symm ∘ₗ
      permLin (g2SplitEquiv m (n + p))) ∘ₗ
      permLin (g2CastIdx (Nat.add_assoc m n p)) =
      permLin (g2CastIdx (Nat.add_assoc m n p)) := by
    rw [permLin_symm_comp, LinearMap.id_comp]
  have hinv := congrArg (fun L ↦ permLin (g2SplitEquiv m (n + p)).symm ∘ₗ L ∘ₗ
    permLin (g2SplitEquiv (m + n) p).symm ∘ₗ
    kronMap (permLin (g2SplitEquiv m n).symm) (LinearMap.id : Module.End F (g2FundPowIdx p → F))) h
  have hLHS : permLin (F := F) (g2SplitEquiv m (n + p)).symm ∘ₗ
      (permLin (g2SplitEquiv m (n + p)) ∘ₗ permLin (g2CastIdx (Nat.add_assoc m n p))) ∘ₗ
      permLin (g2SplitEquiv (m + n) p).symm ∘ₗ
      kronMap (permLin (g2SplitEquiv m n).symm) LinearMap.id =
      permLin (g2CastIdx (Nat.add_assoc m n p)) ∘ₗ
        permLin (g2SplitEquiv (m + n) p).symm ∘ₗ
        kronMap (permLin (g2SplitEquiv m n).symm) LinearMap.id := by
    simp only [← LinearMap.comp_assoc, permLin_symm_comp, LinearMap.id_comp]
  have hRHS : permLin (F := F) (g2SplitEquiv m (n + p)).symm ∘ₗ
      (kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm) ∘ₗ assocLin ∘ₗ
        kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv (m + n) p)) ∘ₗ
      permLin (g2SplitEquiv (m + n) p).symm ∘ₗ
      kronMap (permLin (g2SplitEquiv m n).symm) LinearMap.id =
      permLin (g2SplitEquiv m (n + p)).symm ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm) ∘ₗ assocLin := by
    calc _ = permLin (g2SplitEquiv m (n + p)).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm) ∘ₗ assocLin ∘ₗ
          kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
          (permLin (g2SplitEquiv (m + n) p) ∘ₗ permLin (g2SplitEquiv (m + n) p).symm) ∘ₗ
          kronMap (permLin (g2SplitEquiv m n).symm) LinearMap.id := by
          simp only [LinearMap.comp_assoc]
      _ = permLin (g2SplitEquiv m (n + p)).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm) ∘ₗ assocLin ∘ₗ
          (kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
            kronMap (permLin (g2SplitEquiv m n).symm) LinearMap.id) := by
          rw [permLin_comp_symm, LinearMap.id_comp]
      _ = _ := by
          rw [kronMap_comp, permLin_comp_symm, LinearMap.id_comp, kronMap_id, LinearMap.comp_id]
  exact hLHS.symm.trans (hinv.trans hRHS)

lemma permLin_split_assoc_inv (m n p : ℕ) :
    kronMap (permLin (F := F) (g2SplitEquiv m n)) LinearMap.id ∘ₗ
      permLin (g2SplitEquiv (m + n) p) ∘ₗ
      permLin (g2CastIdx (Nat.add_assoc m n p).symm) =
      assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv n p)) ∘ₗ
        permLin (g2SplitEquiv m (n + p)) := by
  have h := permLin_split_assoc (F := F) m n p
  have hcast : permLin (F := F) (g2CastIdx (Nat.add_assoc m n p)) ∘ₗ
      permLin (g2CastIdx (Nat.add_assoc m n p).symm) = LinearMap.id := by
    rw [← permLin_trans]; convert permLin_refl (F := F)
    ext x; exact g2CastIdx_comp_symm (Nat.add_assoc m n p) x
  have hstep := congrArg (fun L ↦ assocLinInv ∘ₗ
    kronMap (LinearMap.id : Module.End F (g2FundPowIdx m → F))
      (permLin (g2SplitEquiv n p)) ∘ₗ L ∘ₗ
    permLin (g2CastIdx (Nat.add_assoc m n p).symm)) h
  have hLHS : assocLinInv ∘ₗ
      kronMap (LinearMap.id : Module.End F (g2FundPowIdx m → F)) (permLin (g2SplitEquiv n p)) ∘ₗ
      (permLin (g2SplitEquiv m (n + p)) ∘ₗ permLin (g2CastIdx (Nat.add_assoc m n p))) ∘ₗ
      permLin (g2CastIdx (Nat.add_assoc m n p).symm) =
      assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv n p)) ∘ₗ
        permLin (g2SplitEquiv m (n + p)) := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply]
    congr 3
    exact LinearMap.congr_fun hcast x
  have hRHS : assocLinInv ∘ₗ
      kronMap (LinearMap.id : Module.End F (g2FundPowIdx m → F)) (permLin (g2SplitEquiv n p)) ∘ₗ
      (kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm) ∘ₗ assocLin ∘ₗ
        kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv (m + n) p)) ∘ₗ
      permLin (g2CastIdx (Nat.add_assoc m n p).symm) =
      kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv (m + n) p) ∘ₗ
        permLin (g2CastIdx (Nat.add_assoc m n p).symm) := by
    calc _ = assocLinInv ∘ₗ
          (kronMap LinearMap.id (permLin (g2SplitEquiv n p)) ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm)) ∘ₗ
          assocLin ∘ₗ kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (m + n) p) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc m n p).symm) := by
          simp only [LinearMap.comp_assoc]
      _ = (assocLinInv ∘ₗ assocLin) ∘ₗ
          kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (m + n) p) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc m n p).symm) := by
          rw [kronMap_comp, LinearMap.id_comp, permLin_comp_symm, kronMap_id, LinearMap.id_comp]
          simp only [LinearMap.comp_assoc]
      _ = _ := by rw [assocLinInv_comp, LinearMap.id_comp]
  exact hRHS.symm.trans (hstep.symm.trans hLHS)

lemma permLin_assoc_symm_split (m n p : ℕ) :
    kronMap (permLin (F := F) (g2SplitEquiv m n)) LinearMap.id ∘ₗ
      permLin (g2SplitEquiv (m + n) p) =
      assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv n p)) ∘ₗ
        permLin (g2SplitEquiv m (n + p)) ∘ₗ permLin (g2CastIdx (Nat.add_assoc m n p)) := by
  have h := permLin_split_assoc (F := F) m n p
  calc kronMap (permLin (F := F) (g2SplitEquiv m n)) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv (m + n) p)
      = (assocLinInv ∘ₗ assocLin) ∘ₗ
          kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (m + n) p) := by
        rw [assocLinInv_comp, LinearMap.id_comp]
    _ = assocLinInv ∘ₗ
          (kronMap LinearMap.id (permLin (g2SplitEquiv n p)) ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm)) ∘ₗ
          assocLin ∘ₗ kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (m + n) p) := by
        rw [kronMap_comp, LinearMap.id_comp, permLin_comp_symm, kronMap_id, LinearMap.id_comp]
        simp only [LinearMap.comp_assoc]
    _ = assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv n p)) ∘ₗ
          (kronMap LinearMap.id (permLin (g2SplitEquiv n p).symm) ∘ₗ
            assocLin ∘ₗ kronMap (permLin (g2SplitEquiv m n)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (m + n) p)) := by
        simp only [LinearMap.comp_assoc]
    _ = assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv n p)) ∘ₗ
          permLin (g2SplitEquiv m (n + p)) ∘ₗ permLin (g2CastIdx (Nat.add_assoc m n p)) := by
        rw [← h]

end PermHelpers

/-! ### 3. The Universal Category `G2PowCat` -/

/-- The universal category of tensor powers $P_n = V(\omega_1)^{\otimes n}$ of the fundamental
module of $U_v(\mathfrak{g}_2)$, with Lusztig-form module homomorphisms as morphisms. -/
@[ext]
structure G2PowCat {F : Type} [Field F] (v : Fˣ) (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) : Type where
  /-- Tensor power exponent $n \in \mathbb{N}$. -/
  len : ℕ

namespace G2PowCat

variable {F : Type} [Field F] {v : Fˣ} {hv : ValidParam v} {hv2 : (v : F) ^ 2 + 1 ≠ 0}

instance instCategory : Category.{0} (G2PowCat v hv hv2) where
  Hom X Y := G2LusModHom v X.len Y.len
  id X := G2LusModHom.id v X.len
  comp f g := g.comp f
  id_comp f := G2LusModHom.comp_id f
  comp_id f := G2LusModHom.id_comp f
  assoc f g h := (G2LusModHom.comp_assoc h g f).symm

@[simp] lemma id_toFun (X : G2PowCat v hv hv2) :
    ((𝟙 X : X ⟶ X) : G2LusModHom v X.len X.len).toFun = LinearMap.id := rfl

@[simp] lemma comp_toFun {X Y Z : G2PowCat v hv hv2} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ₗ f.toFun := rfl

instance instPreadditive : Preadditive (G2PowCat v hv hv2) where
  homGroup X Y := inferInstanceAs (AddCommGroup (G2LusModHom v X.len Y.len))
  add_comp _ _ _ f₁ f₂ g := G2LusModHom.ext (LinearMap.ext fun x ↦ by
    change g.toFun ((f₁.toFun + f₂.toFun) x) = (g.toFun ∘ₗ f₁.toFun) x + (g.toFun ∘ₗ f₂.toFun) x
    simp)
  comp_add _ _ _ f g₁ g₂ := G2LusModHom.ext (LinearMap.ext fun x ↦ by
    change (g₁.toFun + g₂.toFun) (f.toFun x) = (g₁.toFun ∘ₗ f.toFun) x + (g₂.toFun ∘ₗ f.toFun) x
    simp)

instance instLinear : Linear F (G2PowCat v hv hv2) where
  homModule X Y := inferInstanceAs (Module F (G2LusModHom v X.len Y.len))
  smul_comp _ _ _ c f g := G2LusModHom.ext (LinearMap.ext fun x ↦ by
    change g.toFun (c • f.toFun x) = c • g.toFun (f.toFun x)
    exact map_smul g.toFun c (f.toFun x))
  comp_smul _ _ _ f c g := G2LusModHom.ext (LinearMap.ext fun x ↦ rfl)

/-- Canonical cast isomorphism in `G2PowCat` along an equality of tensor lengths. -/
def castIso {X Y : G2PowCat v hv hv2} (h : X.len = Y.len) : X ≅ Y where
  hom := G2LusModHom.castHom v h
  inv := G2LusModHom.castHom v h.symm
  hom_inv_id := by
    change (G2LusModHom.castHom v h.symm).comp (G2LusModHom.castHom v h) = G2LusModHom.id v X.len
    rw [G2LusModHom.castHom_comp_castHom, G2LusModHom.castHom_refl]
  inv_hom_id := by
    change (G2LusModHom.castHom v h).comp (G2LusModHom.castHom v h.symm) = G2LusModHom.id v Y.len
    rw [G2LusModHom.castHom_comp_castHom, G2LusModHom.castHom_refl]

@[simp] lemma castIso_hom {X Y : G2PowCat v hv hv2} (h : X.len = Y.len) :
    (castIso h).hom = G2LusModHom.castHom v h := rfl

@[simp] lemma castIso_inv {X Y : G2PowCat v hv hv2} (h : X.len = Y.len) :
    (castIso h).inv = G2LusModHom.castHom v h.symm := rfl

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (G2PowCat v hv hv2) where
  tensorObj X Y := ⟨X.len + Y.len⟩
  whiskerLeft X _ _ g := (G2LusModHom.id v X.len).tensor g
  whiskerRight f Y := f.tensor (G2LusModHom.id v Y.len)
  tensorHom f g := f.tensor g
  tensorUnit := ⟨0⟩
  associator X Y Z := castIso (Nat.add_assoc X.len Y.len Z.len)
  leftUnitor X := castIso (Nat.zero_add X.len)
  rightUnitor X := castIso (Nat.add_zero X.len)

@[simp] lemma tensorObj_len (X Y : G2PowCat v hv hv2) : (X ⊗ Y).len = X.len + Y.len := rfl

@[simp] lemma tensorUnit_len : (𝟙_ (G2PowCat v hv hv2)).len = 0 := rfl

@[simp] lemma tensorHom_toFun {X₁ Y₁ X₂ Y₂ : G2PowCat v hv hv2} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).toFun =
      permLin (g2SplitEquiv Y₁.len Y₂.len).symm ∘ₗ kronMap f.toFun g.toFun ∘ₗ
        permLin (g2SplitEquiv X₁.len X₂.len) := rfl

instance instMonoidalCategory : MonoidalCategory (G2PowCat v hv hv2) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ G2LusModHom.tensor_id_id v X₁.len X₂.len)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      G2LusModHom.tensor_comp_tensor f₁ f₂ g₁ g₂)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      apply G2LusModHom.ext
      change permLin (g2CastIdx (Nat.add_assoc Y₁.len Y₂.len Y₃.len)) ∘ₗ
          (permLin (g2SplitEquiv (Y₁.len + Y₂.len) Y₃.len).symm ∘ₗ
            kronMap (permLin (g2SplitEquiv Y₁.len Y₂.len).symm ∘ₗ
              kronMap f₁.toFun f₂.toFun ∘ₗ permLin (g2SplitEquiv X₁.len X₂.len)) f₃.toFun ∘ₗ
            permLin (g2SplitEquiv (X₁.len + X₂.len) X₃.len)) =
          (permLin (g2SplitEquiv Y₁.len (Y₂.len + Y₃.len)).symm ∘ₗ
            kronMap f₁.toFun (permLin (g2SplitEquiv Y₂.len Y₃.len).symm ∘ₗ
              kronMap f₂.toFun f₃.toFun ∘ₗ permLin (g2SplitEquiv X₂.len X₃.len)) ∘ₗ
            permLin (g2SplitEquiv X₁.len (X₂.len + X₃.len))) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc X₁.len X₂.len X₃.len))
      have hL1 : kronMap (permLin (F := F) (g2SplitEquiv Y₁.len Y₂.len).symm ∘ₗ
            kronMap f₁.toFun f₂.toFun ∘ₗ permLin (g2SplitEquiv X₁.len X₂.len)) f₃.toFun =
          kronMap (permLin (g2SplitEquiv Y₁.len Y₂.len).symm) LinearMap.id ∘ₗ
            kronMap (kronMap f₁.toFun f₂.toFun) f₃.toFun ∘ₗ
            kronMap (permLin (g2SplitEquiv X₁.len X₂.len)) LinearMap.id := by
        rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, LinearMap.comp_id]
      have hR1 : kronMap f₁.toFun (permLin (F := F) (g2SplitEquiv Y₂.len Y₃.len).symm ∘ₗ
            kronMap f₂.toFun f₃.toFun ∘ₗ permLin (g2SplitEquiv X₂.len X₃.len)) =
          kronMap LinearMap.id (permLin (g2SplitEquiv Y₂.len Y₃.len).symm) ∘ₗ
            kronMap f₁.toFun (kronMap f₂.toFun f₃.toFun) ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv X₂.len X₃.len)) := by
        rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, LinearMap.comp_id]
      rw [hL1, hR1]
      calc _ = (permLin (g2CastIdx (Nat.add_assoc Y₁.len Y₂.len Y₃.len)) ∘ₗ
            permLin (g2SplitEquiv (Y₁.len + Y₂.len) Y₃.len).symm ∘ₗ
            kronMap (permLin (g2SplitEquiv Y₁.len Y₂.len).symm) LinearMap.id) ∘ₗ
            kronMap (kronMap f₁.toFun f₂.toFun) f₃.toFun ∘ₗ
            kronMap (permLin (g2SplitEquiv X₁.len X₂.len)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (X₁.len + X₂.len) X₃.len) := by
            simp only [LinearMap.comp_assoc]
        _ = (permLin (g2SplitEquiv Y₁.len (Y₂.len + Y₃.len)).symm ∘ₗ
              kronMap LinearMap.id (permLin (g2SplitEquiv Y₂.len Y₃.len).symm) ∘ₗ assocLin) ∘ₗ
            kronMap (kronMap f₁.toFun f₂.toFun) f₃.toFun ∘ₗ
            kronMap (permLin (g2SplitEquiv X₁.len X₂.len)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (X₁.len + X₂.len) X₃.len) := by
            rw [permLin_assoc_split_symm]
        _ = permLin (g2SplitEquiv Y₁.len (Y₂.len + Y₃.len)).symm ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv Y₂.len Y₃.len).symm) ∘ₗ
            (assocLin ∘ₗ kronMap (kronMap f₁.toFun f₂.toFun) f₃.toFun) ∘ₗ
            (kronMap (permLin (g2SplitEquiv X₁.len X₂.len)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (X₁.len + X₂.len) X₃.len)) := by
            simp only [LinearMap.comp_assoc]
        _ = permLin (g2SplitEquiv Y₁.len (Y₂.len + Y₃.len)).symm ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv Y₂.len Y₃.len).symm) ∘ₗ
            (kronMap f₁.toFun (kronMap f₂.toFun f₃.toFun) ∘ₗ assocLin) ∘ₗ
            (assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv X₂.len X₃.len)) ∘ₗ
            permLin (g2SplitEquiv X₁.len (X₂.len + X₃.len)) ∘ₗ
            permLin (g2CastIdx (Nat.add_assoc X₁.len X₂.len X₃.len))) := by
            rw [assocLin_comp_kronMap, permLin_assoc_symm_split]
        _ = _ := by
            refine LinearMap.ext fun x ↦ ?_
            simp only [LinearMap.comp_apply]
            have ha := LinearMap.congr_fun (assocLin_comp_inv (F := F)
              (ι := g2FundPowIdx X₁.len) (κ := g2FundPowIdx X₂.len) (τ := g2FundPowIdx X₃.len))
              (kronMap LinearMap.id (permLin (g2SplitEquiv X₂.len X₃.len))
                (permLin (g2SplitEquiv X₁.len (X₂.len + X₃.len))
                  (permLin (g2CastIdx (Nat.add_assoc X₁.len X₂.len X₃.len)) x)))
            rw [LinearMap.comp_apply, LinearMap.id_apply] at ha
            rw [ha])
    (leftUnitor_naturality := fun {X Y} f ↦ by
      apply G2LusModHom.ext
      refine linMap_ext_single fun a b ↦ ?_
      change (permLin (g2CastIdx (Nat.zero_add Y.len)) ∘ₗ
          permLin (g2SplitEquiv 0 Y.len).symm ∘ₗ
          kronMap LinearMap.id f.toFun ∘ₗ permLin (g2SplitEquiv 0 X.len))
          (Pi.single a 1) b =
        (f.toFun ∘ₗ permLin (g2CastIdx (Nat.zero_add X.len))) (Pi.single a 1) b
      simp only [LinearMap.comp_apply, permLin_single, permLin_apply]
      have hX : g2SplitEquiv 0 X.len a = ((), g2CastIdx (Nat.zero_add X.len) a) := by
        ext
        · rfl
        · rw [g2SplitEquiv_leftUnitor, g2LeftUnitorIdx_eq_castIdx]
      have hY : (g2SplitEquiv 0 Y.len) ((g2CastIdx (Nat.zero_add Y.len)).symm b) = ((), b) := by
        ext
        · rfl
        · rw [g2SplitEquiv_leftUnitor, g2LeftUnitorIdx_eq_castIdx, Equiv.apply_symm_apply]
      rw [hX, show ((g2SplitEquiv 0 Y.len).symm.symm ((g2CastIdx (Nat.zero_add Y.len)).symm b)) =
        ((), b) from hY]
      have hk := kronMap_single (LinearMap.id : Module.End F (Unit → F)) f.toFun ()
        (g2CastIdx (Nat.zero_add X.len) a) ((), b)
      exact hk.trans (by rw [LinearMap.id_apply, Pi.single_eq_same, one_mul]))
    (rightUnitor_naturality := fun {X Y} f ↦ by
      apply G2LusModHom.ext
      refine linMap_ext_single fun a b ↦ ?_
      change (permLin (g2CastIdx (Nat.add_zero Y.len)) ∘ₗ
          permLin (g2SplitEquiv Y.len 0).symm ∘ₗ
          kronMap f.toFun LinearMap.id ∘ₗ permLin (g2SplitEquiv X.len 0))
          (Pi.single a 1) b =
        (f.toFun ∘ₗ permLin (g2CastIdx (Nat.add_zero X.len))) (Pi.single a 1) b
      simp only [LinearMap.comp_apply, permLin_single, permLin_apply]
      have hX : g2SplitEquiv X.len 0 a = (a, ()) := rfl
      have hY : (g2SplitEquiv Y.len 0) ((g2CastIdx (Nat.add_zero Y.len)).symm b) = (b, ()) := rfl
      rw [hX, show (g2SplitEquiv Y.len 0).symm.symm ((g2CastIdx (Nat.add_zero Y.len)).symm b) =
        (b, ()) from hY]
      have hk := kronMap_single f.toFun (LinearMap.id : Module.End F (Unit → F)) a () (b, ())
      exact hk.trans (by rw [LinearMap.id_apply, Pi.single_eq_same, mul_one]; rfl))
    (pentagon := fun W X Y Z ↦ by
      change ((G2LusModHom.id v W.len).tensor
          (G2LusModHom.castHom v (Nat.add_assoc X.len Y.len Z.len))).comp
        ((G2LusModHom.castHom v (Nat.add_assoc W.len (X.len + Y.len) Z.len)).comp
          ((G2LusModHom.castHom v (Nat.add_assoc W.len X.len Y.len)).tensor
            (G2LusModHom.id v Z.len))) =
        (G2LusModHom.castHom v (Nat.add_assoc W.len X.len (Y.len + Z.len))).comp
          (G2LusModHom.castHom v (Nat.add_assoc (W.len + X.len) Y.len Z.len))
      rw [G2LusModHom.castHom_tensor_id, G2LusModHom.id_tensor_castHom,
        G2LusModHom.castHom_comp_castHom, G2LusModHom.castHom_comp_castHom,
        G2LusModHom.castHom_comp_castHom])
    (triangle := fun X Y ↦ by
      change ((G2LusModHom.id v X.len).tensor
          (G2LusModHom.castHom v (Nat.zero_add Y.len))).comp
        (G2LusModHom.castHom v (Nat.add_assoc X.len 0 Y.len)) =
        (G2LusModHom.castHom v (Nat.add_zero X.len)).tensor (G2LusModHom.id v Y.len)
      rw [G2LusModHom.id_tensor_castHom, G2LusModHom.castHom_tensor_id,
        G2LusModHom.castHom_comp_castHom])

instance instMonoidalPreadditive : MonoidalPreadditive (G2PowCat v hv hv2) where
  whiskerLeft_zero {X Y Z} := G2LusModHom.ext (by
    change permLin (g2SplitEquiv X.len Z.len).symm ∘ₗ
        kronMap LinearMap.id (0 : (g2FundPowIdx Y.len → F) →ₗ[F] (g2FundPowIdx Z.len → F)) ∘ₗ
        permLin (g2SplitEquiv X.len Y.len) = 0
    rw [kronMap_zero_right, LinearMap.zero_comp, LinearMap.comp_zero])
  zero_whiskerRight {X Y Z} := G2LusModHom.ext (by
    change permLin (g2SplitEquiv Z.len X.len).symm ∘ₗ
        kronMap (0 : (g2FundPowIdx Y.len → F) →ₗ[F] (g2FundPowIdx Z.len → F)) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv Y.len X.len) = 0
    rw [kronMap_zero_left, LinearMap.zero_comp, LinearMap.comp_zero])
  whiskerLeft_add {X Y Z} f g := G2LusModHom.ext (by
    change permLin (g2SplitEquiv X.len Z.len).symm ∘ₗ
        kronMap LinearMap.id (f.toFun + g.toFun) ∘ₗ
        permLin (g2SplitEquiv X.len Y.len) =
      permLin (g2SplitEquiv X.len Z.len).symm ∘ₗ
        kronMap LinearMap.id f.toFun ∘ₗ permLin (g2SplitEquiv X.len Y.len) +
      permLin (g2SplitEquiv X.len Z.len).symm ∘ₗ
        kronMap LinearMap.id g.toFun ∘ₗ permLin (g2SplitEquiv X.len Y.len)
    rw [kronMap_add_right, LinearMap.add_comp, LinearMap.comp_add])
  add_whiskerRight {X Y Z} f g := G2LusModHom.ext (by
    change permLin (g2SplitEquiv Z.len X.len).symm ∘ₗ
        kronMap (f.toFun + g.toFun) LinearMap.id ∘ₗ
        permLin (g2SplitEquiv Y.len X.len) =
      permLin (g2SplitEquiv Z.len X.len).symm ∘ₗ
        kronMap f.toFun LinearMap.id ∘ₗ permLin (g2SplitEquiv Y.len X.len) +
      permLin (g2SplitEquiv Z.len X.len).symm ∘ₗ
        kronMap g.toFun LinearMap.id ∘ₗ permLin (g2SplitEquiv Y.len X.len)
    rw [kronMap_add_left, LinearMap.add_comp, LinearMap.comp_add])

instance instG2MonLin : MonoidalLinear F (G2PowCat v hv hv2) where
  whiskerLeft_smul X {Y Z} c f := G2LusModHom.ext (by
    change permLin (g2SplitEquiv X.len Z.len).symm ∘ₗ
        kronMap LinearMap.id (c • f.toFun) ∘ₗ permLin (g2SplitEquiv X.len Y.len) =
      c • (permLin (g2SplitEquiv X.len Z.len).symm ∘ₗ
        kronMap LinearMap.id f.toFun ∘ₗ permLin (g2SplitEquiv X.len Y.len))
    rw [kronMap_smul_right, LinearMap.smul_comp, LinearMap.comp_smul])
  smul_whiskerRight c {Y Z} f X := G2LusModHom.ext (by
    change permLin (g2SplitEquiv Z.len X.len).symm ∘ₗ
        kronMap (c • f.toFun) LinearMap.id ∘ₗ permLin (g2SplitEquiv Y.len X.len) =
      c • (permLin (g2SplitEquiv Z.len X.len).symm ∘ₗ
        kronMap f.toFun LinearMap.id ∘ₗ permLin (g2SplitEquiv Y.len X.len))
    rw [kronMap_smul_left, LinearMap.smul_comp, LinearMap.comp_smul])

/-! ### 4. Braiding, Self-Duality, Pivotal, and Spherical Structure -/

instance instG2Braided : BraidedCategory (G2PowCat v hv hv2) where
  braiding X Y :=
    { hom := braidLusHom hv hv2 X.len Y.len
      inv := braidInvLusHom hv hv2 X.len Y.len
      hom_inv_id := by
        apply G2LusModHom.ext
        refine LinearMap.ext fun x ↦ ?_
        let M := g2FundPow v hv hv2 X.len
        let N := g2FundPow v hv hv2 Y.len
        have h1 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv Y.len X.len))
          (g2Braiding M N (permLin (g2SplitEquiv X.len Y.len) x))
        have h2 := LinearMap.congr_fun (g2BraidingInv_comp M N)
          (permLin (g2SplitEquiv X.len Y.len) x)
        have h3 := LinearMap.congr_fun (permLin_symm_comp (F := F) (g2SplitEquiv X.len Y.len)) x
        exact (congrArg (fun z ↦ permLin (F := F) (g2SplitEquiv X.len Y.len).symm
          (g2BraidingInv M N z)) h1).trans
          ((congrArg (permLin (F := F) (g2SplitEquiv X.len Y.len).symm) h2).trans h3)
      inv_hom_id := by
        apply G2LusModHom.ext
        refine LinearMap.ext fun x ↦ ?_
        let M := g2FundPow v hv hv2 X.len
        let N := g2FundPow v hv hv2 Y.len
        have h1 := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv X.len Y.len))
          (g2BraidingInv M N (permLin (g2SplitEquiv Y.len X.len) x))
        have h2 := LinearMap.congr_fun (g2Braiding_comp_inv M N)
          (permLin (g2SplitEquiv Y.len X.len) x)
        have h3 := LinearMap.congr_fun (permLin_symm_comp (F := F) (g2SplitEquiv Y.len X.len)) x
        exact (congrArg (fun z ↦ permLin (F := F) (g2SplitEquiv Y.len X.len).symm
          (g2Braiding M N z)) h1).trans
          ((congrArg (permLin (F := F) (g2SplitEquiv Y.len X.len).symm) h2).trans h3) }
  braiding_naturality_right X Y₁ Y₂ f := by
    apply G2LusModHom.ext
    have hnat : kronMap f.toFun
          (LinearMap.id : Module.End F (g2FundPowIdx X.len → F)) ∘ₗ
        (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Y₁.len) :
          (g2FundPowIdx X.len × g2FundPowIdx Y₁.len → F) →ₗ[F]
            (g2FundPowIdx Y₁.len × g2FundPowIdx X.len → F)) =
        (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Y₂.len) :
          (g2FundPowIdx X.len × g2FundPowIdx Y₂.len → F) →ₗ[F]
            (g2FundPowIdx Y₂.len × g2FundPowIdx X.len → F)) ∘ₗ
        kronMap LinearMap.id f.toFun :=
      g2Braiding_natural (G2ModHom.id (g2FundPow v hv hv2 X.len)) (f.toG2ModHom hv hv2)
    refine LinearMap.ext fun x ↦ ?_
    change permLin (g2SplitEquiv Y₂.len X.len).symm
        (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Y₂.len)
          (permLin (g2SplitEquiv X.len Y₂.len)
            (permLin (g2SplitEquiv X.len Y₂.len).symm
              (kronMap LinearMap.id f.toFun (permLin (g2SplitEquiv X.len Y₁.len) x))))) =
      permLin (g2SplitEquiv Y₂.len X.len).symm
        (kronMap f.toFun LinearMap.id
          (permLin (g2SplitEquiv Y₁.len X.len)
            (permLin (g2SplitEquiv Y₁.len X.len).symm
              (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Y₁.len)
                (permLin (g2SplitEquiv X.len Y₁.len) x)))))
    apply congrArg (permLin (F := F) (g2SplitEquiv Y₂.len X.len).symm)
    have hL := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv X.len Y₂.len))
      (kronMap LinearMap.id f.toFun (permLin (g2SplitEquiv X.len Y₁.len) x))
    have hR := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv Y₁.len X.len))
      (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Y₁.len)
        (permLin (g2SplitEquiv X.len Y₁.len) x))
    have hM := LinearMap.congr_fun hnat (permLin (g2SplitEquiv X.len Y₁.len) x)
    exact (congrArg (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Y₂.len)) hL).trans
      (hM.symm.trans (congrArg (kronMap f.toFun LinearMap.id) hR.symm))
  braiding_naturality_left {X₁ X₂} f Y := by
    apply G2LusModHom.ext
    have hnat : kronMap (LinearMap.id : Module.End F (g2FundPowIdx Y.len → F)) f.toFun ∘ₗ
        (g2Braiding (g2FundPow v hv hv2 X₁.len) (g2FundPow v hv hv2 Y.len) :
          (g2FundPowIdx X₁.len × g2FundPowIdx Y.len → F) →ₗ[F]
            (g2FundPowIdx Y.len × g2FundPowIdx X₁.len → F)) =
        (g2Braiding (g2FundPow v hv hv2 X₂.len) (g2FundPow v hv hv2 Y.len) :
          (g2FundPowIdx X₂.len × g2FundPowIdx Y.len → F) →ₗ[F]
            (g2FundPowIdx Y.len × g2FundPowIdx X₂.len → F)) ∘ₗ
        kronMap f.toFun LinearMap.id :=
      g2Braiding_natural (f.toG2ModHom hv hv2) (G2ModHom.id (g2FundPow v hv hv2 Y.len))
    refine LinearMap.ext fun x ↦ ?_
    change permLin (g2SplitEquiv Y.len X₂.len).symm
        (g2Braiding (g2FundPow v hv hv2 X₂.len) (g2FundPow v hv hv2 Y.len)
          (permLin (g2SplitEquiv X₂.len Y.len)
            (permLin (g2SplitEquiv X₂.len Y.len).symm
              (kronMap f.toFun LinearMap.id (permLin (g2SplitEquiv X₁.len Y.len) x))))) =
      permLin (g2SplitEquiv Y.len X₂.len).symm
        (kronMap LinearMap.id f.toFun
          (permLin (g2SplitEquiv Y.len X₁.len)
            (permLin (g2SplitEquiv Y.len X₁.len).symm
              (g2Braiding (g2FundPow v hv hv2 X₁.len) (g2FundPow v hv hv2 Y.len)
                (permLin (g2SplitEquiv X₁.len Y.len) x)))))
    apply congrArg (permLin (F := F) (g2SplitEquiv Y.len X₂.len).symm)
    have hL := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv X₂.len Y.len))
      (kronMap f.toFun LinearMap.id (permLin (g2SplitEquiv X₁.len Y.len) x))
    have hR := LinearMap.congr_fun (permLin_comp_symm (F := F) (g2SplitEquiv Y.len X₁.len))
      (g2Braiding (g2FundPow v hv hv2 X₁.len) (g2FundPow v hv hv2 Y.len)
        (permLin (g2SplitEquiv X₁.len Y.len) x))
    have hM := LinearMap.congr_fun hnat (permLin (g2SplitEquiv X₁.len Y.len) x)
    exact (congrArg (g2Braiding (g2FundPow v hv hv2 X₂.len) (g2FundPow v hv hv2 Y.len)) hL).trans
      (hM.symm.trans (congrArg (kronMap LinearMap.id f.toFun) hR.symm))
  hexagon_forward X Y Z := by
    apply G2LusModHom.ext
    have hR := g2Braiding_tensor_right (g2FundPow v hv hv2 X.len)
      (g2FundPow v hv hv2 Y.len) (g2FundPow v hv hv2 Z.len)
    have hnat := g2Braiding_natural
      (G2ModHom.id (g2FundPow v hv hv2 X.len)) (g2SplitInvHom hv hv2 Y.len Z.len)
    have hB : (g2Braiding (g2FundPow v hv hv2 X.len)
        (g2FundPow v hv hv2 (Y.len + Z.len)) :
          (g2FundPowIdx X.len × g2FundPowIdx (Y.len + Z.len) → F) →ₗ[F]
            (g2FundPowIdx (Y.len + Z.len) × g2FundPowIdx X.len → F)) =
        kronMap (permLin (g2SplitEquiv Y.len Z.len).symm) LinearMap.id ∘ₗ
        (assocLinInv ∘ₗ
          kronMap LinearMap.id
            (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Z.len) :
              (g2FundPowIdx X.len × g2FundPowIdx Z.len → F) →ₗ[F]
                (g2FundPowIdx Z.len × g2FundPowIdx X.len → F)) ∘ₗ
          assocLin ∘ₗ
          kronMap
            (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Y.len) :
              (g2FundPowIdx X.len × g2FundPowIdx Y.len → F) →ₗ[F]
                (g2FundPowIdx Y.len × g2FundPowIdx X.len → F)) LinearMap.id ∘ₗ
          assocLinInv) ∘ₗ
        kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) := by
      refine LinearMap.ext fun x ↦ ?_
      have hkid : kronMap (LinearMap.id : Module.End F (g2FundPowIdx X.len → F))
            (permLin (F := F) (g2SplitEquiv Y.len Z.len).symm) ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) = LinearMap.id := by
        rw [kronMap_comp, LinearMap.id_comp, permLin_symm_comp, kronMap_id]
      have hkx := LinearMap.congr_fun hkid x
      have hn := LinearMap.congr_fun hnat
        (kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) x)
      have hr := LinearMap.congr_fun hR
        (kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) x)
      exact (congrArg (g2Braiding (g2FundPow v hv hv2 X.len)
          (g2FundPow v hv hv2 (Y.len + Z.len))) hkx.symm).trans
        (hn.symm.trans (congrArg (kronMap (permLin (g2SplitEquiv Y.len Z.len).symm) LinearMap.id)
          hr))
    suffices hgen : ∀ (bXY : (g2FundPowIdx X.len × g2FundPowIdx Y.len → F) →ₗ[F]
          (g2FundPowIdx Y.len × g2FundPowIdx X.len → F))
        (bXZ : (g2FundPowIdx X.len × g2FundPowIdx Z.len → F) →ₗ[F]
          (g2FundPowIdx Z.len × g2FundPowIdx X.len → F))
        (bXYZ : (g2FundPowIdx X.len × g2FundPowIdx (Y.len + Z.len) → F) →ₗ[F]
          (g2FundPowIdx (Y.len + Z.len) × g2FundPowIdx X.len → F)),
        bXYZ = kronMap (permLin (g2SplitEquiv Y.len Z.len).symm) LinearMap.id ∘ₗ
          (assocLinInv ∘ₗ kronMap LinearMap.id bXZ ∘ₗ assocLin ∘ₗ
            kronMap bXY LinearMap.id ∘ₗ assocLinInv) ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) →
        permLin (g2CastIdx (Nat.add_assoc Y.len Z.len X.len)) ∘ₗ
          (permLin (g2SplitEquiv (Y.len + Z.len) X.len).symm ∘ₗ bXYZ ∘ₗ
            permLin (g2SplitEquiv X.len (Y.len + Z.len))) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc X.len Y.len Z.len)) =
        (permLin (g2SplitEquiv Y.len (Z.len + X.len)).symm ∘ₗ
          kronMap LinearMap.id
            (permLin (g2SplitEquiv Z.len X.len).symm ∘ₗ bXZ ∘ₗ
              permLin (g2SplitEquiv X.len Z.len)) ∘ₗ
          permLin (g2SplitEquiv Y.len (X.len + Z.len))) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc Y.len X.len Z.len)) ∘ₗ
          (permLin (g2SplitEquiv (Y.len + X.len) Z.len).symm ∘ₗ
            kronMap (permLin (g2SplitEquiv Y.len X.len).symm ∘ₗ bXY ∘ₗ
              permLin (g2SplitEquiv X.len Y.len)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (X.len + Y.len) Z.len)) from
      hgen _ _ _ hB
    intro bXY bXZ bXYZ hb
    rw [hb]
    have hsplit1 : kronMap (LinearMap.id : Module.End F (g2FundPowIdx Y.len → F))
          (permLin (F := F) (g2SplitEquiv Z.len X.len).symm ∘ₗ bXZ ∘ₗ
            permLin (g2SplitEquiv X.len Z.len)) =
        kronMap LinearMap.id (permLin (g2SplitEquiv Z.len X.len).symm) ∘ₗ
          kronMap LinearMap.id bXZ ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv X.len Z.len)) := by
      rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, LinearMap.id_comp]
    have hsplit2 : kronMap (permLin (F := F) (g2SplitEquiv Y.len X.len).symm ∘ₗ bXY ∘ₗ
            permLin (g2SplitEquiv X.len Y.len))
          (LinearMap.id : Module.End F (g2FundPowIdx Z.len → F)) =
        kronMap (permLin (g2SplitEquiv Y.len X.len).symm) LinearMap.id ∘ₗ
          kronMap bXY LinearMap.id ∘ₗ
          kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id := by
      rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, LinearMap.id_comp]
    rw [hsplit1, hsplit2]
    have hL := permLin_assoc_split_symm (F := F) Y.len Z.len X.len
    have hM : kronMap (LinearMap.id : Module.End F (g2FundPowIdx Y.len → F))
            (permLin (F := F) (g2SplitEquiv X.len Z.len)) ∘ₗ
          permLin (g2SplitEquiv Y.len (X.len + Z.len)) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc Y.len X.len Z.len)) ∘ₗ
          permLin (g2SplitEquiv (Y.len + X.len) Z.len).symm ∘ₗ
          kronMap (permLin (g2SplitEquiv Y.len X.len).symm) LinearMap.id =
        assocLin := by
      have h1 := permLin_assoc_split_symm (F := F) Y.len X.len Z.len
      calc _ = kronMap LinearMap.id (permLin (g2SplitEquiv X.len Z.len)) ∘ₗ
            permLin (g2SplitEquiv Y.len (X.len + Z.len)) ∘ₗ
            (permLin (g2CastIdx (Nat.add_assoc Y.len X.len Z.len)) ∘ₗ
              permLin (g2SplitEquiv (Y.len + X.len) Z.len).symm ∘ₗ
              kronMap (permLin (g2SplitEquiv Y.len X.len).symm) LinearMap.id) := rfl
        _ = kronMap LinearMap.id (permLin (g2SplitEquiv X.len Z.len)) ∘ₗ
            (permLin (g2SplitEquiv Y.len (X.len + Z.len)) ∘ₗ
              permLin (g2SplitEquiv Y.len (X.len + Z.len)).symm) ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv X.len Z.len).symm) ∘ₗ assocLin := by
            rw [h1]; simp only [LinearMap.comp_assoc]
        _ = assocLin := by
            rw [permLin_comp_symm, LinearMap.id_comp, ← LinearMap.comp_assoc,
              kronMap_comp, LinearMap.id_comp, permLin_comp_symm, kronMap_id, LinearMap.id_comp]
    have hEnd := (permLin_assoc_symm_split (F := F) X.len Y.len Z.len).symm
    calc _ = (permLin (g2CastIdx (Nat.add_assoc Y.len Z.len X.len)) ∘ₗ
            permLin (g2SplitEquiv (Y.len + Z.len) X.len).symm ∘ₗ
            kronMap (permLin (g2SplitEquiv Y.len Z.len).symm) LinearMap.id) ∘ₗ
          assocLinInv ∘ₗ kronMap LinearMap.id bXZ ∘ₗ assocLin ∘ₗ
          kronMap bXY LinearMap.id ∘ₗ
          (assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) ∘ₗ
            permLin (g2SplitEquiv X.len (Y.len + Z.len)) ∘ₗ
            permLin (g2CastIdx (Nat.add_assoc X.len Y.len Z.len))) := by
          simp only [LinearMap.comp_assoc]
      _ = permLin (g2SplitEquiv Y.len (Z.len + X.len)).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv Z.len X.len).symm) ∘ₗ
          (assocLin ∘ₗ assocLinInv) ∘ₗ kronMap LinearMap.id bXZ ∘ₗ assocLin ∘ₗ
          kronMap bXY LinearMap.id ∘ₗ
          kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (X.len + Y.len) Z.len) := by
          rw [hL, hEnd]; simp only [LinearMap.comp_assoc]
      _ = permLin (g2SplitEquiv Y.len (Z.len + X.len)).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv Z.len X.len).symm) ∘ₗ
          kronMap LinearMap.id bXZ ∘ₗ
          (kronMap LinearMap.id (permLin (g2SplitEquiv X.len Z.len)) ∘ₗ
            permLin (g2SplitEquiv Y.len (X.len + Z.len)) ∘ₗ
            permLin (g2CastIdx (Nat.add_assoc Y.len X.len Z.len)) ∘ₗ
            permLin (g2SplitEquiv (Y.len + X.len) Z.len).symm ∘ₗ
            kronMap (permLin (g2SplitEquiv Y.len X.len).symm) LinearMap.id) ∘ₗ
          kronMap bXY LinearMap.id ∘ₗ
          kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (X.len + Y.len) Z.len) := by
          rw [assocLin_comp_inv, LinearMap.id_comp, ← hM]
      _ = _ := by simp only [LinearMap.comp_assoc]
  hexagon_reverse X Y Z := by
    apply G2LusModHom.ext
    have hL0 := g2Braiding_tensor_left (g2FundPow v hv hv2 X.len)
      (g2FundPow v hv hv2 Y.len) (g2FundPow v hv hv2 Z.len)
    have hnat := g2Braiding_natural
      (g2SplitInvHom hv hv2 X.len Y.len) (G2ModHom.id (g2FundPow v hv hv2 Z.len))
    have hB : (g2Braiding (g2FundPow v hv hv2 (X.len + Y.len))
        (g2FundPow v hv hv2 Z.len) :
          (g2FundPowIdx (X.len + Y.len) × g2FundPowIdx Z.len → F) →ₗ[F]
            (g2FundPowIdx Z.len × g2FundPowIdx (X.len + Y.len) → F)) =
        kronMap LinearMap.id (permLin (g2SplitEquiv X.len Y.len).symm) ∘ₗ
        (assocLin ∘ₗ
          kronMap
            (g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Z.len) :
              (g2FundPowIdx X.len × g2FundPowIdx Z.len → F) →ₗ[F]
                (g2FundPowIdx Z.len × g2FundPowIdx X.len → F)) LinearMap.id ∘ₗ
          assocLinInv ∘ₗ
          kronMap LinearMap.id
            (g2Braiding (g2FundPow v hv hv2 Y.len) (g2FundPow v hv hv2 Z.len) :
              (g2FundPowIdx Y.len × g2FundPowIdx Z.len → F) →ₗ[F]
                (g2FundPowIdx Z.len × g2FundPowIdx Y.len → F)) ∘ₗ
          assocLin) ∘ₗ
        kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id := by
      refine LinearMap.ext fun x ↦ ?_
      have hkid : kronMap (permLin (F := F) (g2SplitEquiv X.len Y.len).symm)
            (LinearMap.id : Module.End F (g2FundPowIdx Z.len → F)) ∘ₗ
          kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id = LinearMap.id := by
        rw [kronMap_comp, LinearMap.id_comp, permLin_symm_comp, kronMap_id]
      have hkx := LinearMap.congr_fun hkid x
      have hn := LinearMap.congr_fun hnat
        (kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id x)
      have hl := LinearMap.congr_fun hL0
        (kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id x)
      exact (congrArg (g2Braiding (g2FundPow v hv hv2 (X.len + Y.len))
          (g2FundPow v hv hv2 Z.len)) hkx.symm).trans
        (hn.symm.trans (congrArg (kronMap LinearMap.id (permLin (g2SplitEquiv X.len Y.len).symm))
          hl))
    suffices hgen : ∀ (bXZ : (g2FundPowIdx X.len × g2FundPowIdx Z.len → F) →ₗ[F]
          (g2FundPowIdx Z.len × g2FundPowIdx X.len → F))
        (bYZ : (g2FundPowIdx Y.len × g2FundPowIdx Z.len → F) →ₗ[F]
          (g2FundPowIdx Z.len × g2FundPowIdx Y.len → F))
        (bXYZ : (g2FundPowIdx (X.len + Y.len) × g2FundPowIdx Z.len → F) →ₗ[F]
          (g2FundPowIdx Z.len × g2FundPowIdx (X.len + Y.len) → F)),
        bXYZ = kronMap LinearMap.id (permLin (g2SplitEquiv X.len Y.len).symm) ∘ₗ
          (assocLin ∘ₗ kronMap bXZ LinearMap.id ∘ₗ assocLinInv ∘ₗ
            kronMap LinearMap.id bYZ ∘ₗ assocLin) ∘ₗ
          kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id →
        permLin (g2CastIdx (Nat.add_assoc Z.len X.len Y.len).symm) ∘ₗ
          (permLin (g2SplitEquiv Z.len (X.len + Y.len)).symm ∘ₗ bXYZ ∘ₗ
            permLin (g2SplitEquiv (X.len + Y.len) Z.len)) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc X.len Y.len Z.len).symm) =
        (permLin (g2SplitEquiv (Z.len + X.len) Y.len).symm ∘ₗ
          kronMap (permLin (g2SplitEquiv Z.len X.len).symm ∘ₗ bXZ ∘ₗ
            permLin (g2SplitEquiv X.len Z.len)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (X.len + Z.len) Y.len)) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc X.len Z.len Y.len).symm) ∘ₗ
          (permLin (g2SplitEquiv X.len (Z.len + Y.len)).symm ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len).symm ∘ₗ bYZ ∘ₗ
              permLin (g2SplitEquiv Y.len Z.len)) ∘ₗ
            permLin (g2SplitEquiv X.len (Y.len + Z.len))) from
      hgen _ _ _ hB
    intro bXZ bYZ bXYZ hb
    rw [hb]
    have hsplit1 : kronMap (permLin (F := F) (g2SplitEquiv Z.len X.len).symm ∘ₗ bXZ ∘ₗ
            permLin (g2SplitEquiv X.len Z.len))
          (LinearMap.id : Module.End F (g2FundPowIdx Y.len → F)) =
        kronMap (permLin (g2SplitEquiv Z.len X.len).symm) LinearMap.id ∘ₗ
          kronMap bXZ LinearMap.id ∘ₗ
          kronMap (permLin (g2SplitEquiv X.len Z.len)) LinearMap.id := by
      rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, LinearMap.id_comp]
    have hsplit2 : kronMap (LinearMap.id : Module.End F (g2FundPowIdx X.len → F))
          (permLin (F := F) (g2SplitEquiv Z.len Y.len).symm ∘ₗ bYZ ∘ₗ
            permLin (g2SplitEquiv Y.len Z.len)) =
        kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len).symm) ∘ₗ
          kronMap LinearMap.id bYZ ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) := by
      rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, LinearMap.id_comp]
    rw [hsplit1, hsplit2]
    have hFront : permLin (F := F) (g2CastIdx (Nat.add_assoc Z.len X.len Y.len).symm) ∘ₗ
          permLin (g2SplitEquiv Z.len (X.len + Y.len)).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv X.len Y.len).symm) ∘ₗ assocLin =
        permLin (g2SplitEquiv (Z.len + X.len) Y.len).symm ∘ₗ
          kronMap (permLin (g2SplitEquiv Z.len X.len).symm) LinearMap.id := by
      have h1 := permLin_assoc_split_symm (F := F) Z.len X.len Y.len
      have hcast : permLin (F := F) (g2CastIdx (Nat.add_assoc Z.len X.len Y.len).symm) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc Z.len X.len Y.len)) = LinearMap.id := by
        rw [← permLin_trans]; convert permLin_refl (F := F)
        ext x; exact g2CastIdx_comp_symm (Nat.add_assoc Z.len X.len Y.len).symm x
      calc _ = permLin (g2CastIdx (Nat.add_assoc Z.len X.len Y.len).symm) ∘ₗ
            (permLin (g2CastIdx (Nat.add_assoc Z.len X.len Y.len)) ∘ₗ
              permLin (g2SplitEquiv (Z.len + X.len) Y.len).symm ∘ₗ
              kronMap (permLin (g2SplitEquiv Z.len X.len).symm) LinearMap.id) := by
            rw [h1]
        _ = (permLin (g2CastIdx (Nat.add_assoc Z.len X.len Y.len).symm) ∘ₗ
              permLin (g2CastIdx (Nat.add_assoc Z.len X.len Y.len))) ∘ₗ
            permLin (g2SplitEquiv (Z.len + X.len) Y.len).symm ∘ₗ
            kronMap (permLin (g2SplitEquiv Z.len X.len).symm) LinearMap.id := by
            simp only [LinearMap.comp_assoc]
        _ = _ := by rw [hcast, LinearMap.id_comp]
    have hM : kronMap (permLin (F := F) (g2SplitEquiv X.len Z.len))
            (LinearMap.id : Module.End F (g2FundPowIdx Y.len → F)) ∘ₗ
          permLin (g2SplitEquiv (X.len + Z.len) Y.len) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc X.len Z.len Y.len).symm) ∘ₗ
          permLin (g2SplitEquiv X.len (Z.len + Y.len)).symm ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len).symm) =
        assocLinInv := by
      calc _ = (kronMap (permLin (g2SplitEquiv X.len Z.len)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (X.len + Z.len) Y.len) ∘ₗ
            permLin (g2CastIdx (Nat.add_assoc X.len Z.len Y.len).symm)) ∘ₗ
            permLin (g2SplitEquiv X.len (Z.len + Y.len)).symm ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len).symm) := by
            simp only [LinearMap.comp_assoc]
        _ = (assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len)) ∘ₗ
              permLin (g2SplitEquiv X.len (Z.len + Y.len))) ∘ₗ
            permLin (g2SplitEquiv X.len (Z.len + Y.len)).symm ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len).symm) := by
            rw [permLin_split_assoc_inv]
        _ = assocLinInv ∘ₗ kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len)) ∘ₗ
            (permLin (g2SplitEquiv X.len (Z.len + Y.len)) ∘ₗ
              permLin (g2SplitEquiv X.len (Z.len + Y.len)).symm) ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len).symm) := by
            simp only [LinearMap.comp_assoc]
        _ = assocLinInv := by
            rw [permLin_comp_symm, LinearMap.id_comp, kronMap_comp,
              LinearMap.id_comp, permLin_comp_symm, kronMap_id, LinearMap.comp_id]
    have hEnd : assocLin ∘ₗ
          kronMap (permLin (F := F) (g2SplitEquiv X.len Y.len)) LinearMap.id ∘ₗ
          permLin (g2SplitEquiv (X.len + Y.len) Z.len) ∘ₗ
          permLin (g2CastIdx (Nat.add_assoc X.len Y.len Z.len).symm) =
        kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) ∘ₗ
          permLin (g2SplitEquiv X.len (Y.len + Z.len)) := by
      rw [permLin_split_assoc_inv, ← LinearMap.comp_assoc, assocLin_comp_inv, LinearMap.id_comp]
    calc _ = (permLin (g2CastIdx (Nat.add_assoc Z.len X.len Y.len).symm) ∘ₗ
            permLin (g2SplitEquiv Z.len (X.len + Y.len)).symm ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv X.len Y.len).symm) ∘ₗ assocLin) ∘ₗ
          kronMap bXZ LinearMap.id ∘ₗ assocLinInv ∘ₗ kronMap LinearMap.id bYZ ∘ₗ
          (assocLin ∘ₗ kronMap (permLin (g2SplitEquiv X.len Y.len)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (X.len + Y.len) Z.len) ∘ₗ
            permLin (g2CastIdx (Nat.add_assoc X.len Y.len Z.len).symm)) := by
          simp only [LinearMap.comp_assoc]
      _ = permLin (g2SplitEquiv (Z.len + X.len) Y.len).symm ∘ₗ
          kronMap (permLin (g2SplitEquiv Z.len X.len).symm) LinearMap.id ∘ₗ
          kronMap bXZ LinearMap.id ∘ₗ
          (kronMap (permLin (g2SplitEquiv X.len Z.len)) LinearMap.id ∘ₗ
            permLin (g2SplitEquiv (X.len + Z.len) Y.len) ∘ₗ
            permLin (g2CastIdx (Nat.add_assoc X.len Z.len Y.len).symm) ∘ₗ
            permLin (g2SplitEquiv X.len (Z.len + Y.len)).symm ∘ₗ
            kronMap LinearMap.id (permLin (g2SplitEquiv Z.len Y.len).symm)) ∘ₗ
          kronMap LinearMap.id bYZ ∘ₗ
          kronMap LinearMap.id (permLin (g2SplitEquiv Y.len Z.len)) ∘ₗ
          permLin (g2SplitEquiv X.len (Y.len + Z.len)) := by
          rw [hFront, hEnd, ← hM]; simp only [LinearMap.comp_assoc]
      _ = _ := by simp only [LinearMap.comp_assoc]

@[simp] lemma braiding_hom_toFun (X Y : G2PowCat v hv hv2) :
    ((β_ X Y).hom).toFun =
      permLin (g2SplitEquiv Y.len X.len).symm ∘ₗ
        g2Braiding (g2FundPow v hv hv2 X.len) (g2FundPow v hv hv2 Y.len) ∘ₗ
        permLin (g2SplitEquiv X.len Y.len) := rfl

end G2PowCat

end G2Quantum

end CategoryTheory
