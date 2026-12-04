module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2TiltingCat

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Root-of-Unity DVR Scaling Isomorphisms, Pieri Splitting, and Self-Duality

Establishes the discrete-valuation-ring (DVR) scaling isomorphism theorem lifting generic
isomorphisms of multiplicity-free closed-alcove projectors to explicit isomorphisms at the root
of unity $v_0 = e^{\pi i / (3(k + 4))}$ (`g2RootOfUnityUnit k`), and derives explicit Pieri
splitting and self-duality at $v_0$.

## Main declarations

- `spec_iso_of_generic_iso`: DVR scaling isomorphism theorem lifting generic isomorphisms of
  regular multiplicity-free closed-alcove projectors to explicit isomorphisms at `v₀`.
- `pSpecPieri_iso_pSpec`: explicit Pieri splitting isomorphism between `pSpecPieri` and `pSpec`
  at `v₀`.
- `g2IrredWtMult_neg`: invariance of irreducible weight multiplicities under negation.
- `pSpec_self_dual`: explicit self-duality isomorphism between `pSpec` and its right adjoint mate
  `(pSpec)ᘁ` at `v₀`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section TiltingIso

open G2PowSubmod MonoidalCategory ExactPairing

/-! ### 1. DVR Scaling Isomorphism Theorem -/

/-- **DVR Scaling Isomorphism Theorem**: if two generic idempotents `p₁, p₂` over `RatFunc ℂ` are
regular at `c = g2RootOfUnity k`, have `n₁, n₂ ≤ k + 1`, land in the closed-alcove `(C₁, C₂)`
eigenspace of `ν` with multiplicity-one highest-weight trace at `v₀`, and are generically
isomorphic (`g ∘ f = p₁`, `f ∘ g = p₂`), then their specializations `p₁₀, p₂₀` at `v₀` are
explicitly isomorphic via `G2LusModHom`s. -/
theorem spec_iso_of_generic_iso (k : ℕ) (hk : 1 ≤ k) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≤ k + 1) (hn₂ : n₂ ≤ k + 1) {ν : ℕ × ℕ} (hν : g2LenNat ν ≤ k + 1)
    (p₁ : G2LusModHom g2RatParam n₁ n₁) (p₂ : G2LusModHom g2RatParam n₂ n₂)
    (hp₁ : p₁.comp p₁ = p₁) (hp₂ : p₂.comp p₂ = p₂)
    (hM₁ : HasMatEntries (ratFuncAt (g2RootOfUnity k)) p₁.toFun)
    (hM₂ : HasMatEntries (ratFuncAt (g2RootOfUnity k)) p₂.toFun)
    (h1c1 : (g2Char1SpecHom k n₁).comp
        (p₁.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₁) =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) •
        p₁.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₁)
    (h1c2 : (g2Char2SpecHom k hk n₁).comp
        (p₁.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₁) =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) •
        p₁.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₁)
    (h2c1 : (g2Char1SpecHom k n₂).comp
        (p₂.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₂) =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) •
        p₂.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₂)
    (h2c2 : (g2Char2SpecHom k hk n₂).comp
        (p₂.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₂) =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) •
        p₂.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₂)
    (htr₁ : LinearMap.trace ℂ (g2FundPowIdx n₁ → ℂ)
      (g2WtProj n₁ ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ
        (p₁.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₁).toFun) = 1)
    (htr₂ : LinearMap.trace ℂ (g2FundPowIdx n₂ → ℂ)
      (g2WtProj n₂ ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ
        (p₂.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
          (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₂).toFun) = 1)
    (f : G2LusModHom g2RatParam n₁ n₂) (g : G2LusModHom g2RatParam n₂ n₁)
    (hgf : g.comp f = p₁) (hfg : f.comp g = p₂) :
    let p₁₀ := p₁.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
      (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₁
    let p₂₀ := p₂.mapMat (evalAt (g2RootOfUnity k)) (mem_ratFuncAt_X (g2RootOfUnity k))
      (mem_ratFuncAt_g2RatParam_inv k) (evalAt_g2RatParam_eq k) hM₂
    ∃ (f₀ : G2LusModHom (g2RootOfUnityUnit k) n₁ n₂)
      (g₀ : G2LusModHom (g2RootOfUnityUnit k) n₂ n₁),
      p₂₀.comp f₀ = f₀ ∧ f₀.comp p₁₀ = f₀ ∧
      p₁₀.comp g₀ = g₀ ∧ g₀.comp p₂₀ = g₀ ∧
      g₀.comp f₀ = p₁₀ ∧ f₀.comp g₀ = p₂₀ := by
  let c := g2RootOfUnity k
  let φ := evalAt c
  let hv := mem_ratFuncAt_X c
  let hvi := mem_ratFuncAt_g2RatParam_inv k
  let hφ := evalAt_g2RatParam_eq k
  let p₁₀ := p₁.mapMat φ hv hvi hφ hM₁
  let p₂₀ := p₂.mapMat φ hv hvi hφ hM₂
  have hp₁₀ : p₁₀.comp p₁₀ = p₁₀ := by
    rw [← lusModHom_mapMat_comp φ hv hvi hφ p₁ p₁ hM₁ hM₁]
    apply G2LusModHom.ext
    exact mapMat_congr φ (hM₁.comp hM₁) hM₁ (congrArg G2LusModHom.toFun hp₁)
  have hp₂₀ : p₂₀.comp p₂₀ = p₂₀ := by
    rw [← lusModHom_mapMat_comp φ hv hvi hφ p₂ p₂ hM₂ hM₂]
    apply G2LusModHom.ext
    exact mapMat_congr φ (hM₂.comp hM₂) hM₂ (congrArg G2LusModHom.toFun hp₂)
  have hp₁₀_ne : p₁₀ ≠ 0 := by
    intro h0
    change LinearMap.trace ℂ _ (g2WtProj n₁ _ ∘ₗ p₁₀.toFun) = 1 at htr₁
    rw [h0] at htr₁
    change LinearMap.trace ℂ _ (g2WtProj n₁ _ ∘ₗ 0) = 1 at htr₁
    rw [LinearMap.comp_zero, map_zero] at htr₁
    exact zero_ne_one htr₁
  have hp₂₀_ne : p₂₀ ≠ 0 := by
    intro h0
    change LinearMap.trace ℂ _ (g2WtProj n₂ _ ∘ₗ p₂₀.toFun) = 1 at htr₂
    rw [h0] at htr₂
    change LinearMap.trace ℂ _ (g2WtProj n₂ _ ∘ₗ 0) = 1 at htr₂
    rw [LinearMap.comp_zero, map_zero] at htr₂
    exact zero_ne_one htr₂
  let f₁ : G2LusModHom g2RatParam n₁ n₂ := p₂.comp (f.comp p₁)
  let g₁ : G2LusModHom g2RatParam n₂ n₁ := p₁.comp (g.comp p₂)
  have hf₁_l : p₂.comp f₁ = f₁ := by
    dsimp only [f₁]; rw [← G2LusModHom.comp_assoc, hp₂]
  have hf₁_r : f₁.comp p₁ = f₁ := by
    dsimp only [f₁]; rw [G2LusModHom.comp_assoc, G2LusModHom.comp_assoc, hp₁]
  have hg₁_l : p₁.comp g₁ = g₁ := by
    dsimp only [g₁]; rw [← G2LusModHom.comp_assoc, hp₁]
  have hg₁_r : g₁.comp p₂ = g₁ := by
    dsimp only [g₁]; rw [G2LusModHom.comp_assoc, G2LusModHom.comp_assoc, hp₂]
  have hgf₁ : g₁.comp f₁ = p₁ := by
    calc g₁.comp f₁
        = p₁.comp (g.comp ((p₂.comp p₂).comp (f.comp p₁))) := by
            simp only [f₁, g₁, G2LusModHom.comp_assoc]
      _ = p₁.comp (g.comp (p₂.comp (f.comp p₁))) := by rw [hp₂]
      _ = p₁.comp (g.comp ((f.comp g).comp (f.comp p₁))) := by rw [← hfg]
      _ = p₁.comp ((g.comp f).comp ((g.comp f).comp p₁)) := by
            simp only [G2LusModHom.comp_assoc]
      _ = p₁.comp (p₁.comp (p₁.comp p₁)) := by rw [hgf]
      _ = p₁ := by rw [hp₁, hp₁, hp₁]
  have hfg₁ : f₁.comp g₁ = p₂ := by
    calc f₁.comp g₁
        = p₂.comp (f.comp ((p₁.comp p₁).comp (g.comp p₂))) := by
            simp only [f₁, g₁, G2LusModHom.comp_assoc]
      _ = p₂.comp (f.comp (p₁.comp (g.comp p₂))) := by rw [hp₁]
      _ = p₂.comp (f.comp ((g.comp f).comp (g.comp p₂))) := by rw [← hgf]
      _ = p₂.comp ((f.comp g).comp ((f.comp g).comp p₂)) := by
            simp only [G2LusModHom.comp_assoc]
      _ = p₂.comp (p₂.comp (p₂.comp p₂)) := by rw [hfg]
      _ = p₂ := by rw [hp₂, hp₂, hp₂]
  have hf₁_ne : f₁.toFun ≠ 0 := by
    intro h0
    have hp10 : p₁ = 0 := by
      rw [← hgf₁]; apply G2LusModHom.ext
      rw [G2LusModHom.comp_toFun, h0, LinearMap.comp_zero]; rfl
    apply hp₁₀_ne
    have hz := lusModHom_mapMat_zero φ hv hvi hφ n₁ n₁
    rw [← hz]; apply G2LusModHom.ext
    exact mapMat_congr φ hM₁ (hasMatEntries_zero _) (congrArg G2LusModHom.toFun hp10)
  have hg₁_ne : g₁.toFun ≠ 0 := by
    intro h0
    have hp20 : p₂ = 0 := by
      rw [← hfg₁]; apply G2LusModHom.ext
      rw [G2LusModHom.comp_toFun, h0, LinearMap.comp_zero]; rfl
    apply hp₂₀_ne
    have hz := lusModHom_mapMat_zero φ hv hvi hφ n₂ n₂
    rw [← hz]; apply G2LusModHom.ext
    exact mapMat_congr φ hM₂ (hasMatEntries_zero _) (congrArg G2LusModHom.toFun hp20)
  obtain ⟨a, hfM, hf0_ne⟩ := exists_scale_hasMatEntries_ne_zero c hf₁_ne
  obtain ⟨b, hgM, hg0_ne⟩ := exists_scale_hasMatEntries_ne_zero c hg₁_ne
  let fa : G2LusModHom g2RatParam n₁ n₂ := piRat c ^ a • f₁
  let gb : G2LusModHom g2RatParam n₂ n₁ := piRat c ^ b • g₁
  have hfaM : HasMatEntries (ratFuncAt c) fa.toFun := hfM
  have hgbM : HasMatEntries (ratFuncAt c) gb.toFun := hgM
  let f₀ : G2LusModHom (g2RootOfUnityUnit k) n₁ n₂ := fa.mapMat φ hv hvi hφ hfaM
  let g₀ : G2LusModHom (g2RootOfUnityUnit k) n₂ n₁ := gb.mapMat φ hv hvi hφ hgbM
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ hf0_ne (congrArg G2LusModHom.toFun h)
  have hg₀_ne : g₀ ≠ 0 := fun h ↦ hg0_ne (congrArg G2LusModHom.toFun h)
  have hf₀_l : p₂₀.comp f₀ = f₀ := by
    rw [← lusModHom_mapMat_comp φ hv hvi hφ p₂ fa hM₂ hfaM]
    apply G2LusModHom.ext
    exact mapMat_congr φ (hM₂.comp hfaM) hfaM (by
      change p₂.toFun ∘ₗ (piRat c ^ a • f₁.toFun) = piRat c ^ a • f₁.toFun
      rw [LinearMap.comp_smul, ← G2LusModHom.comp_toFun, hf₁_l])
  have hf₀_r : f₀.comp p₁₀ = f₀ := by
    rw [← lusModHom_mapMat_comp φ hv hvi hφ fa p₁ hfaM hM₁]
    apply G2LusModHom.ext
    exact mapMat_congr φ (hfaM.comp hM₁) hfaM (by
      change (piRat c ^ a • f₁.toFun) ∘ₗ p₁.toFun = piRat c ^ a • f₁.toFun
      rw [LinearMap.smul_comp, ← G2LusModHom.comp_toFun, hf₁_r])
  have hg₀_l : p₁₀.comp g₀ = g₀ := by
    rw [← lusModHom_mapMat_comp φ hv hvi hφ p₁ gb hM₁ hgbM]
    apply G2LusModHom.ext
    exact mapMat_congr φ (hM₁.comp hgbM) hgbM (by
      change p₁.toFun ∘ₗ (piRat c ^ b • g₁.toFun) = piRat c ^ b • g₁.toFun
      rw [LinearMap.comp_smul, ← G2LusModHom.comp_toFun, hg₁_l])
  have hg₀_r : g₀.comp p₂₀ = g₀ := by
    rw [← lusModHom_mapMat_comp φ hv hvi hφ gb p₂ hgbM hM₂]
    apply G2LusModHom.ext
    exact mapMat_congr φ (hgbM.comp hM₂) hgbM (by
      change (piRat c ^ b • g₁.toFun) ∘ₗ p₂.toFun = piRat c ^ b • g₁.toFun
      rw [LinearMap.smul_comp, ← G2LusModHom.comp_toFun, hg₁_r])
  have hgf_sc : gb.comp fa = piRat c ^ (a + b) • p₁ := by
    apply G2LusModHom.ext
    change (piRat c ^ b • g₁.toFun) ∘ₗ (piRat c ^ a • f₁.toFun) = piRat c ^ (a + b) • p₁.toFun
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← zpow_add₀ (piRat_ne_zero c),
      add_comm b a, ← G2LusModHom.comp_toFun, hgf₁]
  have hfg_sc : fa.comp gb = piRat c ^ (a + b) • p₂ := by
    apply G2LusModHom.ext
    change (piRat c ^ a • f₁.toFun) ∘ₗ (piRat c ^ b • g₁.toFun) = piRat c ^ (a + b) • p₂.toFun
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← zpow_add₀ (piRat_ne_zero c),
      ← G2LusModHom.comp_toFun, hfg₁]
  have hprod_mem : HasMatEntries (ratFuncAt c) (piRat c ^ (a + b) • p₁.toFun) := by
    have hcomp := hgbM.comp hfaM
    rwa [← G2LusModHom.comp_toFun, hgf_sc] at hcomp
  have hab_nonneg : 0 ≤ a + b := by
    obtain ⟨r, s, hrs⟩ : ∃ r s, p₁₀.toFun (Pi.single r 1) s ≠ 0 := by
      by_contra hall; push Not at hall
      exact hp₁₀_ne (G2LusModHom.ext (linMap_ext_single fun r s ↦ hall r s))
    have hev_ne : φ ⟨p₁.toFun (Pi.single r 1) s, hM₁ r s⟩ ≠ 0 := by
      rw [← mapMat_single φ p₁.toFun hM₁ r s]; exact hrs
    have hmem_rs := hprod_mem r s
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hmem_rs
    exact zpow_mul_mem_ratFuncAt_imp_nonneg c (hM₁ r s) hev_ne hmem_rs
  have hab_eq : a + b = 0 := by
    by_contra hne0
    have hab_pos : 0 < a + b := lt_of_le_of_ne hab_nonneg (Ne.symm hne0)
    have hpiM : piRat c ^ (a + b) ∈ ratFuncAt c := mem_ratFuncAt_piRat_zpow c hab_nonneg
    have hgf₀_zero : g₀.comp f₀ = 0 := by
      rw [← lusModHom_mapMat_comp φ hv hvi hφ gb fa hgbM hfaM]
      have hsm := lusModHom_mapMat_smul φ hv hvi hφ hpiM p₁ hM₁
      rw [evalAt_piRat_zpow_pos c hab_pos, zero_smul] at hsm
      rw [← hsm]
      apply G2LusModHom.ext
      exact mapMat_congr φ (hgbM.comp hfaM) (hM₁.smul hpiM) (congrArg G2LusModHom.toFun hgf_sc)
    obtain ⟨x₁, hx₁_mem, _, hspan₁⟩ := idemp_wtProj_finrank_one hp₁₀ htr₁
    obtain ⟨x₂, _, _, hspan₂⟩ := idemp_wtProj_finrank_one hp₂₀ htr₂
    have hf₀_nz_wt : g2WtProj n₂ ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ f₀.toFun ≠ 0 := by
      intro hz
      have hc1_f : (g2Char1SpecHom k n₂).comp f₀ =
          g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • f₀ := by
        rw [← hf₀_l, ← G2LusModHom.comp_assoc, h2c1]; rfl
      have hc2_f : (g2Char2SpecHom k hk n₂).comp f₀ =
          g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • f₀ := by
        rw [← hf₀_l, ← G2LusModHom.comp_assoc, h2c2]; rfl
      exact hf₀_ne (lusModHom_eq_zero_of_wtProj_zero k hk hn₂ hν f₀ hc1_f hc2_f hz)
    have hg₀_nz_wt : g2WtProj n₁ ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ g₀.toFun ≠ 0 := by
      intro hz
      have hc1_g : (g2Char1SpecHom k n₁).comp g₀ =
          g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • g₀ := by
        rw [← hg₀_l, ← G2LusModHom.comp_assoc, h1c1]; rfl
      have hc2_g : (g2Char2SpecHom k hk n₁).comp g₀ =
          g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • g₀ := by
        rw [← hg₀_l, ← G2LusModHom.comp_assoc, h1c2]; rfl
      exact hg₀_ne (lusModHom_eq_zero_of_wtProj_zero k hk hn₁ hν g₀ hc1_g hc2_g hz)
    have hfx1_ne : f₀.toFun x₁ ≠ 0 := by
      intro hf0x
      apply hf₀_nz_wt
      refine LinearMap.ext fun u ↦ ?_
      have hmem : g2WtProj n₁ ((ν.1 : ℤ), (ν.2 : ℤ)) (p₁₀.toFun u) ∈
          LinearMap.range (g2WtProj n₁ ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ p₁₀.toFun) := ⟨u, rfl⟩
      rw [hspan₁, Submodule.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      have hcomm := congrArg (fun L ↦ L (p₁₀.toFun u)) (f₀.map_wtProj ((ν.1 : ℤ), (ν.2 : ℤ)))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
      have hr' := congrArg (fun h ↦ h.toFun u) hf₀_r
      rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hr'
      change g2WtProj n₂ _ (f₀.toFun u) = 0
      rw [← hr', ← hcomm, ← ht, map_smul, hf0x, smul_zero]
    have hgx2_ne : g₀.toFun x₂ ≠ 0 := by
      intro hg0x
      apply hg₀_nz_wt
      refine LinearMap.ext fun u ↦ ?_
      have hmem : g2WtProj n₂ ((ν.1 : ℤ), (ν.2 : ℤ)) (p₂₀.toFun u) ∈
          LinearMap.range (g2WtProj n₂ ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ p₂₀.toFun) := ⟨u, rfl⟩
      rw [hspan₂, Submodule.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      have hcomm := congrArg (fun L ↦ L (p₂₀.toFun u)) (g₀.map_wtProj ((ν.1 : ℤ), (ν.2 : ℤ)))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
      have hr' := congrArg (fun h ↦ h.toFun u) hg₀_r
      rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hr'
      change g2WtProj n₁ _ (g₀.toFun u) = 0
      rw [← hr', ← hcomm, ← ht, map_smul, hg0x, smul_zero]
    have hfx1_mem : f₀.toFun x₁ ∈
        LinearMap.range (g2WtProj n₂ ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ p₂₀.toFun) := by
      obtain ⟨z, rfl⟩ := hx₁_mem
      refine ⟨f₀.toFun z, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      have h1 := congrArg (fun L ↦ L (p₁₀.toFun z)) (f₀.map_wtProj ((ν.1 : ℤ), (ν.2 : ℤ)))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
      have h2 := congrArg (fun h ↦ h.toFun z) hf₀_r
      have h3 := congrArg (fun h ↦ h.toFun z) hf₀_l
      rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at h2 h3
      rw [h3, ← h2, ← h1]
    rw [hspan₂, Submodule.mem_span_singleton] at hfx1_mem
    obtain ⟨α, hα⟩ := hfx1_mem
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hα; exact hfx1_ne hα.symm
    have hgf_x1 : g₀.toFun (f₀.toFun x₁) = 0 := by
      have := congrArg (fun h ↦ h.toFun x₁) hgf₀_zero
      exact this
    rw [← hα, map_smul] at hgf_x1
    have hgx2_z : g₀.toFun x₂ = 0 := (smul_eq_zero.mp hgf_x1).resolve_left hα_ne
    exact hgx2_ne hgx2_z
  have hgf₀ : g₀.comp f₀ = p₁₀ := by
    rw [← lusModHom_mapMat_comp φ hv hvi hφ gb fa hgbM hfaM]
    apply G2LusModHom.ext
    rw [hab_eq, zpow_zero, one_smul] at hgf_sc
    exact mapMat_congr φ (hgbM.comp hfaM) hM₁ (congrArg G2LusModHom.toFun hgf_sc)
  have hfg₀ : f₀.comp g₀ = p₂₀ := by
    rw [← lusModHom_mapMat_comp φ hv hvi hφ fa gb hfaM hgbM]
    apply G2LusModHom.ext
    rw [hab_eq, zpow_zero, one_smul] at hfg_sc
    exact mapMat_congr φ (hfaM.comp hgbM) hM₂ (congrArg G2LusModHom.toFun hfg_sc)
  exact ⟨f₀, g₀, hf₀_l, hf₀_r, hg₀_l, hg₀_r, hgf₀, hfg₀⟩

/-! ### 2. Explicit Pieri Splitting at `v₀` -/

/-- **Root-of-Unity Pieri Splitting**: for `g2LenNat μ ≤ k` and `ν ∈ g2PieriWeights μ`, the
specialized Pieri summand `pSpecPieri k hk μ hμ ν hν` is isomorphic to `pSpec k hk ν _` via
explicit `G2LusModHom`s. -/
theorem pSpecPieri_iso_pSpec (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k)
    (ν : ℕ × ℕ) (hν : ν ∈ g2PieriWeights μ) :
    have hν_len : g2LenNat ν ≤ k + 1 :=
      le_trans (g2LenNat_le_of_mem_pieri hν) (by omega)
    ∃ (f₀ : G2LusModHom (g2RootOfUnityUnit k) (g2LenNat μ + 1) (g2LenNat ν))
      (g₀ : G2LusModHom (g2RootOfUnityUnit k) (g2LenNat ν) (g2LenNat μ + 1)),
      (pSpec k hk ν hν_len).comp f₀ = f₀ ∧
      f₀.comp (pSpecPieri k hk μ hμ ν hν) = f₀ ∧
      (pSpecPieri k hk μ hμ ν hν).comp g₀ = g₀ ∧
      g₀.comp (pSpec k hk ν hν_len) = g₀ ∧
      g₀.comp f₀ = pSpecPieri k hk μ hμ ν hν ∧
      f₀.comp g₀ = pSpec k hk ν hν_len := by
  have hν_len : g2LenNat ν ≤ k + 1 :=
    le_trans (g2LenNat_le_of_mem_pieri hν) (by omega)
  obtain ⟨f, g, _, _, hgf, hfg⟩ := isHWIrred_iso
    (submodTensorV_isotypic_irred_of_mem (g2IrredSubmod_isHWIrred μ) hν)
    (g2IrredSubmod_isHWIrred ν)
  exact spec_iso_of_generic_iso k hk (by omega) hν_len hν_len
    ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj
    (g2IrredSubmod ν).proj
    ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj_comp_proj
    (g2IrredSubmod ν).proj_comp_proj
    (submodTensorV_isotypic_hasMatEntries k hk μ hμ hν)
    (g2IrredSubmod_hasMatEntries k hk ν hν_len)
    (pSpecPieri_char1 k hk μ hμ ν hν) (pSpecPieri_char2 k hk μ hμ ν hν)
    (pSpec_char1 k hk ν hν_len) (pSpec_char2 k hk ν hν_len)
    (trace_wtProj_pSpecPieri k hk μ hμ ν hν) (trace_wtProj_pSpec k hk ν hν_len)
    f g hgf hfg

/-! ### 3. Generic and Specialized Self-Duality of `pSpec` -/

/-- The weight multiplicity of any `g2IrredSubmod γ` is invariant under negation `w ↦ -w` (since
`-1` lies in the $\mathfrak{g}_2$ Weyl group as `(s_0 s_1)^3`). -/
lemma g2IrredWtMult_neg (γ : ℕ × ℕ) (w : ℤ × ℤ) :
    g2IrredWtMult γ (-w) = g2IrredWtMult γ w := by
  have hc := g2SimpleRefl_coxeter_cube w
  rw [← hc]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [g2IrredWtMult_simpleRefl, g2IrredWtMult_simpleRefl, g2IrredWtMult_simpleRefl,
    g2IrredWtMult_simpleRefl, g2IrredWtMult_simpleRefl, g2IrredWtMult_simpleRefl]

private lemma g2IrredSubmod_mate_isHWIrred (ν : ℕ × ℕ) :
    let L := g2LenNat ν
    let p : (⟨L⟩ : G2PowCat g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero) ⟶ ⟨L⟩ :=
      (g2IrredSubmod ν).proj
    let q : G2LusModHom g2RatParam L L := rightAdjointMate p
    ∃ (Q : G2PowSubmod L),
      Q.toSubmodule = LinearMap.range q.toFun ∧ IsHWIrred L ν Q := by
  let L := g2LenNat ν
  let U := g2IrredSubmod ν
  let p := U.proj
  let p' : (⟨L⟩ : G2PowCat g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero) ⟶ ⟨L⟩ := p
  let q : G2LusModHom g2RatParam L L := rightAdjointMate p'
  have hq_toFun : q.toFun = powMate g2RatParam p.toFun :=
    G2PowCat.rightAdjointMate_toFun p'
  have hq_idemp : q.comp q = q := by
    change p'ᘁ ≫ p'ᘁ = p'ᘁ
    rw [← comp_rightAdjointMate]
    exact congrArg rightAdjointMate U.proj_comp_proj
  let Q : G2PowSubmod L :=
    { toSubmodule := LinearMap.range q.toFun
      wt_mem := fun μ _ ⟨z, hz⟩ ↦ ⟨g2WtProj L μ z, by
        rw [← hz]; exact congrArg (fun M ↦ M z) (q.map_wtProj μ)⟩
      actE_mem := fun i _ ⟨z, hz⟩ ↦ ⟨g2PowActE g2RatParam L i z, by
        rw [← hz, ← divPowE_one]
        exact congrArg (fun M ↦ M z) (q.map_divPowE i 1)⟩
      actF_mem := fun i _ ⟨z, hz⟩ ↦ ⟨g2PowActF g2RatParam L i z, by
        rw [← hz, ← divPowF_one]
        exact congrArg (fun M ↦ M z) (q.map_divPowF i 1)⟩ }
  have hq_diag : ∀ a : g2FundPowIdx L,
      q.toFun (Pi.single a 1) a = p.toFun (Pi.single (revPow L a) 1) (revPow L a) := fun a ↦ by
    rw [hq_toFun, powMate_single,
      evPowCoeff_mul_coevPowCoeff_rev g2RatParam_sq_add_one_ne_zero a, one_mul]
  have hq_wt_tr : ∀ w : ℤ × ℤ,
      LinearMap.trace (RatFunc ℂ) (g2FundPowIdx L → RatFunc ℂ)
        (g2WtProj L w ∘ₗ q.toFun) = (g2IrredWtMult ν w : RatFunc ℂ) := fun w ↦ by
    rw [linearMap_trace_eq_sum_single]
    have hsum1 : (∑ a : g2FundPowIdx L, (g2WtProj L w ∘ₗ q.toFun) (Pi.single a 1) a) =
        ∑ a : g2FundPowIdx L,
          if g2PowWt a = w then p.toFun (Pi.single (revPow L a) 1) (revPow L a) else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [LinearMap.comp_apply, g2WtProj_apply, hq_diag a]
    rw [hsum1]
    have hsum2 : (∑ a : g2FundPowIdx L,
        if g2PowWt a = w then p.toFun (Pi.single (revPow L a) 1) (revPow L a) else 0) =
        ∑ b : g2FundPowIdx L,
          if g2PowWt b = -w then p.toFun (Pi.single b 1) b else 0 := by
      refine Fintype.sum_equiv (revPow L) _ _ fun a ↦ ?_
      have hiff : g2PowWt a = w ↔ g2PowWt (revPow L a) = -w := by
        rw [g2PowWt_revPow]; exact neg_inj.symm
      simp only [hiff]
    rw [hsum2, sum_proj_diag_wt_eq_wtMult, g2IrredWtMult_neg]
  have hq_wt_rk : ∀ w : ℤ × ℤ,
      Module.finrank (RatFunc ℂ) (LinearMap.range (g2WtProj L w ∘ₗ q.toFun)) =
        g2IrredWtMult ν w := fun w ↦ by
    have hidemp : IsIdempotentElem (g2WtProj (F := RatFunc ℂ) L w ∘ₗ q.toFun) := by
      refine LinearMap.ext fun y ↦ ?_
      change g2WtProj L w (q.toFun (g2WtProj L w (q.toFun y))) = g2WtProj L w (q.toFun y)
      have hcomm : q.toFun (g2WtProj L w (q.toFun y)) = g2WtProj L w (q.toFun (q.toFun y)) :=
        congrArg (fun M ↦ M (q.toFun y)) (q.map_wtProj w)
      have hqq : q.toFun (q.toFun y) = q.toFun y := congrArg (fun h ↦ h.toFun y) hq_idemp
      rw [hcomm, hqq]
      funext p; simp only [g2WtProj_apply]; split_ifs <;> rfl
    have htr := (LinearMap.IsIdempotentElem.isProj_range _ hidemp).trace
    rw [hq_wt_tr w] at htr
    exact Nat.cast_injective htr.symm
  have hQ_rk : Module.finrank (RatFunc ℂ) Q.toSubmodule =
      Module.finrank (RatFunc ℂ) U.toSubmodule := by
    have hq_isId : IsIdempotentElem q.toFun := congrArg G2LusModHom.toFun hq_idemp
    have hp_isId : IsIdempotentElem p.toFun := congrArg G2LusModHom.toFun U.proj_comp_proj
    have hq_tr := (LinearMap.IsIdempotentElem.isProj_range q.toFun hq_isId).trace
    have hp_tr := (LinearMap.IsIdempotentElem.isProj_range p.toFun hp_isId).trace
    have hU_range : LinearMap.range p.toFun = U.toSubmodule := by
      refine le_antisymm ?_ fun u hu ↦ ⟨u, U.proj_apply_mem hu⟩
      rintro y ⟨z, rfl⟩; exact U.proj_mem z
    rw [hU_range] at hp_tr
    have htr_eq : LinearMap.trace (RatFunc ℂ) (g2FundPowIdx L → RatFunc ℂ) q.toFun =
        LinearMap.trace (RatFunc ℂ) (g2FundPowIdx L → RatFunc ℂ) p.toFun := by
      rw [linearMap_trace_eq_sum_single, linearMap_trace_eq_sum_single]
      simp_rw [hq_diag]
      exact Fintype.sum_equiv (revPow L) _ _ fun _ ↦ rfl
    rw [htr_eq, hp_tr] at hq_tr
    exact (Nat.cast_injective hq_tr).symm
  have hν_rk : Module.finrank (RatFunc ℂ)
      (LinearMap.range (g2WtProj L ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ q.toFun)) = 1 := by
    rw [hq_wt_rk, g2IrredWtMult_self]
  have hnbot : LinearMap.range (g2WtProj L ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ q.toFun) ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hν_rk; omega
  obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnbot
  obtain ⟨z, rfl⟩ := hx_mem
  let x' := (g2WtProj L ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ q.toFun) z
  have hxQ : x' ∈ Q.toSubmodule := by
    refine ⟨g2WtProj L ((ν.1 : ℤ), (ν.2 : ℤ)) z, ?_⟩
    exact congrArg (fun M ↦ M z) (q.map_wtProj ((ν.1 : ℤ), (ν.2 : ℤ)))
  have hx_wt : ∀ a, x' a ≠ 0 → g2PowWt a = ((ν.1 : ℤ), (ν.2 : ℤ)) := by
    intro a ha
    simp only [x', LinearMap.comp_apply, g2WtProj_apply] at ha
    by_contra hne; simp only [hne, ↓reduceIte] at ha; exact ha rfl
  have hx_sing : IsPowSing L ((ν.1 : ℤ), (ν.2 : ℤ)) x' := by
    refine ⟨hx_wt, fun i ↦ ?_⟩
    have hEx_wt : ∀ a, g2PowActE g2RatParam L i x' a ≠ 0 →
        g2PowWt a = ((ν.1 : ℤ), (ν.2 : ℤ)) + g2SimpleRoot i := by
      intro a ha
      have hexp : x' = ∑ b : g2FundPowIdx L, x' b • Pi.single b 1 := by
        funext b; simp [Pi.single_apply]
      rw [hexp, map_sum, Finset.sum_apply] at ha
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
      have h1 := divPowE_wt g2RatParam i L 1 a b
        (by simpa [divPowE_one] using right_ne_zero_of_mul hb)
      rw [Nat.cast_one, one_smul, hx_wt b (left_ne_zero_of_mul hb)] at h1
      exact h1
    have hzero_mult : g2IrredWtMult ν (((ν.1 : ℤ), (ν.2 : ℤ)) + g2SimpleRoot i) = 0 := by
      by_contra hne
      have hle := (g2IrredWtMult_height_le hne).1
      rw [g2Height_add] at hle
      have hpos : 0 < g2Height (g2SimpleRoot i) := by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, g2SimpleRoot_zero, g2SimpleRoot_one,
            g2Height_eq] <;> norm_num
      omega
    have hbot : LinearMap.range
        (g2WtProj L (((ν.1 : ℤ), (ν.2 : ℤ)) + g2SimpleRoot i) ∘ₗ q.toFun) = ⊥ := by
      rw [← Submodule.finrank_eq_zero, hq_wt_rk, hzero_mult]
    have hEx_mem : g2PowActE g2RatParam L i x' ∈ LinearMap.range
        (g2WtProj L (((ν.1 : ℤ), (ν.2 : ℤ)) + g2SimpleRoot i) ∘ₗ q.toFun) := by
      obtain ⟨w, hw⟩ := Q.actE_mem i hxQ
      refine ⟨w, ?_⟩
      rw [LinearMap.comp_apply, hw]
      funext a; rw [g2WtProj_apply]
      by_cases ha : g2PowActE g2RatParam L i x' a = 0
      · simp [ha]
      · rw [hEx_wt a ha]; simp
    rw [hbot, Submodule.mem_bot] at hEx_mem
    exact hEx_mem
  obtain ⟨Ls, hLs_mem, _, hLs_sum⟩ := exists_orth_decomp_irred Q
  have hsum_x : (Ls.map fun r ↦ r.2.proj.toFun x').sum = x' := by
    have h1 := congrArg (fun h ↦ h.toFun x') hLs_sum
    rw [Q.proj_apply_mem hxQ] at h1
    have heval : ∀ (l : List (G2LusModHom g2RatParam L L)),
        l.sum.toFun x' = (l.map fun h ↦ h.toFun x').sum := by
      intro l; induction l with
      | nil => rfl
      | cons h t ih => simp [ih]
    rw [heval, List.map_map] at h1
    exact h1.symm
  obtain ⟨r, hr_mem, hr_ne⟩ : ∃ r ∈ Ls, r.2.proj.toFun x' ≠ 0 := by
    by_contra hall; push Not at hall
    have hz : (Ls.map fun r ↦ r.2.proj.toFun x').sum = 0 :=
      List.sum_eq_zero fun y hy ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy; exact hall r hr
    exact hx0 (hsum_x.symm.trans hz)
  have hr_sing : IsPowSing L ((ν.1 : ℤ), (ν.2 : ℤ)) (r.2.proj.toFun x') := by
    refine ⟨fun a ha ↦ ?_, fun i ↦ ?_⟩
    · have hexp : x' = ∑ b : g2FundPowIdx L, x' b • Pi.single b 1 := by
        funext b; simp [Pi.single_apply]
      rw [hexp, map_sum, Finset.sum_apply] at ha
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
      rw [r.2.proj.map_wt b a (right_ne_zero_of_mul hb), hx_wt b (left_ne_zero_of_mul hb)]
    · have hcomm := congrArg (fun M ↦ M x') (r.2.proj.map_divPowE i 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
      rw [← divPowE_one, ← hcomm, divPowE_one, hx_sing.2 i, map_zero]
  have hwt_eq : ((ν.1 : ℤ), (ν.2 : ℤ)) = ((r.1.1 : ℤ), (r.1.2 : ℤ)) :=
    isHWIrred_sing_wt (hLs_mem r hr_mem).1 (r.2.proj_mem x') hr_ne hr_sing
  have hr_ν : r.1 = ν := by
    have h1 := congrArg _root_.Prod.fst hwt_eq
    have h2 := congrArg _root_.Prod.snd hwt_eq
    exact Prod.ext (by omega) (by omega)
  have hr_irred : IsHWIrred L ν r.2 := hr_ν ▸ (hLs_mem r hr_mem).1
  obtain ⟨f, g, hfU, hgV, hgf, hfg⟩ := isHWIrred_iso hr_irred (g2IrredSubmod_isHWIrred ν)
  have hr_rk : Module.finrank (RatFunc ℂ) r.2.toSubmodule =
      Module.finrank (RatFunc ℂ) U.toSubmodule := by
    let e : r.2.toSubmodule ≃ₗ[RatFunc ℂ] U.toSubmodule :=
      { toFun := fun u ↦ ⟨f.toFun u.1, hfU u.1 u.2⟩
        invFun := fun v ↦ ⟨g.toFun v.1, hgV v.1 v.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add f.toFun _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul f.toFun _ _)
        left_inv := fun u ↦ Subtype.ext (by
          change (g.comp f).toFun u.1 = u.1; rw [hgf]; exact r.2.proj_apply_mem u.2)
        right_inv := fun v ↦ Subtype.ext (by
          change (f.comp g).toFun v.1 = v.1; rw [hfg]; exact U.proj_apply_mem v.2) }
    exact e.finrank_eq
  have hQ_eq : r.2 = Q :=
    G2PowSubmod.ext (Submodule.eq_of_le_of_finrank_eq (hLs_mem r hr_mem).2 (hr_rk.trans hQ_rk.symm))
  exact ⟨Q, rfl, hQ_eq ▸ hr_irred⟩

private lemma char1_comp_of_mem_isHWIrred {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) {q : G2LusModHom g2RatParam n n}
    (hq : ∀ y, q.toFun y ∈ U.toSubmodule) :
    (g2Char1PowHom n).comp q =
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • q := by
  apply G2LusModHom.ext; refine LinearMap.ext fun y ↦ ?_
  rw [G2LusModHom.comp_toFun, LinearMap.comp_apply]
  exact isHWIrred_char1 hU (hq y)

private lemma char2_comp_of_mem_isHWIrred {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) {q : G2LusModHom g2RatParam n n}
    (hq : ∀ y, q.toFun y ∈ U.toSubmodule) :
    (g2Char2PowHom n).comp q =
      g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • q := by
  apply G2LusModHom.ext; refine LinearMap.ext fun y ↦ ?_
  rw [G2LusModHom.comp_toFun, LinearMap.comp_apply]
  exact isHWIrred_char2 hU (hq y)

/-- **Root-of-Unity Self-Duality**: for every weight `ν` in the closed alcove `g2LenNat ν ≤ k + 1`,
`pSpec k hk ν hν` is isomorphic in `G2PowCat` to its right adjoint mate `(pSpec k hk ν hν)ᘁ`. -/
theorem pSpec_self_dual (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1) :
    let L := g2LenNat ν
    let p₀ : (⟨L⟩ : G2PowCat (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
      (g2RootOfUnityUnit_sq_add_one_ne_zero k)) ⟶ ⟨L⟩ := pSpec k hk ν hν
    let q₀ : G2LusModHom (g2RootOfUnityUnit k) L L := rightAdjointMate p₀
    ∃ (f₀ : G2LusModHom (g2RootOfUnityUnit k) L L)
      (g₀ : G2LusModHom (g2RootOfUnityUnit k) L L),
      q₀.comp f₀ = f₀ ∧ f₀.comp (pSpec k hk ν hν) = f₀ ∧
      (pSpec k hk ν hν).comp g₀ = g₀ ∧ g₀.comp q₀ = g₀ ∧
      g₀.comp f₀ = pSpec k hk ν hν ∧ f₀.comp g₀ = q₀ := by
  let L := g2LenNat ν
  let U := g2IrredSubmod ν
  let p := U.proj
  let p' : (⟨L⟩ : G2PowCat g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero) ⟶ ⟨L⟩ := p
  let q : G2LusModHom g2RatParam L L := rightAdjointMate p'
  have hq_toFun : q.toFun = powMate g2RatParam p.toFun := G2PowCat.rightAdjointMate_toFun p'
  have hq_idemp : q.comp q = q := by
    change p'ᘁ ≫ p'ᘁ = p'ᘁ
    rw [← comp_rightAdjointMate]
    exact congrArg rightAdjointMate U.proj_comp_proj
  obtain ⟨Q, hQ_range, hQ_irred⟩ := g2IrredSubmod_mate_isHWIrred ν
  have hQ_mem_q : ∀ x, q.toFun x ∈ Q.toSubmodule := fun x ↦ by rw [hQ_range]; exact ⟨x, rfl⟩
  have hq_apply_Q : ∀ y ∈ Q.toSubmodule, q.toFun y = y := fun y hy ↦ by
    rw [hQ_range] at hy; obtain ⟨z, rfl⟩ := hy
    exact congrArg (fun h ↦ h.toFun z) hq_idemp
  obtain ⟨f, g, hfU, hgQ, hgf, hfg⟩ := isHWIrred_iso (g2IrredSubmod_isHWIrred ν) hQ_irred
  let f' : G2LusModHom g2RatParam L L := q.comp (f.comp p)
  let g' : G2LusModHom g2RatParam L L := p.comp (g.comp q)
  have hgf' : g'.comp f' = p := by
    apply G2LusModHom.ext; refine LinearMap.ext fun y ↦ ?_
    change p.toFun (g.toFun (q.toFun (q.toFun (f.toFun (p.toFun y))))) = p.toFun y
    have hfp : f.toFun (p.toFun y) ∈ Q.toSubmodule := hfU _ (U.proj_mem y)
    rw [hq_apply_Q _ hfp, hq_apply_Q _ hfp]
    have hgfp : g.toFun (f.toFun (p.toFun y)) = p.toFun (p.toFun y) :=
      congrArg (fun h ↦ h.toFun (p.toFun y)) hgf
    rw [hgfp]
    have hpp := congrArg (fun h ↦ h.toFun y) U.proj_comp_proj
    rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hpp
    rw [hpp]
    exact hpp
  have hfg' : f'.comp g' = q := by
    apply G2LusModHom.ext; refine LinearMap.ext fun y ↦ ?_
    change q.toFun (f.toFun (p.toFun (p.toFun (g.toFun (q.toFun y))))) = q.toFun y
    have hgq : g.toFun (q.toFun y) ∈ U.toSubmodule := hgQ _ (hQ_mem_q y)
    rw [U.proj_apply_mem hgq, U.proj_apply_mem hgq]
    have hfgq : f.toFun (g.toFun (q.toFun y)) = Q.proj.toFun (q.toFun y) :=
      congrArg (fun h ↦ h.toFun (q.toFun y)) hfg
    rw [hfgq, Q.proj_apply_mem (hQ_mem_q y), hq_apply_Q _ (hQ_mem_q y)]
  have hpM := g2IrredSubmod_hasMatEntries k hk ν hν
  have hvR := mem_ratFuncAt_X (g2RootOfUnity k)
  have hviR := mem_ratFuncAt_g2RatParam_inv k
  have hv2R := mem_ratFuncAt_sq_add_one_inv k
  have hφ := evalAt_g2RatParam_eq k
  have hqM : HasMatEntries (ratFuncAt (g2RootOfUnity k)) q.toFun := by
    rw [hq_toFun]; exact hasMatEntries_powMate hvR hviR hv2R hpM
  let p₀ : (⟨L⟩ : G2PowCat (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
      (g2RootOfUnityUnit_sq_add_one_ne_zero k)) ⟶ ⟨L⟩ := pSpec k hk ν hν
  have hq_spec_eq : q.mapMat (evalAt (g2RootOfUnity k)) hvR hviR hφ hqM =
      (rightAdjointMate p₀ : G2LusModHom (g2RootOfUnityUnit k) L L) := by
    apply G2LusModHom.ext
    change mapMat (evalAt (g2RootOfUnity k)) q.toFun hqM = p₀ᘁ.toFun
    rw [G2PowCat.rightAdjointMate_toFun p₀]
    refine (mapMat_congr (evalAt (g2RootOfUnity k)) hqM
      (hasMatEntries_powMate hvR hviR hv2R hpM) hq_toFun).trans ?_
    exact mapMat_powMate (evalAt (g2RootOfUnity k)) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
      hvR hviR hv2R hφ p.toFun hpM
  have hq_c1_gen : (g2Char1PowHom L).comp q =
      g2Char1 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • q :=
    char1_comp_of_mem_isHWIrred hQ_irred hQ_mem_q
  have hq_c2_gen : (g2Char2PowHom L).comp q =
      g2Char2 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • q :=
    char2_comp_of_mem_isHWIrred hQ_irred hQ_mem_q
  have hq_tr_gen : LinearMap.trace (RatFunc ℂ) (g2FundPowIdx L → RatFunc ℂ)
      (g2WtProj L ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ q.toFun) = 1 := by
    rw [linearMap_trace_eq_sum_single]
    have hdiag : ∀ a : g2FundPowIdx L,
        q.toFun (Pi.single a 1) a = p.toFun (Pi.single (revPow L a) 1) (revPow L a) := fun a ↦ by
      rw [hq_toFun, powMate_single,
        evPowCoeff_mul_coevPowCoeff_rev g2RatParam_sq_add_one_ne_zero a, one_mul]
    have hsum1 : (∑ a : g2FundPowIdx L,
        (g2WtProj L ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ q.toFun) (Pi.single a 1) a) =
        ∑ a : g2FundPowIdx L,
          if g2PowWt a = ((ν.1 : ℤ), (ν.2 : ℤ)) then
            p.toFun (Pi.single (revPow L a) 1) (revPow L a) else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [LinearMap.comp_apply, g2WtProj_apply, hdiag a]
    rw [hsum1]
    have hsum2 : (∑ a : g2FundPowIdx L,
        if g2PowWt a = ((ν.1 : ℤ), (ν.2 : ℤ)) then
          p.toFun (Pi.single (revPow L a) 1) (revPow L a) else 0) =
        ∑ b : g2FundPowIdx L,
          if g2PowWt b = -((ν.1 : ℤ), (ν.2 : ℤ)) then p.toFun (Pi.single b 1) b else 0 := by
      refine Fintype.sum_equiv (revPow L) _ _ fun a ↦ ?_
      have hiff : g2PowWt a = ((ν.1 : ℤ), (ν.2 : ℤ)) ↔
          g2PowWt (revPow L a) = -((ν.1 : ℤ), (ν.2 : ℤ)) := by
        rw [g2PowWt_revPow]; exact neg_inj.symm
      simp only [hiff]
    rw [hsum2, sum_proj_diag_wt_eq_wtMult, g2IrredWtMult_neg, g2IrredWtMult_self, Nat.cast_one]
  obtain ⟨f₀, g₀, h1, h2, h3, h4, h5, h6⟩ :=
    spec_iso_of_generic_iso k hk hν hν hν p q U.proj_comp_proj hq_idemp hpM hqM
      (pSpec_char1 k hk ν hν) (pSpec_char2 k hk ν hν)
      (spec_char1_of_gen k L ν q hqM hq_c1_gen)
      (spec_char2_of_gen k hk L ν q hqM hq_c2_gen)
      (trace_wtProj_pSpec k hk ν hν)
      (trace_wtProj_spec_of_one k L ν q hqM hq_tr_gen)
      f' g' hgf' hfg'
  rw [hq_spec_eq] at h1 h4 h6
  exact ⟨f₀, g₀, h1, h2, h3, h4, h5, h6⟩

end TiltingIso

end G2Quantum

end CategoryTheory
