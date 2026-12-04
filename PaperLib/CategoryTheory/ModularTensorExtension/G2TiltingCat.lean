module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2TiltingSpec

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Root-of-Unity Tilting Projectors and Schur's Lemma

Specializes the generic irreducible projectors `(g2IrredSubmod ν).proj` and generic Pieri
projectors `((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj` to the root of unity
$v_0 = e^{\pi i / (3(k + 4))}$ (`g2RootOfUnityUnit k`) for every level $k \ge 1$.

## Main declarations

- `pSpec`, `pSpecPieri`: specialized idempotent projectors in `G2LusModHom (g2RootOfUnityUnit k)` on
  the closed alcove `g2LenNat ν ≤ k + 1` and on Pieri tensor products `g2LenNat μ ≤ k`.
- `pSpec_char1`, `pSpec_char2`, `pSpec_twist`, `pSpec_twist_alcove`: central eigenvalues and ribbon
  twists of `pSpec`, matching `g2Twist k p` on `g2Alcove k`.
- `powLeftTrace_pSpec_alcove`, `powLeftTrace_pSpec_wall`, `hopfLinkPow_pSpec_alcove`: exact
  quantum dimensions (`g2QDim k p` in the alcove, `0` on the wall `g2LenNat ν = k + 1`) and
  Hopf-link scalars (`g2SMatrix k p q`).
- `hom_eq_zero_of_ne_char`, `lusModHom_eq_zero_of_wtProj_zero`, `end_eq_smul_of_wtMult_one`:
  orthogonality, highest-weight detection, and Schur's lemma at the root of unity `v₀`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section TiltingCat

open G2PowSubmod MonoidalCategory ExactPairing TauCeti

/-! ### 1. Local Unfolding Helpers, Weight Length Bounds, and Specialized Central Operators -/

private lemma g2Len_eq (μ : ℤ × ℤ) : g2Len μ = μ.1 + 2 * μ.2 := rfl

private lemma g2LenNat_eq (μ : ℕ × ℕ) : g2LenNat μ = μ.1 + 2 * μ.2 := rfl

private lemma g2FundWt_eq (a : Fin 7) :
    g2FundWt a =
      match a.1 with
      | 0 => (1, 0) | 1 => (-1, 1) | 2 => (2, -1) | 3 => (0, 0)
      | 4 => (-2, 1) | 5 => (1, -1) | _ => (-1, 0) := rfl

private lemma g2IrredSubmod_eq_rec (μ : ℕ × ℕ) :
    g2IrredSubmod μ = g2IrredSubmodRec (g2LenNat μ) μ rfl := rfl

private lemma g2IrredSubmodRec_zero (μ : ℕ × ℕ) (hL : g2LenNat μ = 0) :
    g2IrredSubmodRec 0 μ hL = G2PowSubmod.top 0 := rfl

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

private lemma g2WeylDim_eq_trace (μ : ℕ × ℕ) :
    g2WeylDim μ = powLeftTrace g2RatParam (g2IrredSubmod μ).proj.toFun := rfl

private lemma g2HopfLink_eq_hopf (γ η : ℕ × ℕ) :
    g2HopfLink γ η =
      G2PowCat.hopfLinkPow (hv := g2RatParam_valid) (hv2 := g2RatParam_sq_add_one_ne_zero)
        (g2IrredSubmod γ).proj (g2IrredSubmod η).proj := rfl

private lemma g2FundWt_len_le (a : Fin 7) : g2Len (g2FundWt a) ≤ 1 := by
  fin_cases a <;> simp [g2Len_eq, g2FundWt_eq]

/-- Every basis weight of the tensor power `P_n` has length `g2Len ≤ n`. -/
lemma g2PowWt_len_le : ∀ {n : ℕ} (p : g2FundPowIdx n), g2Len (g2PowWt p) ≤ (n : ℤ)
  | 0, () => by change g2Len (0, 0) ≤ 0; rw [g2Len_eq]; norm_num
  | n + 1, (p, a) => by
    rw [g2PowWt_succ, g2Len_add]
    have h1 := g2PowWt_len_le p
    have h2 := g2FundWt_len_le a
    push_cast
    omega

private lemma wt_sum_eq_field {F : Type*} [Field F] (n : ℕ) (z : g2FundPowIdx n → F) :
    ∑ ν ∈ Finset.univ.image (g2PowWt (n := n)), g2WtProj n ν z = z := by
  funext p
  rw [Finset.sum_apply, Finset.sum_eq_single (g2PowWt p)]
  · simp [g2WtProj_apply]
  · intro ν _ hne
    simp [g2WtProj_apply, Ne.symm hne]
  · intro hnm
    exact (hnm (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)).elim

private lemma g2IrredSubmod_zero_proj :
    (g2IrredSubmod (0, 0)).proj = G2LusModHom.id g2RatParam 0 := by
  have h0 : g2IrredSubmod (0, 0) = G2PowSubmod.top 0 := by
    rw [g2IrredSubmod_eq_rec]
    exact g2IrredSubmodRec_zero (0, 0) rfl
  rw [h0]
  apply G2LusModHom.ext
  refine LinearMap.ext fun x ↦ ?_
  exact (G2PowSubmod.top 0).proj_apply_mem trivial

/-- Trace of an endomorphism of `g2FundPowIdx n → F` as the sum of its diagonal matrix entries. -/
lemma linearMap_trace_eq_sum_single {F : Type*} [Field F] {n : ℕ}
    (L : Module.End F (g2FundPowIdx n → F)) :
    LinearMap.trace F (g2FundPowIdx n → F) L =
      ∑ a : g2FundPowIdx n, L (Pi.single a 1) a := by
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (g2FundPowIdx n)) L]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]
  rfl

private lemma linearTrace_comp_comm {F : Type*} [Field F] {m n : ℕ}
    (f : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F))
    (g : (g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx m → F)) :
    LinearMap.trace F (g2FundPowIdx m → F) (g ∘ₗ f) =
      LinearMap.trace F (g2FundPowIdx n → F) (f ∘ₗ g) := by
  rw [linearMap_trace_eq_sum_single, linearMap_trace_eq_sum_single]
  have hexp_gf (a : g2FundPowIdx m) : (g ∘ₗ f) (Pi.single a 1) a =
      ∑ b : g2FundPowIdx n, f (Pi.single a 1) b * g (Pi.single b 1) a := by
    have hfa : f (Pi.single a 1) =
        ∑ b : g2FundPowIdx n, f (Pi.single a 1) b • Pi.single b (1 : F) := by
      funext b; simp [Pi.single_apply]
    conv_lhs => rw [LinearMap.comp_apply, hfa, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hexp_fg (b : g2FundPowIdx n) : (f ∘ₗ g) (Pi.single b 1) b =
      ∑ a : g2FundPowIdx m, g (Pi.single b 1) a * f (Pi.single a 1) b := by
    have hgb : g (Pi.single b 1) =
        ∑ a : g2FundPowIdx m, g (Pi.single b 1) a • Pi.single a (1 : F) := by
      funext a; simp [Pi.single_apply]
    conv_lhs => rw [LinearMap.comp_apply, hgb, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hexp_gf, hexp_fg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Base-change of composition of `G2LusModHom`s. -/
lemma lusModHom_mapMat_comp {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F')) {m n r : ℕ}
    (g : G2LusModHom v n r) (f : G2LusModHom v m n)
    (hg : HasMatEntries R g.toFun) (hf : HasMatEntries R f.toFun) :
    (g.comp f).mapMat φ hv hvi hφ (hg.comp hf) =
      (g.mapMat φ hv hvi hφ hg).comp (f.mapMat φ hv hvi hφ hf) := by
  apply G2LusModHom.ext
  exact mapMat_comp φ hg hf

/-- Base-change of scalar multiple of a `G2LusModHom`. -/
lemma lusModHom_mapMat_smul {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F')) {m n : ℕ}
    {c : F} (hc : c ∈ R) (f : G2LusModHom v m n) (hf : HasMatEntries R f.toFun) :
    (c • f).mapMat φ hv hvi hφ (hf.smul hc) =
      φ ⟨c, hc⟩ • f.mapMat φ hv hvi hφ hf := by
  apply G2LusModHom.ext
  exact mapMat_smul φ hc hf

/-- Base-change of the zero `G2LusModHom`. -/
lemma lusModHom_mapMat_zero {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F')) (m n : ℕ) :
    (0 : G2LusModHom v m n).mapMat φ hv hvi hφ (hasMatEntries_zero R) = 0 := by
  apply G2LusModHom.ext
  refine linMap_ext_single fun a b ↦ ?_
  change mapMat φ (0 : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F))
    (hasMatEntries_zero R) (Pi.single a 1) b = 0
  rw [mapMat_single]
  change φ ⟨0, _⟩ = 0
  exact map_zero φ

/-- Base-change of the identity `G2LusModHom`. -/
lemma lusModHom_mapMat_id {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F')) (n : ℕ) :
    (G2LusModHom.id v n).mapMat φ hv hvi hφ (hasMatEntries_id R) = G2LusModHom.id v' n := by
  apply G2LusModHom.ext
  refine linMap_ext_single fun a b ↦ ?_
  change mapMat φ (LinearMap.id : Module.End F (g2FundPowIdx n → F)) (hasMatEntries_id R)
    (Pi.single a 1) b = (LinearMap.id : Module.End F' (g2FundPowIdx n → F')) (Pi.single a 1) b
  rw [mapMat_single]
  by_cases hba : b = a
  · subst hba
    have h1 : (⟨(LinearMap.id : Module.End F (g2FundPowIdx n → F)) (Pi.single b 1) b,
        hasMatEntries_id R b b⟩ : R) = 1 := Subtype.ext (by simp)
    rw [h1, map_one, LinearMap.id_apply, Pi.single_eq_same]
  · have h0 : (⟨(LinearMap.id : Module.End F (g2FundPowIdx n → F)) (Pi.single a 1) b,
        hasMatEntries_id R a b⟩ : R) = 0 := Subtype.ext (by simp [hba])
    rw [h0, map_zero, LinearMap.id_apply, Pi.single_eq_of_ne hba]

/-- Naturality of the specialized central operator `g2Char1SpecHom`. -/
lemma g2Char1SpecHom_natural (k : ℕ) {m n : ℕ}
    (f : G2LusModHom (g2RootOfUnityUnit k) m n) :
    f.comp (g2Char1SpecHom k m) = (g2Char1SpecHom k n).comp f := by
  apply G2LusModHom.ext
  rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun,
    g2Char1SpecHom_toFun, g2Char1SpecHom_toFun, g2Char1OpHom_eq, g2Char1OpHom_eq]
  exact leftPartialTraceDoubleBraidHom_natural (g2RootOfUnityUnit_valid k)
    (g2FundEvHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k))
    (g2FundCoevHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k))
    (f.toG2ModHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k))

/-- Naturality of the specialized central operator `g2Char2SpecHom`. -/
lemma g2Char2SpecHom_natural (k : ℕ) (hk : 1 ≤ k) {m n : ℕ}
    (f : G2LusModHom (g2RootOfUnityUnit k) m n) :
    f.comp (g2Char2SpecHom k hk m) = (g2Char2SpecHom k hk n).comp f := by
  apply G2LusModHom.ext
  rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun,
    g2Char2SpecHom_toFun, g2Char2SpecHom_toFun, g2Char2OpHom_eq, g2Char2OpHom_eq]
  exact leftPartialTraceDoubleBraidHom_natural (g2RootOfUnityUnit_valid k)
    (g2Fund2EvHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k))
    (g2AdjCoevHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k))
    (f.toG2ModHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k))

/-- Action of `g2Char1SpecHom` on a Lusztig-singular vector at `v₀ = g2RootOfUnityUnit k`. -/
lemma g2Char1SpecHom_singular (k n : ℕ) {μ : ℤ × ℤ} {x : g2FundPowIdx n → ℂ}
    (hx : IsLusSingular (g2RootOfUnityUnit k) μ x) :
    (g2Char1SpecHom k n).toFun x = g2Char1 (g2RootOfUnity k) μ • x := by
  have hsing : IsSingularVec
      (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
        (g2RootOfUnityUnit_sq_add_one_ne_zero k) n) μ x := by
    refine ⟨hx.2.1, fun i ↦ ?_⟩
    have h1 := hx.2.2 i 1 Nat.zero_lt_one
    rwa [divPowE_one] at h1
  rw [g2Char1SpecHom_toFun]
  exact leftPartialTraceDoubleBraid_g2FundMod_singular (g2RootOfUnityUnit_valid k)
    (g2RootOfUnityUnit_sq_add_one_ne_zero k)
    (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
      (g2RootOfUnityUnit_sq_add_one_ne_zero k) n) hsing

/-- Action of `g2Char2SpecHom` on a Lusztig-singular vector at `v₀ = g2RootOfUnityUnit k`. -/
lemma g2Char2SpecHom_singular (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → ℂ} (hx : IsLusSingular (g2RootOfUnityUnit k) μ x) :
    (g2Char2SpecHom k hk n).toFun x = g2Char2 (g2RootOfUnity k) μ • x := by
  have hsing : IsSingularVec
      (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
        (g2RootOfUnityUnit_sq_add_one_ne_zero k) n) μ x := by
    refine ⟨hx.2.1, fun i ↦ ?_⟩
    have h1 := hx.2.2 i 1 Nat.zero_lt_one
    rwa [divPowE_one] at h1
  rw [g2Char2SpecHom_toFun]
  exact leftPartialTraceDoubleBraid_g2Adj_singular (g2RootOfUnityUnit_valid k)
    (g2RootOfUnityUnit_sq_add_one_ne_zero k)
    (g2RootOfUnityUnit_pow12_add_one_ne_zero k hk)
    (g2FundPow (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
      (g2RootOfUnityUnit_sq_add_one_ne_zero k) n) hsing

/-! ### 2. Specialized Irreducible and Pieri Projectors and Their Invariants -/

/-- Specialized canonical irreducible projector `p_ν` on `P_{g2LenNat ν}` at the root of unity
`v₀ = g2RootOfUnityUnit k`, defined for every `ν` in the closed alcove `g2LenNat ν ≤ k + 1`. -/
noncomputable def pSpec (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1) :
    G2LusModHom (g2RootOfUnityUnit k) (g2LenNat ν) (g2LenNat ν) :=
  (g2IrredSubmod ν).proj.mapMat (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k))
    (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k)
    (g2IrredSubmod_hasMatEntries k hk ν hν)

@[simp] theorem pSpec_comp_self (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1) :
    (pSpec k hk ν hν).comp (pSpec k hk ν hν) = pSpec k hk ν hν := by
  have hM := g2IrredSubmod_hasMatEntries k hk ν hν
  rw [pSpec, ← lusModHom_mapMat_comp (evalAt (g2RootOfUnity k)) _ _ _ _ _ hM hM]
  apply G2LusModHom.ext
  exact mapMat_congr (evalAt (g2RootOfUnity k)) (hM.comp hM) hM
    (congrArg G2LusModHom.toFun (g2IrredSubmod ν).proj_comp_proj)

@[simp] theorem pSpec_zero (k : ℕ) (hk : 1 ≤ k) (h0 : g2LenNat (0, 0) ≤ k + 1) :
    pSpec k hk (0, 0) h0 = G2LusModHom.id (g2RootOfUnityUnit k) 0 := by
  have hM := g2IrredSubmod_hasMatEntries k hk (0, 0) h0
  rw [pSpec]
  have hid := lusModHom_mapMat_id (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k) 0
  rw [← hid]
  apply G2LusModHom.ext
  exact mapMat_congr (evalAt (g2RootOfUnity k)) hM (hasMatEntries_id _)
    (congrArg G2LusModHom.toFun g2IrredSubmod_zero_proj)

/-- Specialized Pieri isotypic projector of weight `ν ∈ g2PieriWeights μ` inside
`pSpec μ ⊗ id₁` at `v₀ = g2RootOfUnityUnit k`. -/
noncomputable def pSpecPieri (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k)
    (ν : ℕ × ℕ) (hν : ν ∈ g2PieriWeights μ) :
    G2LusModHom (g2RootOfUnityUnit k) (g2LenNat μ + 1) (g2LenNat μ + 1) :=
  ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj.mapMat (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k))
    (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k)
    (submodTensorV_isotypic_hasMatEntries k hk μ hμ hν)

@[simp] theorem pSpecPieri_comp_self (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k)
    (ν : ℕ × ℕ) (hν : ν ∈ g2PieriWeights μ) :
    (pSpecPieri k hk μ hμ ν hν).comp (pSpecPieri k hk μ hμ ν hν) =
      pSpecPieri k hk μ hμ ν hν := by
  have hM := submodTensorV_isotypic_hasMatEntries k hk μ hμ hν
  rw [pSpecPieri, ← lusModHom_mapMat_comp (evalAt (g2RootOfUnity k)) _ _ _ _ _ hM hM]
  apply G2LusModHom.ext
  exact mapMat_congr (evalAt (g2RootOfUnity k)) (hM.comp hM) hM
    (congrArg G2LusModHom.toFun
      ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj_comp_proj)

/-- Pairwise orthogonality of specialized Pieri projectors for distinct summands. -/
theorem pSpecPieri_orth (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k)
    {ν₁ ν₂ : ℕ × ℕ} (hν₁ : ν₁ ∈ g2PieriWeights μ) (hν₂ : ν₂ ∈ g2PieriWeights μ)
    (hne : ν₁ ≠ ν₂) :
    (pSpecPieri k hk μ hμ ν₂ hν₂).comp (pSpecPieri k hk μ hμ ν₁ hν₁) = 0 := by
  have hM₁ := submodTensorV_isotypic_hasMatEntries k hk μ hμ hν₁
  have hM₂ := submodTensorV_isotypic_hasMatEntries k hk μ hμ hν₂
  rw [pSpecPieri, pSpecPieri,
    ← lusModHom_mapMat_comp (evalAt (g2RootOfUnity k)) _ _ _ _ _ hM₂ hM₁]
  have hzero : ((submodTensorV (g2IrredSubmod μ)).isotypic ν₂).proj.comp
      ((submodTensorV (g2IrredSubmod μ)).isotypic ν₁).proj = 0 :=
    G2PowSubmod.proj_comp_of_le_orth (isotypic_orth_of_ne _ hne)
  have hz := lusModHom_mapMat_zero (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k) (g2LenNat μ + 1) (g2LenNat μ + 1)
  rw [← hz]
  apply G2LusModHom.ext
  exact mapMat_congr (evalAt (g2RootOfUnity k)) (hM₂.comp hM₁) (hasMatEntries_zero _)
    (congrArg G2LusModHom.toFun hzero)

/-- Specialized Pieri decomposition: `pSpec μ ⊗ id₁` is the sum of the specialized Pieri
projectors `pSpecPieri μ ν` over `ν ∈ g2PieriWeights μ`. -/
theorem pSpecPieri_sum (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k) :
    (pSpec k hk μ (by omega)).tensor (G2LusModHom.id (g2RootOfUnityUnit k) 1) =
      ∑ ν ∈ g2PieriWeights μ,
        if h : ν ∈ g2PieriWeights μ then pSpecPieri k hk μ hμ ν h else 0 := by
  have hμM := g2IrredSubmod_hasMatEntries k hk μ (by omega)
  have hidM : HasMatEntries (ratFuncAt (g2RootOfUnity k))
      (G2LusModHom.id g2RatParam 1).toFun :=
    hasMatEntries_id (ratFuncAt (g2RootOfUnity k))
  have hten := hasMatEntries_tensor hμM hidM
  have hfun : ∀ ν ∈ g2PieriWeights μ,
      HasMatEntries (ratFuncAt (g2RootOfUnity k))
        ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj.toFun :=
    fun ν hν ↦ submodTensorV_isotypic_hasMatEntries k hk μ hμ hν
  have hid1 : (G2LusModHom.id g2RatParam 1).mapMat (evalAt (g2RootOfUnity k))
      (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
      (evalAt_g2RatParam_eq k) (hasMatEntries_id _) =
      G2LusModHom.id (g2RootOfUnityUnit k) 1 :=
    lusModHom_mapMat_id _ _ _ _ 1
  have hlhs : ((pSpec k hk μ (by omega)).tensor (G2LusModHom.id (g2RootOfUnityUnit k) 1)).toFun =
      mapMat (evalAt (g2RootOfUnity k))
        ((g2IrredSubmod μ).proj.tensor (G2LusModHom.id g2RatParam 1)).toFun hten := by
    rw [pSpec, ← hid1, ← mapMat_tensor (evalAt (g2RootOfUnity k))
      (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
      (evalAt_g2RatParam_eq k) (g2IrredSubmod μ).proj (G2LusModHom.id g2RatParam 1)
      hμM (hasMatEntries_id _), G2LusModHom.mapMat_toFun]
  have hsum_gen :
      ((g2IrredSubmod μ).proj.tensor (G2LusModHom.id g2RatParam 1)).toFun =
        ∑ ν ∈ g2PieriWeights μ,
          ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj.toFun := by
    have h0 := congrArg G2LusModHom.toFun
      (submodTensorV_proj_eq_sum_pieri (g2IrredSubmod_isHWIrred μ))
    rw [h0]
    let φ : G2LusModHom g2RatParam (g2LenNat μ + 1) (g2LenNat μ + 1) →+
        Module.End (RatFunc ℂ) (g2FundPowIdx (g2LenNat μ + 1) → RatFunc ℂ) :=
      { toFun := G2LusModHom.toFun
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact map_sum φ _ _
  apply G2LusModHom.ext
  rw [hlhs]
  refine (mapMat_congr (evalAt (g2RootOfUnity k)) hten
    (hasMatEntries_sum (g2PieriWeights μ) _ hfun) hsum_gen).trans ?_
  rw [mapMat_sum (evalAt (g2RootOfUnity k)) (g2PieriWeights μ) _ hfun]
  let ψ : G2LusModHom (g2RootOfUnityUnit k) (g2LenNat μ + 1) (g2LenNat μ + 1) →+
      Module.End ℂ (g2FundPowIdx (g2LenNat μ + 1) → ℂ) :=
    { toFun := G2LusModHom.toFun
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change _ = ψ (∑ ν ∈ g2PieriWeights μ,
    if h : ν ∈ g2PieriWeights μ then pSpecPieri k hk μ hμ ν h else 0)
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  simp only [hν, ↓reduceDIte]
  rfl

private lemma char1_comp_proj_of_isHWIrred {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) :
    (g2Char1PowHom n).comp U.proj =
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • U.proj := by
  apply G2LusModHom.ext
  refine LinearMap.ext fun y ↦ ?_
  rw [G2LusModHom.comp_toFun, LinearMap.comp_apply]
  exact isHWIrred_char1 hU (U.proj_mem y)

private lemma char2_comp_proj_of_isHWIrred {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) :
    (g2Char2PowHom n).comp U.proj =
      g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • U.proj := by
  apply G2LusModHom.ext
  refine LinearMap.ext fun y ↦ ?_
  rw [G2LusModHom.comp_toFun, LinearMap.comp_apply]
  exact isHWIrred_char2 hU (U.proj_mem y)

/-- Specialization of a `C₁` eigenspace identity from `RatFunc ℂ` to `v₀ = g2RootOfUnity k`. -/
lemma spec_char1_of_gen (k n : ℕ) (ν : ℕ × ℕ)
    (p : G2LusModHom g2RatParam n n)
    (hp : HasMatEntries (ratFuncAt (g2RootOfUnity k)) p.toFun)
    (hgen : (g2Char1PowHom n).comp p =
      g2Char1 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • p) :
    (g2Char1SpecHom k n).comp
        (p.mapMat (evalAt (g2RootOfUnity k))
          (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
          (evalAt_g2RatParam_eq k) hp) =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) •
        (p.mapMat (evalAt (g2RootOfUnity k))
          (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
          (evalAt_g2RatParam_eq k) hp) := by
  have hc1 := g2Char1PowHom_hasMatEntries k n
  have hsc := g2Char1_mem_ratFuncAt k ((ν.1 : ℤ), (ν.2 : ℤ))
  have hlhs : (g2Char1SpecHom k n).comp (p.mapMat (evalAt (g2RootOfUnity k))
      (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
      (evalAt_g2RatParam_eq k) hp) =
      ((g2Char1PowHom n).comp p).mapMat (evalAt (g2RootOfUnity k))
        (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
        (evalAt_g2RatParam_eq k) (hc1.comp hp) :=
    (lusModHom_mapMat_comp (evalAt (g2RootOfUnity k)) _ _ _ _ _ hc1 hp).symm
  rw [hlhs]
  have hrhs := lusModHom_mapMat_smul (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k) hsc p hp
  rw [evalAt_g2Char1] at hrhs
  rw [← hrhs]
  apply G2LusModHom.ext
  exact mapMat_congr (evalAt (g2RootOfUnity k)) (hc1.comp hp) (hp.smul hsc)
    (congrArg G2LusModHom.toFun hgen)

/-- Specialization of a `C₂` eigenspace identity from `RatFunc ℂ` to `v₀ = g2RootOfUnity k`. -/
lemma spec_char2_of_gen (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (ν : ℕ × ℕ)
    (p : G2LusModHom g2RatParam n n)
    (hp : HasMatEntries (ratFuncAt (g2RootOfUnity k)) p.toFun)
    (hgen : (g2Char2PowHom n).comp p =
      g2Char2 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • p) :
    (g2Char2SpecHom k hk n).comp
        (p.mapMat (evalAt (g2RootOfUnity k))
          (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
          (evalAt_g2RatParam_eq k) hp) =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) •
        (p.mapMat (evalAt (g2RootOfUnity k))
          (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
          (evalAt_g2RatParam_eq k) hp) := by
  have hc2 := g2Char2PowHom_hasMatEntries k hk n
  have hsc := g2Char2_mem_ratFuncAt k ((ν.1 : ℤ), (ν.2 : ℤ))
  have hlhs : (g2Char2SpecHom k hk n).comp (p.mapMat (evalAt (g2RootOfUnity k))
      (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
      (evalAt_g2RatParam_eq k) hp) =
      ((g2Char2PowHom n).comp p).mapMat (evalAt (g2RootOfUnity k))
        (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
        (evalAt_g2RatParam_eq k) (hc2.comp hp) :=
    (lusModHom_mapMat_comp (evalAt (g2RootOfUnity k)) _ _ _ _ _ hc2 hp).symm
  rw [hlhs]
  have hrhs := lusModHom_mapMat_smul (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k) hsc p hp
  rw [evalAt_g2Char2] at hrhs
  rw [← hrhs]
  apply G2LusModHom.ext
  exact mapMat_congr (evalAt (g2RootOfUnity k)) (hc2.comp hp) (hp.smul hsc)
    (congrArg G2LusModHom.toFun hgen)

/-- Central operator `C₁` acts on `pSpec k hk ν hν` by `g2Char1 (g2RootOfUnity k) ν`. -/
theorem pSpec_char1 (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1) :
    (g2Char1SpecHom k (g2LenNat ν)).comp (pSpec k hk ν hν) =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • pSpec k hk ν hν :=
  spec_char1_of_gen k (g2LenNat ν) ν (g2IrredSubmod ν).proj
    (g2IrredSubmod_hasMatEntries k hk ν hν)
    (char1_comp_proj_of_isHWIrred (g2IrredSubmod_isHWIrred ν))

/-- Central operator `C₂` acts on `pSpec k hk ν hν` by `g2Char2 (g2RootOfUnity k) ν`. -/
theorem pSpec_char2 (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1) :
    (g2Char2SpecHom k hk (g2LenNat ν)).comp (pSpec k hk ν hν) =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • pSpec k hk ν hν :=
  spec_char2_of_gen k hk (g2LenNat ν) ν (g2IrredSubmod ν).proj
    (g2IrredSubmod_hasMatEntries k hk ν hν)
    (char2_comp_proj_of_isHWIrred (g2IrredSubmod_isHWIrred ν))

/-- Central operator `C₁` acts on `pSpecPieri k hk μ hμ ν hν` by `g2Char1 (g2RootOfUnity k) ν`. -/
theorem pSpecPieri_char1 (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k)
    (ν : ℕ × ℕ) (hν : ν ∈ g2PieriWeights μ) :
    (g2Char1SpecHom k (g2LenNat μ + 1)).comp (pSpecPieri k hk μ hμ ν hν) =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • pSpecPieri k hk μ hμ ν hν :=
  spec_char1_of_gen k (g2LenNat μ + 1) ν
    ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj
    (submodTensorV_isotypic_hasMatEntries k hk μ hμ hν)
    (char1_comp_proj_of_isHWIrred
      (submodTensorV_isotypic_irred_of_mem (g2IrredSubmod_isHWIrred μ) hν))

/-- Central operator `C₂` acts on `pSpecPieri k hk μ hμ ν hν` by `g2Char2 (g2RootOfUnity k) ν`. -/
theorem pSpecPieri_char2 (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k)
    (ν : ℕ × ℕ) (hν : ν ∈ g2PieriWeights μ) :
    (g2Char2SpecHom k hk (g2LenNat μ + 1)).comp (pSpecPieri k hk μ hμ ν hν) =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • pSpecPieri k hk μ hμ ν hν :=
  spec_char2_of_gen k hk (g2LenNat μ + 1) ν
    ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj
    (submodTensorV_isotypic_hasMatEntries k hk μ hμ hν)
    (char2_comp_proj_of_isHWIrred
      (submodTensorV_isotypic_irred_of_mem (g2IrredSubmod_isHWIrred μ) hν))

private lemma twistPowHom_inv_toFun {F : Type} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    ((balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.inv.app ⟨n⟩).toFun =
      drinfeldPow hv hv2 n := by
  rw [balancedOfBraidedPivotal_twist_inv_app, G2PowCat.pivotalIsoApp_inv_eq]
  change LinearMap.id ∘ₗ ((drinfeldIso (⟨n⟩ : G2PowCat v hv hv2)).hom).toFun = _
  rw [LinearMap.id_comp, G2PowCat.drinfeldIso_hom_toFun]

/-- The ribbon twist `twistPowHom` acts on `pSpec k hk ν hν` by
`(g2RootOfUnity k) ^ g2TwistExp ν`. -/
theorem pSpec_twist (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1) :
    (twistPowHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
      (g2LenNat ν)).comp (pSpec k hk ν hν) =
      (g2RootOfUnity k) ^ g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) • pSpec k hk ν hν := by
  let L := g2LenNat ν
  let e : ℤ := g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ))
  let p := (g2IrredSubmod ν).proj
  have hpM := g2IrredSubmod_hasMatEntries k hk ν hν
  have htw_gen : (twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero L).comp p =
      (g2RatParam : RatFunc ℂ) ^ e • p :=
    twist_comp_proj_of_isHWIrred (g2IrredSubmod_isHWIrred ν)
  have hinv_rat : drinfeldPow g2RatParam_valid g2RatParam_sq_add_one_ne_zero L ∘ₗ
      (twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero L).toFun = LinearMap.id := by
    rw [← twistPowHom_inv_toFun]
    exact congrArg G2LusModHom.toFun
      ((balancedOfBraidedPivotal (G2PowCat g2RatParam g2RatParam_valid
        g2RatParam_sq_add_one_ne_zero)).twist.hom_inv_id_app ⟨L⟩)
  have hdr_gen : drinfeldPow g2RatParam_valid g2RatParam_sq_add_one_ne_zero L ∘ₗ p.toFun =
      (g2RatParam : RatFunc ℂ) ^ (-e) • p.toFun := by
    have h1 := congrArg
      (drinfeldPow g2RatParam_valid g2RatParam_sq_add_one_ne_zero L ∘ₗ ·)
      (congrArg G2LusModHom.toFun htw_gen)
    rw [G2LusModHom.comp_toFun, ← LinearMap.comp_assoc, hinv_rat, LinearMap.id_comp] at h1
    change p.toFun = drinfeldPow g2RatParam_valid g2RatParam_sq_add_one_ne_zero L ∘ₗ
      ((g2RatParam : RatFunc ℂ) ^ e • p.toFun) at h1
    rw [LinearMap.comp_smul] at h1
    have h2 := congrArg ((g2RatParam : RatFunc ℂ) ^ (-e) • ·) h1
    rw [smul_smul, ← zpow_add₀ g2RatParam.ne_zero, neg_add_cancel, zpow_zero, one_smul] at h2
    exact h2.symm
  have hvR := mem_ratFuncAt_X (g2RootOfUnity k)
  have hviR := mem_ratFuncAt_g2RatParam_inv k
  have hv2R := mem_ratFuncAt_sq_add_one_inv k
  have hφ := evalAt_g2RatParam_eq k
  have hdrM := hasMatEntries_drinfeldPow g2RatParam_valid g2RatParam_sq_add_one_ne_zero
    hvR hviR hv2R L
  have hscM : (g2RatParam : RatFunc ℂ) ^ (-e) ∈ ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_of_mem hvR hviR (mem_laurentSubring_zpow g2RatParam (-e))
  have hdr_spec : drinfeldPow (g2RootOfUnityUnit_valid k)
      (g2RootOfUnityUnit_sq_add_one_ne_zero k) L ∘ₗ (pSpec k hk ν hν).toFun =
      (g2RootOfUnity k) ^ (-e) • (pSpec k hk ν hν).toFun := by
    have hm := mapMat_congr (evalAt (g2RootOfUnity k)) (hdrM.comp hpM) (hpM.smul hscM) hdr_gen
    rw [mapMat_comp (evalAt (g2RootOfUnity k)) hdrM hpM,
      mapMat_drinfeldPow (evalAt (g2RootOfUnity k)) g2RatParam_valid g2RatParam_sq_add_one_ne_zero
        (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
        hvR hviR hv2R hφ L,
      mapMat_smul (evalAt (g2RootOfUnity k)) hscM hpM,
      map_zpow_of_map_v (evalAt (g2RootOfUnity k)) hvR hviR hφ (-e),
      g2RootOfUnityUnit_val] at hm
    exact hm
  have hinv_spec : (twistPowHom (g2RootOfUnityUnit_valid k)
      (g2RootOfUnityUnit_sq_add_one_ne_zero k) L).toFun ∘ₗ
      drinfeldPow (g2RootOfUnityUnit_valid k)
        (g2RootOfUnityUnit_sq_add_one_ne_zero k) L = LinearMap.id := by
    rw [← twistPowHom_inv_toFun]
    exact congrArg G2LusModHom.toFun
      ((balancedOfBraidedPivotal (G2PowCat (g2RootOfUnityUnit k)
        (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k))).twist.inv_hom_id_app
        ⟨L⟩)
  apply G2LusModHom.ext
  have h3 := congrArg
    ((twistPowHom (g2RootOfUnityUnit_valid k)
      (g2RootOfUnityUnit_sq_add_one_ne_zero k) L).toFun ∘ₗ ·) hdr_spec
  rw [← LinearMap.comp_assoc, hinv_spec, LinearMap.id_comp, LinearMap.comp_smul] at h3
  have h4 := congrArg ((g2RootOfUnity k) ^ e • ·) h3
  rw [smul_smul, ← zpow_add₀ (g2RootOfUnity_ne_zero k), add_neg_cancel, zpow_zero, one_smul] at h4
  exact h4.symm

/-- On every alcove weight `p : g2Alcove k`, the ribbon twist acts on `pSpec` by `g2Twist k p`. -/
theorem pSpec_twist_alcove (k : ℕ) (hk : 1 ≤ k) (p : g2Alcove k) :
    (twistPowHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
      (g2LenNat p.1)).comp (pSpec k hk p.1 (by have := p.2; rw [g2LenNat_eq]; omega)) =
      g2Twist k p • pSpec k hk p.1 (by have := p.2; rw [g2LenNat_eq]; omega) := by
  rw [pSpec_twist, ← g2Twist_eq_rootOfUnity_zpow]

/-- Quantum trace of `pSpec` on an alcove weight `p : g2Alcove k` equals `g2QDim k p`. -/
theorem powLeftTrace_pSpec_alcove (k : ℕ) (hk : 1 ≤ k) (p : g2Alcove k) :
    powLeftTrace (g2RootOfUnityUnit k)
      (pSpec k hk p.1 (by have := p.2; rw [g2LenNat_eq]; omega)).toFun =
      (g2QDim k p : ℂ) := by
  have hlen : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq]; omega
  have hM := g2IrredSubmod_hasMatEntries k hk p.1 hlen
  have hm := map_powLeftTrace (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k) (g2IrredSubmod p.1).proj.toFun hM
  rw [pSpec, G2LusModHom.mapMat_toFun, ← hm]
  have hsub : (⟨powLeftTrace g2RatParam (g2IrredSubmod p.1).proj.toFun,
      powLeftTrace_mem (mem_ratFuncAt_X (g2RootOfUnity k))
        (mem_ratFuncAt_g2RatParam_inv k) hM⟩ : ratFuncAt (g2RootOfUnity k)) =
      ⟨g2WeylDim p.1, g2WeylDim_mem_ratFuncAt k p.1⟩ :=
    Subtype.ext (g2WeylDim_eq_trace p.1).symm
  rw [hsub, evalAt_g2WeylDim_alcove]

/-- Quantum trace of `pSpec` vanishes on the affine wall `g2LenNat ν = k + 1`. -/
theorem powLeftTrace_pSpec_wall (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hwall : g2LenNat ν = k + 1) :
    powLeftTrace (g2RootOfUnityUnit k) (pSpec k hk ν (le_of_eq hwall)).toFun = 0 := by
  have hM := g2IrredSubmod_hasMatEntries k hk ν (le_of_eq hwall)
  have hm := map_powLeftTrace (evalAt (g2RootOfUnity k))
    (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k) (g2IrredSubmod ν).proj.toFun hM
  rw [pSpec, G2LusModHom.mapMat_toFun, ← hm]
  have hsub : (⟨powLeftTrace g2RatParam (g2IrredSubmod ν).proj.toFun,
      powLeftTrace_mem (mem_ratFuncAt_X (g2RootOfUnity k))
        (mem_ratFuncAt_g2RatParam_inv k) hM⟩ : ratFuncAt (g2RootOfUnity k)) =
      ⟨g2WeylDim ν, g2WeylDim_mem_ratFuncAt k ν⟩ :=
    Subtype.ext (g2WeylDim_eq_trace ν).symm
  rw [hsub, evalAt_g2WeylDim_wall k ν hwall]

/-- Hopf-link scalar of `pSpec` on alcove weights `p, q : g2Alcove k` equals `g2SMatrix k p q`. -/
theorem hopfLinkPow_pSpec_alcove (k : ℕ) (hk : 1 ≤ k) (p q : g2Alcove k) :
    G2PowCat.hopfLinkPow (hv := g2RootOfUnityUnit_valid k)
      (hv2 := g2RootOfUnityUnit_sq_add_one_ne_zero k)
      (pSpec k hk p.1 (by have := p.2; rw [g2LenNat_eq]; omega))
      (pSpec k hk q.1 (by have := q.2; rw [g2LenNat_eq]; omega)) =
      g2SMatrix k p q := by
  have hp_len : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq]; omega
  have hq_len : g2LenNat q.1 ≤ k + 1 := by have := q.2; rw [g2LenNat_eq]; omega
  have hpM := g2IrredSubmod_hasMatEntries k hk p.1 hp_len
  have hqM := g2IrredSubmod_hasMatEntries k hk q.1 hq_len
  have hm := map_hopfLinkPow (evalAt (g2RootOfUnity k))
    g2RatParam_valid g2RatParam_sq_add_one_ne_zero
    (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
    (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
    (evalAt_g2RatParam_eq k) (g2IrredSubmod p.1).proj (g2IrredSubmod q.1).proj hpM hqM
  rw [pSpec, pSpec, ← hm]
  have hsub : (⟨G2PowCat.hopfLinkPow (hv := g2RatParam_valid)
        (hv2 := g2RatParam_sq_add_one_ne_zero)
        (g2IrredSubmod p.1).proj (g2IrredSubmod q.1).proj,
      hopfLinkPow_mem g2RatParam_valid g2RatParam_sq_add_one_ne_zero
        (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k) hpM hqM⟩ :
      ratFuncAt (g2RootOfUnity k)) =
      ⟨g2HopfLink p.1 q.1, g2HopfLink_mem_ratFuncAt k p.1 q.1⟩ :=
    Subtype.ext (g2HopfLink_eq_hopf p.1 q.1).symm
  rw [hsub, evalAt_g2HopfLink_alcove]

private lemma trace_wtProj_gen_eq_one {n : ℕ} {ν : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n ν U) :
    LinearMap.trace (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ)
      (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ U.proj.toFun) = 1 := by
  obtain ⟨f, g, _, _, hgf, hfg⟩ := isHWIrred_iso hU (g2IrredSubmod_isHWIrred ν)
  have hU_eq : U.proj.toFun = g.toFun ∘ₗ f.toFun := congrArg G2LusModHom.toFun hgf.symm
  have hV_eq : (g2IrredSubmod ν).proj.toFun = f.toFun ∘ₗ g.toFun :=
    congrArg G2LusModHom.toFun hfg.symm
  rw [hU_eq, ← LinearMap.comp_assoc, linearTrace_comp_comm, ← LinearMap.comp_assoc,
    f.map_wtProj ((ν.1 : ℤ), (ν.2 : ℤ)), LinearMap.comp_assoc, ← hV_eq]
  rw [linearMap_trace_eq_sum_single]
  have hsum : (∑ a : g2FundPowIdx (g2LenNat ν),
      (g2WtProj (g2LenNat ν) ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ (g2IrredSubmod ν).proj.toFun)
        (Pi.single a 1) a) =
      ∑ a : g2FundPowIdx (g2LenNat ν),
        if g2PowWt a = ((ν.1 : ℤ), (ν.2 : ℤ)) then
          (g2IrredSubmod ν).proj.toFun (Pi.single a 1) a
        else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [LinearMap.comp_apply, g2WtProj_apply]
  rw [hsum, sum_proj_diag_wt_eq_wtMult, g2IrredWtMult_self, Nat.cast_one]

/-- Specialization preserves weight-projection trace `1` from `RatFunc ℂ` to `ℂ`. -/
lemma trace_wtProj_spec_of_one (k n : ℕ) (ν : ℕ × ℕ)
    (p : G2LusModHom g2RatParam n n)
    (hp : HasMatEntries (ratFuncAt (g2RootOfUnity k)) p.toFun)
    (htr : LinearMap.trace (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ)
      (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ p.toFun) = 1) :
    LinearMap.trace ℂ (g2FundPowIdx n → ℂ)
      (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ
        (p.mapMat (evalAt (g2RootOfUnity k))
          (mem_ratFuncAt_X (g2RootOfUnity k)) (mem_ratFuncAt_g2RatParam_inv k)
          (evalAt_g2RatParam_eq k) hp).toFun) = 1 := by
  have hw := hasMatEntries_g2WtProj (F := RatFunc ℂ) (ratFuncAt (g2RootOfUnity k)) n
    ((ν.1 : ℤ), (ν.2 : ℤ))
  have hm := map_linearTrace (evalAt (g2RootOfUnity k))
    (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ p.toFun) (hw.comp hp)
  rw [mapMat_comp (evalAt (g2RootOfUnity k)) hw hp, mapMat_g2WtProj] at hm
  rw [G2LusModHom.mapMat_toFun, ← hm]
  have hsub : (⟨LinearMap.trace (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ)
      (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ p.toFun), linearTrace_mem (hw.comp hp)⟩ :
      ratFuncAt (g2RootOfUnity k)) = 1 := Subtype.ext htr
  rw [hsub, map_one]

/-- The highest-weight space `P_{g2LenNat ν}[ν]` of `pSpec k hk ν hν` has trace `1`. -/
theorem trace_wtProj_pSpec (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1) :
    LinearMap.trace ℂ (g2FundPowIdx (g2LenNat ν) → ℂ)
      (g2WtProj (g2LenNat ν) ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ (pSpec k hk ν hν).toFun) = 1 :=
  trace_wtProj_spec_of_one k (g2LenNat ν) ν (g2IrredSubmod ν).proj
    (g2IrredSubmod_hasMatEntries k hk ν hν)
    (trace_wtProj_gen_eq_one (g2IrredSubmod_isHWIrred ν))

/-- The highest-weight space `P_{g2LenNat μ + 1}[ν]` of `pSpecPieri` has trace `1`. -/
theorem trace_wtProj_pSpecPieri (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ) (hμ : g2LenNat μ ≤ k)
    (ν : ℕ × ℕ) (hν : ν ∈ g2PieriWeights μ) :
    LinearMap.trace ℂ (g2FundPowIdx (g2LenNat μ + 1) → ℂ)
      (g2WtProj (g2LenNat μ + 1) ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ
        (pSpecPieri k hk μ hμ ν hν).toFun) = 1 :=
  trace_wtProj_spec_of_one k (g2LenNat μ + 1) ν
    ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj
    (submodTensorV_isotypic_hasMatEntries k hk μ hμ hν)
    (trace_wtProj_gen_eq_one
      (submodTensorV_isotypic_irred_of_mem (g2IrredSubmod_isHWIrred μ) hν))

/-! ### 3. Orthogonality, Highest-Weight Detection, and Schur's Lemma at `v₀` -/

/-- Orthogonality of closed-alcove eigenspaces at `v₀`: any morphism between distinct closed-alcove
`(C₁, C₂)` eigenspaces vanishes. -/
theorem hom_eq_zero_of_ne_char (k : ℕ) (hk : 1 ≤ k) {m n : ℕ}
    {μ ν : ℕ × ℕ} (hμ : g2LenNat μ ≤ k + 1) (hν : g2LenNat ν ≤ k + 1) (hne : μ ≠ ν)
    {q₁ : G2LusModHom (g2RootOfUnityUnit k) m m}
    {q₂ : G2LusModHom (g2RootOfUnityUnit k) n n}
    (hq₁1 : (g2Char1SpecHom k m).comp q₁ = g2Char1 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) • q₁)
    (hq₁2 : (g2Char2SpecHom k hk m).comp q₁ =
      g2Char2 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) • q₁)
    (hq₂1 : (g2Char1SpecHom k n).comp q₂ = g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • q₂)
    (hq₂2 : (g2Char2SpecHom k hk n).comp q₂ =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • q₂)
    (f : G2LusModHom (g2RootOfUnityUnit k) m n) :
    q₂.comp (f.comp q₁) = 0 := by
  by_contra hnz
  set g := q₂.comp (f.comp q₁)
  have h1 : g2Char1 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) • g =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • g := by
    have hL : (g2Char1SpecHom k n).comp g =
        g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • g := by
      dsimp only [g]
      rw [← G2LusModHom.comp_assoc, hq₂1]
      rfl
    have hR : (g2Char1SpecHom k n).comp g =
        g2Char1 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) • g := by
      rw [← g2Char1SpecHom_natural k g]
      apply G2LusModHom.ext
      refine LinearMap.ext fun u ↦ ?_
      change q₂.toFun (f.toFun (q₁.toFun ((g2Char1SpecHom k m).toFun u))) = _
      have hnat := congrArg (fun h ↦ h.toFun u) (g2Char1SpecHom_natural k q₁)
      rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun,
        LinearMap.comp_apply, LinearMap.comp_apply] at hnat
      rw [hnat]
      have hq := congrArg (fun h ↦ h.toFun u) hq₁1
      rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hq
      rw [hq]
      simp [map_smul]; rfl
    exact hR.symm.trans hL
  have h2 : g2Char2 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) • g =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • g := by
    have hL : (g2Char2SpecHom k hk n).comp g =
        g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • g := by
      dsimp only [g]
      rw [← G2LusModHom.comp_assoc, hq₂2]
      rfl
    have hR : (g2Char2SpecHom k hk n).comp g =
        g2Char2 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) • g := by
      rw [← g2Char2SpecHom_natural k hk g]
      apply G2LusModHom.ext
      refine LinearMap.ext fun u ↦ ?_
      change q₂.toFun (f.toFun (q₁.toFun ((g2Char2SpecHom k hk m).toFun u))) = _
      have hnat := congrArg (fun h ↦ h.toFun u) (g2Char2SpecHom_natural k hk q₁)
      rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun,
        LinearMap.comp_apply, LinearMap.comp_apply] at hnat
      rw [hnat]
      have hq := congrArg (fun h ↦ h.toFun u) hq₁2
      rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hq
      rw [hq]
      simp [map_smul]; rfl
    exact hR.symm.trans hL
  have hc1 : g2Char1 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) :=
    smul_left_injective ℂ hnz h1
  have hc2 : g2Char2 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) :=
    smul_left_injective ℂ hnz h2
  exact hne (g2Char_pair_inj_on_closedAlcove k hμ hν hc1 hc2)

/-- Highest-weight detection at `v₀`: if `f : P_m → P_n` (`n ≤ k + 1`) lands in the `(C₁, C₂)`
eigenspace of a closed-alcove weight `ν` (`g2LenNat ν ≤ k + 1`) and kills the `ν`-weight component,
then `f = 0`. -/
theorem lusModHom_eq_zero_of_wtProj_zero (k : ℕ) (hk : 1 ≤ k) {m n : ℕ} (hn : n ≤ k + 1)
    {ν : ℕ × ℕ} (hν : g2LenNat ν ≤ k + 1)
    (f : G2LusModHom (g2RootOfUnityUnit k) m n)
    (hc1 : (g2Char1SpecHom k n).comp f = g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • f)
    (hc2 : (g2Char2SpecHom k hk n).comp f =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • f)
    (hzero : g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ f.toFun = 0) :
    f = 0 := by
  classical
  by_contra hfnz
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : g2FundPowIdx m → ℂ, f.toFun u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hfnz (G2LusModHom.ext (LinearMap.ext hall))
  let wts : Finset (ℤ × ℤ) :=
    (Finset.univ.image (g2PowWt (n := n))).filter fun w ↦
      ∃ u : g2FundPowIdx m → ℂ, g2WtProj n w (f.toFun u) ≠ 0
  have hwts_ne : wts.Nonempty := by
    have hsum : ∑ w ∈ Finset.univ.image (g2PowWt (n := n)),
        g2WtProj n w (f.toFun u₀) ≠ 0 := by
      rwa [wt_sum_eq_field]
    obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ Finset.univ.image (g2PowWt (n := n)),
        g2WtProj n w (f.toFun u₀) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsum (Finset.sum_eq_zero hall)
    exact ⟨w, Finset.mem_filter.mpr ⟨hw_mem, u₀, hw_ne⟩⟩
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := Finset.exists_max_image wts g2Height hwts_ne
  obtain ⟨_, u, hx0⟩ := Finset.mem_filter.mp hw₀_mem
  let x : g2FundPowIdx n → ℂ := g2WtProj n w₀ (f.toFun u)
  have hx_eq : x = f.toFun (g2WtProj m w₀ u) := by
    change g2WtProj n w₀ (f.toFun u) = f.toFun (g2WtProj m w₀ u)
    exact congrArg (fun L ↦ L u) (f.map_wtProj w₀).symm
  have hx_wt : ∀ p, x p ≠ 0 → g2PowWt p = w₀ := by
    intro p hp
    simp only [x, g2WtProj_apply] at hp
    by_contra hne
    simp only [hne, ↓reduceIte] at hp
    exact hp rfl
  have hxE : ∀ (i : Fin 2) (r : ℕ), 0 < r →
      divPowE (g2RootOfUnityUnit k) n i r x = 0 := by
    intro i r hr
    by_contra hEx0
    have hEx_wt : ∀ p, divPowE (g2RootOfUnityUnit k) n i r x p ≠ 0 →
        g2PowWt p = w₀ + (r : ℤ) • g2SimpleRoot i := by
      intro p hp
      have hexp : x = ∑ b : g2FundPowIdx n, x b • Pi.single b 1 := by
        funext b; simp [Pi.single_apply]
      rw [hexp, map_sum, Finset.sum_apply] at hp
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
      have h1 := divPowE_wt (g2RootOfUnityUnit k) i n r p b (right_ne_zero_of_mul hb)
      rw [hx_wt b (left_ne_zero_of_mul hb)] at h1
      exact h1
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, divPowE (g2RootOfUnityUnit k) n i r x p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hEx0 (funext hall)
    have hEx_range : divPowE (g2RootOfUnityUnit k) n i r x =
        f.toFun (divPowE (g2RootOfUnityUnit k) m i r (g2WtProj m w₀ u)) := by
      rw [hx_eq]
      exact (congrArg (fun L ↦ L (g2WtProj m w₀ u)) (f.map_divPowE i r)).symm
    have hEx_proj : g2WtProj n (w₀ + (r : ℤ) • g2SimpleRoot i)
        (divPowE (g2RootOfUnityUnit k) n i r x) =
        divPowE (g2RootOfUnityUnit k) n i r x := by
      funext p
      rw [g2WtProj_apply]
      by_cases hp : divPowE (g2RootOfUnityUnit k) n i r x p = 0
      · simp [hp]
      · rw [hEx_wt p hp]; simp
    have hmem_wts : w₀ + (r : ℤ) • g2SimpleRoot i ∈ wts := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨p₀, Finset.mem_univ p₀, hEx_wt p₀ hp₀⟩,
          divPowE (g2RootOfUnityUnit k) m i r (g2WtProj m w₀ u), ?_⟩
      rw [← hEx_range, hEx_proj]
      exact hEx0
    have hle := hw₀_max (w₀ + (r : ℤ) • g2SimpleRoot i) hmem_wts
    have hht_smul : g2Height ((r : ℤ) • g2SimpleRoot i) = (r : ℤ) * g2Height (g2SimpleRoot i) := by
      simp only [g2Height_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [g2Height_add, hht_smul] at hle
    have hpos : 0 < g2Height (g2SimpleRoot i) := by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, g2SimpleRoot_zero, g2SimpleRoot_one, g2Height_eq] <;>
        norm_num
    have hrpos : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr hr
    have hmul : 0 < (r : ℤ) * g2Height (g2SimpleRoot i) := mul_pos hrpos hpos
    omega
  have hsing : IsLusSingular (g2RootOfUnityUnit k) w₀ x := ⟨hx0, hx_wt, hxE⟩
  have hdom := isLusSingular_dominant_at_rootOfUnity k n w₀ x hsing
  let η : ℕ × ℕ := (w₀.1.toNat, w₀.2.toNat)
  have hw₀_eq : w₀ = ((η.1 : ℤ), (η.2 : ℤ)) :=
    Prod.ext (Int.toNat_of_nonneg hdom.1).symm (Int.toNat_of_nonneg hdom.2).symm
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : g2FundPowIdx n, x p₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (funext hall)
  have hη_len : g2LenNat η ≤ k + 1 := by
    have hp_len := g2PowWt_len_le p₁
    rw [hx_wt p₁ hp₁, hw₀_eq, g2Len_natPair] at hp_len
    omega
  have hx_c1 : g2Char1 (g2RootOfUnity k) ((η.1 : ℤ), (η.2 : ℤ)) • x =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • x := by
    rw [← hw₀_eq, ← g2Char1SpecHom_singular k n hsing, hx_eq]
    exact congrArg (fun h ↦ h.toFun (g2WtProj m w₀ u)) hc1
  have hx_c2 : g2Char2 (g2RootOfUnity k) ((η.1 : ℤ), (η.2 : ℤ)) • x =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • x := by
    rw [← hw₀_eq, ← g2Char2SpecHom_singular k hk n hsing, hx_eq]
    exact congrArg (fun h ↦ h.toFun (g2WtProj m w₀ u)) hc2
  have hη_eq : η = ν := g2Char_pair_inj_on_closedAlcove k hη_len hν
    (smul_left_injective ℂ hx0 hx_c1) (smul_left_injective ℂ hx0 hx_c2)
  have hxz : x = 0 := by
    change g2WtProj n w₀ (f.toFun u) = 0
    rw [hw₀_eq, hη_eq]
    exact congrArg (fun L ↦ L u) hzero
  exact hx0 hxz

/-- An idempotent `G2LusModHom` whose weight-`μ` projection has trace `1` has one-dimensional
weight-`μ` range spanned by a single nonzero vector. -/
lemma idemp_wtProj_finrank_one {k n : ℕ} {μ : ℤ × ℤ}
    {q : G2LusModHom (g2RootOfUnityUnit k) n n}
    (hq : q.comp q = q)
    (htr : LinearMap.trace ℂ (g2FundPowIdx n → ℂ) (g2WtProj n μ ∘ₗ q.toFun) = 1) :
    ∃ x : g2FundPowIdx n → ℂ,
      x ∈ LinearMap.range (g2WtProj n μ ∘ₗ q.toFun) ∧ x ≠ 0 ∧
      LinearMap.range (g2WtProj n μ ∘ₗ q.toFun) = Submodule.span ℂ {x} := by
  let e : Module.End ℂ (g2FundPowIdx n → ℂ) := g2WtProj n μ ∘ₗ q.toFun
  have he_idemp : IsIdempotentElem e := by
    have hww : g2WtProj (F := ℂ) n μ ∘ₗ g2WtProj n μ = g2WtProj n μ := by
      refine LinearMap.ext fun y ↦ funext fun p ↦ ?_
      simp only [LinearMap.comp_apply, g2WtProj_apply]
      split_ifs <;> rfl
    have hqq : q.toFun ∘ₗ q.toFun = q.toFun := congrArg G2LusModHom.toFun hq
    have hcomm : q.toFun ∘ₗ g2WtProj n μ = g2WtProj n μ ∘ₗ q.toFun := q.map_wtProj μ
    change (g2WtProj n μ ∘ₗ q.toFun) ∘ₗ (g2WtProj n μ ∘ₗ q.toFun) = g2WtProj n μ ∘ₗ q.toFun
    calc (g2WtProj n μ ∘ₗ q.toFun) ∘ₗ (g2WtProj n μ ∘ₗ q.toFun)
        = g2WtProj n μ ∘ₗ (q.toFun ∘ₗ g2WtProj n μ) ∘ₗ q.toFun := by simp [LinearMap.comp_assoc]
      _ = g2WtProj n μ ∘ₗ (g2WtProj n μ ∘ₗ q.toFun) ∘ₗ q.toFun := by rw [hcomm]
      _ = (g2WtProj n μ ∘ₗ g2WtProj n μ) ∘ₗ (q.toFun ∘ₗ q.toFun) := by simp [LinearMap.comp_assoc]
      _ = g2WtProj n μ ∘ₗ q.toFun := by rw [hww, hqq]
  have htr_eq := (LinearMap.IsIdempotentElem.isProj_range e he_idemp).trace
  rw [htr] at htr_eq
  have hrk : Module.finrank ℂ (LinearMap.range e) = 1 := by
    simpa using htr_eq.symm
  obtain ⟨b⟩ := (finrank_eq_one_iff (K := ℂ) (V := LinearMap.range e) Unit).mp hrk
  refine ⟨(b ()).1, (b ()).2, Subtype.coe_ne_coe.mpr (b.ne_zero ()), ?_⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b ()).2))
  intro y hy
  rw [Submodule.mem_span_singleton]
  refine ⟨b.repr ⟨y, hy⟩ (), ?_⟩
  have hlin : ∑ i : Unit, (b.repr ⟨y, hy⟩ i) • b i = ⟨y, hy⟩ := b.sum_repr ⟨y, hy⟩
  rw [Fintype.sum_unique] at hlin
  exact congrArg Subtype.val hlin

/-- **Root-of-Unity Schur's Lemma**: if `q : P_n → P_n` (`n ≤ k + 1`) is an idempotent in the
`(C₁, C₂)` eigenspace of a closed-alcove weight `ν` with `trace (g2WtProj n ν ∘ₗ q) = 1`, then
every `f` satisfying `q ∘ f = f` and `f ∘ q = f` is a scalar multiple of `q`. -/
theorem end_eq_smul_of_wtMult_one (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : n ≤ k + 1)
    {ν : ℕ × ℕ} (hν : g2LenNat ν ≤ k + 1)
    (q : G2LusModHom (g2RootOfUnityUnit k) n n) (hq : q.comp q = q)
    (hc1 : (g2Char1SpecHom k n).comp q = g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • q)
    (hc2 : (g2Char2SpecHom k hk n).comp q =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • q)
    (htr : LinearMap.trace ℂ (g2FundPowIdx n → ℂ)
      (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ q.toFun) = 1)
    (f : G2LusModHom (g2RootOfUnityUnit k) n n)
    (hl : q.comp f = f) (hr : f.comp q = f) :
    ∃ c : ℂ, f = c • q := by
  obtain ⟨x, hx_mem, _, hspan⟩ := idemp_wtProj_finrank_one hq htr
  have hfx_mem : f.toFun x ∈ LinearMap.range (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ q.toFun) := by
    obtain ⟨z, rfl⟩ := hx_mem
    refine ⟨f.toFun z, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    have h1 := congrArg (fun L ↦ L (q.toFun z)) (f.map_wtProj ((ν.1 : ℤ), (ν.2 : ℤ)))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    rw [h1]
    have h2 : q.toFun (f.toFun z) = f.toFun (q.toFun z) := by
      have hl' := congrArg (fun h ↦ h.toFun z) hl
      have hr' := congrArg (fun h ↦ h.toFun z) hr
      exact hl'.trans hr'.symm
    rw [h2]
  rw [hspan, Submodule.mem_span_singleton] at hfx_mem
  obtain ⟨c, hc⟩ := hfx_mem
  refine ⟨c, ?_⟩
  apply sub_eq_zero.mp
  refine lusModHom_eq_zero_of_wtProj_zero k hk hn hν (f - c • q) ?_ ?_ ?_
  · apply G2LusModHom.ext; refine LinearMap.ext fun u ↦ ?_
    have h1 : (g2Char1SpecHom k n).comp f =
        g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • f := by
      rw [← hl, ← G2LusModHom.comp_assoc, hc1]; rfl
    change (g2Char1SpecHom k n).toFun (f.toFun u - c • q.toFun u) =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • (f.toFun u - c • q.toFun u)
    rw [map_sub, map_smul]
    have h1u := congrArg (fun h ↦ h.toFun u) h1
    have hcu := congrArg (fun h ↦ h.toFun u) hc1
    rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at h1u hcu
    rw [h1u, hcu]
    change g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • f.toFun u -
      c • (g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • q.toFun u) = _
    rw [smul_sub, smul_comm]
  · apply G2LusModHom.ext; refine LinearMap.ext fun u ↦ ?_
    have h2 : (g2Char2SpecHom k hk n).comp f =
        g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • f := by
      rw [← hl, ← G2LusModHom.comp_assoc, hc2]; rfl
    change (g2Char2SpecHom k hk n).toFun (f.toFun u - c • q.toFun u) =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • (f.toFun u - c • q.toFun u)
    rw [map_sub, map_smul]
    have h2u := congrArg (fun h ↦ h.toFun u) h2
    have hcu := congrArg (fun h ↦ h.toFun u) hc2
    rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at h2u hcu
    rw [h2u, hcu]
    change g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • f.toFun u -
      c • (g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)) • q.toFun u) = _
    rw [smul_sub, smul_comm]
  · refine LinearMap.ext fun u ↦ ?_
    have hmem : g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) (q.toFun u) ∈
        LinearMap.range (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) ∘ₗ q.toFun) := ⟨u, rfl⟩
    rw [hspan, Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have hfu : g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) (f.toFun u) =
        f.toFun (g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) (q.toFun u)) := by
      have hcomm := congrArg (fun L ↦ L (q.toFun u)) (f.map_wtProj ((ν.1 : ℤ), (ν.2 : ℤ)))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
      have hfq := congrArg (fun h ↦ h.toFun u) hr
      rw [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hfq
      rw [← hfq, hcomm]
    change g2WtProj n ((ν.1 : ℤ), (ν.2 : ℤ)) (f.toFun u - c • q.toFun u) = 0
    rw [map_sub, map_smul, hfu, ← ht, map_smul, ← hc, smul_comm, sub_self]

/-- Schur's lemma specialized to `pSpec k hk ν hν`. -/
theorem pSpec_end_span (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1)
    (f : G2LusModHom (g2RootOfUnityUnit k) (g2LenNat ν) (g2LenNat ν))
    (hl : (pSpec k hk ν hν).comp f = f) (hr : f.comp (pSpec k hk ν hν) = f) :
    ∃ c : ℂ, f = c • pSpec k hk ν hν :=
  end_eq_smul_of_wtMult_one k hk hν hν (pSpec k hk ν hν) (pSpec_comp_self k hk ν hν)
    (pSpec_char1 k hk ν hν) (pSpec_char2 k hk ν hν) (trace_wtProj_pSpec k hk ν hν) f hl hr

/-- Orthogonality of `pSpec` for distinct weights in the closed alcove. -/
theorem pSpec_hom_zero_of_ne (k : ℕ) (hk : 1 ≤ k) {μ ν : ℕ × ℕ}
    (hμ : g2LenNat μ ≤ k + 1) (hν : g2LenNat ν ≤ k + 1) (hne : μ ≠ ν)
    (f : G2LusModHom (g2RootOfUnityUnit k) (g2LenNat μ) (g2LenNat ν)) :
    (pSpec k hk ν hν).comp (f.comp (pSpec k hk μ hμ)) = 0 :=
  hom_eq_zero_of_ne_char k hk hμ hν hne
    (pSpec_char1 k hk μ hμ) (pSpec_char2 k hk μ hμ)
    (pSpec_char1 k hk ν hν) (pSpec_char2 k hk ν hν) f

end TiltingCat

end G2Quantum

end CategoryTheory
