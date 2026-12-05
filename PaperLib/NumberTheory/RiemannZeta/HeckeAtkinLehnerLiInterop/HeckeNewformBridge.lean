module

public import TauCeti.NumberTheory.HeckeRing.GL2.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma0
public import PaperLib.NumberTheory.ModularForms.DimensionTrace.AtkinLehnerLi

import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.CongruenceSplit
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CosetMap
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Elem
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.DoubleCoset
import TauCeti.NumberTheory.HeckeRing.GL2.Recurrence
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Hecke
import TauCeti.NumberTheory.ModularForms.AtkinLehner.LevelRaise
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Stability
import TauCeti.NumberTheory.ModularForms.Newforms.Basic
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# GL2 Hecke Ring, Atkin–Lehner Involutions, and Newform Decomposition Bridge

Formalization under standard Lean axioms unifying `HeckeRing.GL2.{heckeTDiag, heckeTScalar, heckeT}`
with the $\Gamma_0(N)$ Hecke ring, raw and normalized Atkin–Lehner operators on $M_k(\Gamma_0(N))$
and $S_k(\Gamma_0(N))$, and the Atkin–Lehner–Li old/new decomposition:
- `normalizedAtkinLehner_involution_eigenspace`: $\pm 1$ eigenspace splitting on
  $S_k^{\mathrm{new}}(\Gamma_0(N))$, projections, Fricke specialization, and root-number signs.
- `heckeGamma0ToLevelOne` / `heckeLevelOneToGamma0`: $\mathbb{Z}$-linear bridge between
  $\mathbb{T}(\Delta_0(N), \Gamma_0(N))$ and `IntegralHeckeRing 2` (`heckeTCompositeGamma0` vs.
  `heckeT`).
- `heckeRingHomGamma0ModularForm`, `heckeRingHomGamma0CuspForm`,
  `heckeT_commutes_coprime_atkinLehner`: $\Gamma_0(N)$ Hecke actions and Atkin–Lehner commutation.
- `levelRaiseSwapDivisor`, `levelRaise_intertwines_atkinLehner_swap`: divisor swap & $V_e g$.
- `cuspFormsNew_atkinLehner_stable`, `normalizedAtkinLehnerNewEquiv`: new/old stability &
  witnesses.
-/

public section

namespace NumberTheory.AtkinLehnerEtaInterop

open CongruenceSubgroup HeckeRing.GLn HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup
  ModularForm UpperHalfPlane
open scoped HeckeCosetModule MatrixGroups ModularForm Pointwise TauCeti.ExactDivisor

/-! ### 1. Normalized Atkin–Lehner Involution Eigenspaces and Fricke Root-Number Signs -/
private lemma involution_half_decomp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Module.End ℂ V) (hW : Function.Involutive W) (f : V) :
    f = (1 / 2 : ℂ) • (f + W f) + (1 / 2 : ℂ) • (f - W f) ∧
      (1 / 2 : ℂ) • (f + W f) ∈ Module.End.eigenspace W 1 ∧
      (1 / 2 : ℂ) • (f - W f) ∈ Module.End.eigenspace W (-1) :=
  ⟨by rw [← smul_add, show f + W f + (f - W f) = (2 : ℂ) • f by rw [two_smul]; abel,
        smul_smul]; norm_num,
   by rw [Module.End.mem_eigenspace_iff, one_smul, map_smul, map_add, hW f, add_comm],
   by rw [Module.End.mem_eigenspace_iff, neg_one_smul, map_smul, map_sub, hW f, ← smul_neg,
        neg_sub]⟩

/-- The $\pm 1$ eigenspaces of `normalizedAtkinLehnerNewEnd` are complementary in
$S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
theorem normalizedAtkinLehner_involution_eigenspace {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    IsCompl (Module.End.eigenspace (ModularForm.normalizedAtkinLehnerNewEnd hd k) 1)
      (Module.End.eigenspace (ModularForm.normalizedAtkinLehnerNewEnd hd k) (-1)) :=
  TauCeti.isCompl_eigenspace_one_neg_one (isUnit_iff_ne_zero.mpr two_ne_zero)
    (ModularForm.normalizedAtkinLehnerNewEnd_involutive hd k)

/-- Explicit projection decomposition in $S_k^{\mathrm{new}}(\Gamma_0(N))$ into $\pm 1$
Atkin–Lehner eigencomponents. -/
theorem normalizedAtkinLehnerNewEnd_decomp {N d : ℕ} (hd : d ∥ N) (k : ℤ)
    (f : ModularForm.cuspFormsNewGamma0 N k) :
    f = (1 / 2 : ℂ) • (f + ModularForm.normalizedAtkinLehnerNewEnd hd k f) +
        (1 / 2 : ℂ) • (f - ModularForm.normalizedAtkinLehnerNewEnd hd k f) ∧
      (1 / 2 : ℂ) • (f + ModularForm.normalizedAtkinLehnerNewEnd hd k f) ∈
        Module.End.eigenspace (ModularForm.normalizedAtkinLehnerNewEnd hd k) 1 ∧
      (1 / 2 : ℂ) • (f - ModularForm.normalizedAtkinLehnerNewEnd hd k f) ∈
        Module.End.eigenspace (ModularForm.normalizedAtkinLehnerNewEnd hd k) (-1) :=
  involution_half_decomp _ (ModularForm.normalizedAtkinLehnerNewEnd_involutive hd k) f

/-- Complementary $\pm 1$ eigenspaces of `normalizedAtkinLehnerOperatorCuspEquiv`. -/
theorem normalizedAtkinLehnerOperatorCuspEquiv_eigenspace_isCompl {N Q : ℕ} (h : Q ∥ N) (k : ℤ) :
    IsCompl (Module.End.eigenspace (h.normalizedAtkinLehnerOperatorCuspEquiv k).toLinearMap 1)
      (Module.End.eigenspace (h.normalizedAtkinLehnerOperatorCuspEquiv k).toLinearMap (-1)) := by
  rw [show (h.normalizedAtkinLehnerOperatorCuspEquiv k).toLinearMap =
      h.normalizedAtkinLehnerOperatorCusp k from LinearMap.ext <|
    h.normalizedAtkinLehnerOperatorCuspEquiv_apply k]
  exact h.isCompl_eigenspace_normalizedAtkinLehnerOperatorCusp k

/-- Complementary $\pm 1$ eigenspaces of `normalizedAtkinLehnerOperatorEquiv`. -/
theorem normalizedAtkinLehnerOperatorEquiv_eigenspace_isCompl {N Q : ℕ} (h : Q ∥ N) (k : ℤ) :
    IsCompl (Module.End.eigenspace (h.normalizedAtkinLehnerOperatorEquiv k).toLinearMap 1)
      (Module.End.eigenspace (h.normalizedAtkinLehnerOperatorEquiv k).toLinearMap (-1)) := by
  rw [show (h.normalizedAtkinLehnerOperatorEquiv k).toLinearMap =
      h.normalizedAtkinLehnerOperator k from LinearMap.ext <|
    h.normalizedAtkinLehnerOperatorEquiv_apply k]
  exact h.isCompl_eigenspace_normalizedAtkinLehnerOperator k

/-- Explicit $\pm 1$ eigenspace projection decomposition on full $S_k(\Gamma_0(N))$. -/
theorem normalizedAtkinLehnerOperatorCusp_decomp {N Q : ℕ} (h : Q ∥ N) (k : ℤ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    f = (1 / 2 : ℂ) • (f + h.normalizedAtkinLehnerOperatorCusp k f) +
        (1 / 2 : ℂ) • (f - h.normalizedAtkinLehnerOperatorCusp k f) ∧
      (1 / 2 : ℂ) • (f + h.normalizedAtkinLehnerOperatorCusp k f) ∈
        Module.End.eigenspace (h.normalizedAtkinLehnerOperatorCusp k) 1 ∧
      (1 / 2 : ℂ) • (f - h.normalizedAtkinLehnerOperatorCusp k f) ∈
        Module.End.eigenspace (h.normalizedAtkinLehnerOperatorCusp k) (-1) :=
  involution_half_decomp _ (h.normalizedAtkinLehnerOperatorCusp_involutive k) f

/-- Explicit $\pm 1$ eigenspace projection decomposition on full $M_k(\Gamma_0(N))$. -/
theorem normalizedAtkinLehnerOperator_decomp {N Q : ℕ} (h : Q ∥ N) (k : ℤ)
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    f = (1 / 2 : ℂ) • (f + h.normalizedAtkinLehnerOperator k f) +
        (1 / 2 : ℂ) • (f - h.normalizedAtkinLehnerOperator k f) ∧
      (1 / 2 : ℂ) • (f + h.normalizedAtkinLehnerOperator k f) ∈
        Module.End.eigenspace (h.normalizedAtkinLehnerOperator k) 1 ∧
      (1 / 2 : ℂ) • (f - h.normalizedAtkinLehnerOperator k f) ∈
        Module.End.eigenspace (h.normalizedAtkinLehnerOperator k) (-1) :=
  involution_half_decomp _ (h.normalizedAtkinLehnerOperator_involutive k) f

/-- At $Q = N$, `hN.atkinLehnerOperator` agrees with the Fricke `TauCeti.atkinLehnerOperator`. -/
theorem atkinLehnerOperator_fricke_eq {N : ℕ} (hN : N ∥ N) (k : ℤ)
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    hN.atkinLehnerOperator k f =
      TauCeti.atkinLehnerOperator hN.pos dvd_rfl TauCeti.isAtkinLehnerMatrix_fricke k f :=
  hN.atkinLehnerOperator_eq TauCeti.isAtkinLehnerMatrix_fricke f

/-- At $Q = N$, `hN.atkinLehnerOperatorCusp` agrees with Fricke `atkinLehnerOperatorCusp`. -/
theorem atkinLehnerOperatorCusp_fricke_eq {N : ℕ} (hN : N ∥ N) (k : ℤ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    hN.atkinLehnerOperatorCusp k f =
      TauCeti.atkinLehnerOperatorCusp hN.pos dvd_rfl TauCeti.isAtkinLehnerMatrix_fricke k f :=
  hN.atkinLehnerOperatorCusp_eq TauCeti.isAtkinLehnerMatrix_fricke f

/-- On $S_k^{\mathrm{new}}(\Gamma_0(N))$, Fricke ($Q = N$) scales the Fricke slash by
`atkinLehnerNormalizer N k`. -/
theorem coe_normalizedAtkinLehnerNewEnd_fricke {N : ℕ} (hN : N ∥ N) (k : ℤ)
    (f : ModularForm.cuspFormsNewGamma0 N k) :
    ((ModularForm.normalizedAtkinLehnerNewEnd hN k f :
      CuspForm ((Gamma0 N).map (mapGL ℝ)) k) : ℍ → ℂ) =
      TauCeti.atkinLehnerNormalizer N k •
        ((f.1 : ℍ → ℂ) ∣[k] TauCeti.atkinLehnerGL hN.pos TauCeti.isAtkinLehnerMatrix_fricke) := by
  have : NeZero N := ⟨hN.ne_zero⟩; rw [ModularForm.coe_normalizedAtkinLehnerNewEnd_apply,
    hN.coe_normalizedAtkinLehnerOperatorCusp_self, TauCeti.atkinLehnerGL_fricke hN.pos]

/-- Every nonzero element of $S_k^{\mathrm{new}}(\Gamma_0(N))$ forces the weight $k$ to be even. -/
theorem even_of_ne_zero_cuspFormsNewGamma0 {N : ℕ} {k : ℤ}
    {f : ModularForm.cuspFormsNewGamma0 N k} (hf : f ≠ 0) : Even k := by
  by_contra hnot
  have hmem : f.1 ∈ (⊥ : Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)) :=
    ModularForm.cuspFormsNewGamma0_eq_bot_of_odd (N := N) (Int.not_even_iff_odd.mp hnot) ▸ f.2
  rw [Submodule.mem_bot] at hmem; exact hf (Subtype.ext hmem)

/-- Any eigenvalue of `ModularForm.normalizedAtkinLehnerNewEnd` on a nonzero vector is $\pm 1$. -/
theorem eigenvalue_eq_one_or_neg_one_of_normalizedAtkinLehnerNewEnd {N d : ℕ} (hd : d ∥ N) {k : ℤ}
    {f : ModularForm.cuspFormsNewGamma0 N k} {ε : ℂ} (hf : f ≠ 0)
    (hε : ModularForm.normalizedAtkinLehnerNewEnd hd k f = ε • f) : ε = 1 ∨ ε = -1 :=
  sq_eq_one_iff.mp <| smul_left_injective ℂ hf <| by
    dsimp only; rw [sq, mul_smul, ← hε, ← map_smul, ← hε,
      ModularForm.normalizedAtkinLehnerNewEnd_self_apply, one_smul]

/-- For a nonzero Fricke eigenvector $f \in S_k^{\mathrm{new}}(\Gamma_0(N))$ with eigenvalue
$\varepsilon$, the root-number sign $\mathrm{i}^k \varepsilon$ lies in $\{1, -1\}$. -/
theorem rootNumber_sign_of_fricke_eigenvector {N : ℕ} (hN : N ∥ N) {k : ℤ}
    {f : ModularForm.cuspFormsNewGamma0 N k} {ε : ℂ} (hf : f ≠ 0)
    (hε : ModularForm.normalizedAtkinLehnerNewEnd hN k f = ε • f) :
    Complex.I ^ k * ε = 1 ∨ Complex.I ^ k * ε = -1 := by
  obtain ⟨m, rfl⟩ := even_of_ne_zero_cuspFormsNewGamma0 hf
  have hI : Complex.I ^ (m + m) = 1 ∨ Complex.I ^ (m + m) = -1 := by
    rw [show m + m = 2 * m by ring, _root_.zpow_mul, zpow_two, Complex.I_mul_I]
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact Or.inl <| by rw [show r + r = 2 * r by ring, _root_.zpow_mul, zpow_two]; norm_num
    · exact Or.inr <| by rw [zpow_add₀ (by norm_num), _root_.zpow_mul, zpow_two]; norm_num
  rcases hI with hI | hI <;> rcases
    eigenvalue_eq_one_or_neg_one_of_normalizedAtkinLehnerNewEnd hN hf hε with h1 | h1 <;>
    simp [hI, h1]

/-! ### 2. Level-`N` ↔ Level-`1` GL2 Hecke Ring Bridge -/

/-- Natural $\mathbb{Z}$-linear forgetful map from the $\Gamma_0(N)$ Hecke ring to the level-one
$\mathrm{GL}_2$ Hecke ring along `HeckeRing.GL2.toLevelOneCoset N`. -/
noncomputable def heckeGamma0ToLevelOne (N : ℕ) :
    𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ →ₗ[ℤ] IntegralHeckeRing 2 :=
  Finsupp.lmapDomain ℤ ℤ (toLevelOneCoset N)

/-- Defining equation for `heckeGamma0ToLevelOne`. -/
theorem heckeGamma0ToLevelOne_def (N : ℕ) :
    heckeGamma0ToLevelOne N = Finsupp.lmapDomain ℤ ℤ (toLevelOneCoset N) := by rfl

/-- `heckeGamma0ToLevelOne` acts on single double-coset basis elements by `toLevelOneCoset`. -/
@[simp, grind =]
theorem heckeGamma0ToLevelOne_single (N : ℕ)
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))) (c : ℤ) :
    heckeGamma0ToLevelOne N (HeckeCosetModule.single ℤ D c) =
      HeckeCosetModule.single ℤ (toLevelOneCoset N D) c :=
  HeckeCosetModule.mapDomain_single ℤ (toLevelOneCoset N) D c

/-- `heckeGamma0ToLevelOne` maps the identity element $1$ to $1$. -/
@[simp]
theorem heckeGamma0ToLevelOne_one (N : ℕ) : heckeGamma0ToLevelOne N 1 = 1 := by
  rw [HeckeCosetModule.one_def, HeckeCosetModule.one_def, heckeGamma0ToLevelOne_single]
  congr 1; rw [HeckeCoset.one_def, HeckeCoset.one_def, toLevelOneCoset_mk]; rfl

private abbrev G0Q (N : ℕ) := (Gamma0 N).map (mapGL ℚ)

private abbrev HC0 (N : ℕ) := HeckeCoset (Delta0 N) (G0Q N) (G0Q N)

private lemma eq_of_mem_support_single {Δ : Submonoid (GL (Fin 2) ℚ)}
    {H : Subgroup (GL (Fin 2) ℚ)} {D E : HeckeCoset Δ H H} {c : ℤ}
    (h : E ∈ (HeckeCosetModule.single ℤ D c).support) : E = D := by
  classical
  by_contra hne; exact HeckeCosetModule.mem_support_iff.mp h
    (by rw [HeckeCosetModule.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne])

private lemma toLevelOneCoset_eq_map (N : ℕ) (D : HC0 N) :
    toLevelOneCoset N D =
      D.map (Delta0_le_posDetInt N) (Gamma0_map_le_SLnZ N) (Gamma0_map_le_SLnZ N) := by
  rw [← HeckeCoset.mk_rep D, toLevelOneCoset_mk, HeckeCoset.map_mk]

private lemma mapGL_coe_int (σ : SL(2, ℤ)) :
    ((mapGL ℚ σ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)) := by
  ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma mapGL_det_eq_one (σ : SL(2, ℤ)) :
    ((mapGL ℚ σ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
  rw [mapGL_coe_int, ← Int.cast_det, σ.prop, Int.cast_one]

private lemma det_eq_one_of_mem_SLnZ {h : GL (Fin 2) ℚ} (hh : h ∈ SLnZ 2) :
    ((h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
  obtain ⟨σ, rfl⟩ := (mem_SLnZ_iff 2).mp hh; exact mapGL_det_eq_one σ

private lemma intMatrix_mul_eq {g₁ g₂ : GL (Fin 2) ℚ} {A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : (↑g₁ : Matrix (Fin 2) (Fin 2) ℚ) = A₁.map (Int.cast : ℤ → ℚ))
    (h₂ : (↑g₂ : Matrix (Fin 2) (Fin 2) ℚ) = A₂.map (Int.cast : ℤ → ℚ))
    (hB : (↑(g₁ * g₂) : Matrix (Fin 2) (Fin 2) ℚ) = B.map (Int.cast : ℤ → ℚ)) : B = A₁ * A₂ :=
  Matrix.map_injective Int.cast_injective <| by
    dsimp only; rw [← hB]; ext i j
    change ((g₁ : Matrix (Fin 2) (Fin 2) ℚ) * (g₂ : Matrix (Fin 2) (Fin 2) ℚ)) i j = _
    rw [h₁, h₂]; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mem_Delta0_of_mul_mem_Delta0 (N : ℕ) {y w : GL (Fin 2) ℚ}
    (hy : y ∈ Delta0 N) (hy_cop : CoprimeDet N ⟨y, hy⟩) (hw_pos : w ∈ posDetInt 2)
    (hw_cop : ∀ W : Matrix (Fin 2) (Fin 2) ℤ,
      (↑w : Matrix (Fin 2) (Fin 2) ℚ) = W.map (Int.cast : ℤ → ℚ) → Int.gcd W.det N = 1)
    (hyw : y * w ∈ Delta0 N) : w ∈ Delta0 N := by
  obtain ⟨A, hA, -, hAN, -⟩ := (mem_Delta0_iff N).mp hy
  obtain ⟨hW_int, hWdet_pos⟩ := (mem_posDetInt_iff 2).mp hw_pos
  obtain ⟨W, hW⟩ := (hasIntEntries_iff 2).mp hW_int
  obtain ⟨B, hB, -, hBN, -⟩ := (mem_Delta0_iff N).mp hyw
  have hAW10 : (N : ℤ) ∣ A 1 0 * W 0 0 + A 1 1 * W 1 0 := by
    rw [intMatrix_mul_eq hA hW hB] at hBN; simpa [Matrix.mul_apply, Fin.sum_univ_two] using hBN
  have hW10 : (N : ℤ) ∣ W 1 0 := (Int.isCoprime_iff_gcd_eq_one.mpr
    (gcd_apply_one_one_eq_one N A hAN ((coprimeDet_iff N hA).mp hy_cop))).symm.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using Int.dvd_sub hAW10 (dvd_mul_of_dvd_left hAN (W 0 0)))
  refine (mem_Delta0_iff N).mpr ⟨W, hW, hWdet_pos, hW10, ?_⟩; obtain ⟨t, ht⟩ := hW10
  have hmul : W 0 0 * W 1 1 = W.det + W 0 1 * t * (N : ℤ) := by rw [Matrix.det_fin_two, ht]; ring
  obtain ⟨u, v, huv⟩ := (IsCoprime.mul_left_iff.mp
    (hmul ▸ (Int.isCoprime_iff_gcd_eq_one.mpr (hw_cop W hW)).add_mul_right_left _)).1
  refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod N), ?_⟩
  have hz := congrArg (Int.cast : ℤ → ZMod N) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero, Int.cast_one] at hz; rwa [mul_comm]

private lemma mem_Gamma0_of_coprimeDet_mul_mem_Delta0 (N : ℕ) {y : GL (Fin 2) ℚ}
    (hy : y ∈ Delta0 N) (hy_cop : CoprimeDet N ⟨y, hy⟩) (σ : SL(2, ℤ))
    (hyσ : y * mapGL ℚ σ ∈ Delta0 N) : σ ∈ Gamma0 N := by
  obtain ⟨B, hB, -, hBN, -⟩ := (mem_Delta0_iff N).mp <| mem_Delta0_of_mul_mem_Delta0 N hy hy_cop
    ((mem_posDetInt_iff 2).mpr ⟨(hasIntEntries_iff 2).mpr ⟨σ, mapGL_coe_int σ⟩,
      by rw [mapGL_det_eq_one]; norm_num⟩)
    (fun W hW ↦ by rw [Matrix.map_injective Int.cast_injective
      (hW.symm.trans (mapGL_coe_int σ)), σ.prop]; simp) hyσ
  exact mem_Gamma0_iff_dvd.mpr <|
    Matrix.map_injective Int.cast_injective (hB.symm.trans (mapGL_coe_int σ)) ▸ hBN

private noncomputable def decompQuotientEquivLevelOne (N : ℕ) {g : GL (Fin 2) ℚ}
    (hg : g ∈ Delta0 N) (hg_cop : CoprimeDet N ⟨g, hg⟩) :
    DoubleCoset.DecompQuotient (G0Q N) (G0Q N) g ≃
      DoubleCoset.DecompQuotient (SLnZ 2) (SLnZ 2) g := by
  let f : DoubleCoset.DecompQuotient (G0Q N) (G0Q N) g →
      DoubleCoset.DecompQuotient (SLnZ 2) (SLnZ 2) g :=
    Quotient.lift (fun x : G0Q N ↦ QuotientGroup.mk (Subgroup.inclusion (Gamma0_map_le_SLnZ N) x))
      fun _ _ hxy ↦ QuotientGroup.eq.mpr <| by
        obtain ⟨w, hw, hwg⟩ := QuotientGroup.leftRel_apply.mp hxy
        exact ⟨w, Gamma0_map_le_SLnZ N hw, hwg⟩
  refine Equiv.ofBijective f ⟨fun a b hab ↦ QuotientGroup.induction_on a (fun x ↦
    QuotientGroup.induction_on b (fun y hxy ↦ by
      rw [QuotientGroup.eq]; obtain ⟨w, hw, hwg⟩ := QuotientGroup.eq.mp hxy
      obtain ⟨σ, rfl⟩ := (mem_SLnZ_iff 2).mp hw
      have hwg' : g * mapGL ℚ σ * g⁻¹ = ((x⁻¹ * y : G0Q N) : GL (Fin 2) ℚ) := hwg
      have hmul : g * mapGL ℚ σ = ((x⁻¹ * y : G0Q N) : GL (Fin 2) ℚ) * g := by
        rw [← hwg', mul_assoc, inv_mul_cancel, mul_one]
      exact ⟨mapGL ℚ σ, ⟨σ, mem_Gamma0_of_coprimeDet_mul_mem_Delta0 N hg hg_cop σ
        (hmul ▸ (Delta0 N).mul_mem (Gamma0Image_le_Delta0 N
          (by rw [Gamma0Image_def]; exact (x⁻¹ * y).2)) hg), rfl⟩, hwg⟩)) hab,
    fun b ↦ QuotientGroup.induction_on b fun u ↦ by
      obtain ⟨σ, hσ⟩ := (mem_SLnZ_iff 2).mp u.2; obtain ⟨A, hA, -, -, -⟩ := (mem_Delta0_iff N).mp hg
      have : (Gamma N).Normal := Gamma_normal N
      have h_top : Gamma N ⊔ Gamma A.det.natAbs = ⊤ := by
        unfold Gamma; refine sup_ker_map_intCast_zmod_eq_top_of_coprime ?_
        rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
        simpa [Int.gcd] using (coprimeDet_iff N hA).mp hg_cop
      obtain ⟨τ_N, hτ_N, τ_a, hτ_a, hσ_eq⟩ :=
        Subgroup.mem_sup_of_normal_left.mp (h_top ▸ Subgroup.mem_top σ)
      refine ⟨QuotientGroup.mk ⟨mapGL ℚ τ_N, ⟨τ_N, Gamma_le_Gamma0 N hτ_N, rfl⟩⟩,
        QuotientGroup.eq.mpr ⟨g⁻¹ * mapGL ℚ τ_a * g, inv_conjugate_mem_SLnZ_of_mem_ker 2 g A hA τ_a
          (MonoidHom.mem_ker.mpr (Gamma_mem'.mp hτ_a)), ?_⟩⟩
      change g * (g⁻¹ * mapGL ℚ τ_a * g) * g⁻¹ = (mapGL ℚ τ_N)⁻¹ * (u : GL (Fin 2) ℚ)
      rw [← hσ, ← hσ_eq, map_mul]; group⟩

private lemma decompQuotientEquivLevelOne_mk (N : ℕ) {g : GL (Fin 2) ℚ}
    (hg : g ∈ Delta0 N) (hg_cop : CoprimeDet N ⟨g, hg⟩) (x : G0Q N) :
    decompQuotientEquivLevelOne N hg hg_cop (QuotientGroup.mk x) =
      QuotientGroup.mk (Subgroup.inclusion (Gamma0_map_le_SLnZ N) x) := by rfl

private lemma multiplicity_SLnZ_eq_Gamma0 (N : ℕ) {g₁ g₂ d : GL (Fin 2) ℚ}
    (hg₁ : g₁ ∈ Delta0 N) (hg₁_cop : CoprimeDet N ⟨g₁, hg₁⟩)
    (hg₂ : g₂ ∈ Delta0 N) (hg₂_cop : CoprimeDet N ⟨g₂, hg₂⟩) (hd : d ∈ Delta0 N) :
    DoubleCoset.multiplicity (SLnZ 2) (SLnZ 2) (SLnZ 2) g₁ g₂ d =
      DoubleCoset.multiplicity (G0Q N) (G0Q N) (G0Q N) g₁ g₂ d := by
  symm; rw [DoubleCoset.multiplicity_eq_card_filter, DoubleCoset.multiplicity_eq_card_filter]
  let e := decompQuotientEquivLevelOne N hg₁ hg₁_cop
  refine Nat.card_congr (Equiv.subtypeEquiv e fun i ↦ ?_)
  have heq : (QuotientGroup.mk (e i).out : DoubleCoset.DecompQuotient (SLnZ 2) (SLnZ 2) g₁) =
      QuotientGroup.mk (Subgroup.inclusion (Gamma0_map_le_SLnZ N) i.out) := by
    rw [QuotientGroup.out_eq', ← QuotientGroup.out_eq' i, decompQuotientEquivLevelOne_mk]
    simp only [QuotientGroup.out_eq']
  obtain ⟨γ, hγ, hγ_eq⟩ := QuotientGroup.eq.mp heq; set w := ((i.out : GL (Fin 2) ℚ) * g₁)⁻¹ * d
  have hstep : (((e i).out : GL (Fin 2) ℚ) * g₁)⁻¹ * d = γ * w := by
    have hγ' : g₁ * γ * g₁⁻¹ = ((e i).out : GL (Fin 2) ℚ)⁻¹ * (i.out : GL (Fin 2) ℚ) := hγ_eq
    have hhm : ((e i).out : GL (Fin 2) ℚ) * g₁ * γ = (i.out : GL (Fin 2) ℚ) * g₁ := by
      rw [show ((e i).out : GL (Fin 2) ℚ) * g₁ * γ =
        ((e i).out : GL (Fin 2) ℚ) * (g₁ * γ * g₁⁻¹) * g₁ by group, hγ']; group
    rw [show (((e i).out : GL (Fin 2) ℚ) * g₁)⁻¹ * d =
      γ * (((e i).out : GL (Fin 2) ℚ) * g₁ * γ)⁻¹ * d by group, hhm, mul_assoc]
  have hγ_iff : γ * w ∈ DoubleCoset.doubleCoset g₂ (SLnZ 2) (SLnZ 2) ↔
      w ∈ DoubleCoset.doubleCoset g₂ (SLnZ 2) (SLnZ 2) := by
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩ <;> obtain ⟨h₁, hh₁, h₂, hh₂, hEq⟩ :=
      DoubleCoset.mem_doubleCoset.mp hw
    · exact DoubleCoset.mem_doubleCoset.mpr ⟨γ⁻¹ * h₁, (SLnZ 2).mul_mem ((SLnZ 2).inv_mem hγ) hh₁,
        h₂, hh₂, by simpa [mul_assoc] using congrArg (γ⁻¹ * ·) hEq⟩
    · exact DoubleCoset.mem_doubleCoset.mpr ⟨γ * h₁, (SLnZ 2).mul_mem hγ hh₁, h₂, hh₂,
        by rw [hEq]; group⟩
  change (w ∈ DoubleCoset.doubleCoset g₂ (G0Q N) (G0Q N)) ↔
    ((((e i).out : GL (Fin 2) ℚ) * g₁)⁻¹ * d ∈ DoubleCoset.doubleCoset g₂ (SLnZ 2) (SLnZ 2))
  rw [hstep, hγ_iff]
  refine ⟨fun hw ↦ doubleCoset_Gamma0_map_le_doubleCoset_SLnZ N g₂ hw, fun hw ↦ ?_⟩
  obtain ⟨A₂, hA₂, -, -, -⟩ := (mem_Delta0_iff N).mp hg₂
  have hA₂det := (coprimeDet_iff N hA₂).mp hg₂_cop
  rw [← doubleCoset_SLnZ_inter_Delta0_eq_doubleCoset_Gamma0_map N g₂ hg₂ A₂ hA₂ hA₂det]
  refine ⟨hw, ?_⟩; have hy : (i.out : GL (Fin 2) ℚ) * g₁ ∈ Delta0 N :=
    (Delta0 N).mul_mem (Gamma0Image_le_Delta0 N (by rw [Gamma0Image_def]; exact i.out.2)) hg₁
  refine mem_Delta0_of_mul_mem_Delta0 N hy ?_ ?_ (fun W hW ↦ (show W.det = A₂.det by
    exact_mod_cast (by rw [Int.cast_det W, Int.cast_det A₂, ← hW, ← hA₂]
                       exact det_eq_of_mem_doubleCoset_of_le_SLnZ 2 le_rfl le_rfl hw :
      ((W.det : ℤ) : ℚ) = ((A₂.det : ℤ) : ℚ))) ▸ hA₂det)
    (by rwa [show ((i.out : GL (Fin 2) ℚ) * g₁) * w = d by dsimp only [w]; group])
  · obtain ⟨A₁, hA₁, -, -, -⟩ := (mem_Delta0_iff N).mp hg₁
    obtain ⟨Ay, hAy, -, -, -⟩ := (mem_Delta0_iff N).mp hy
    obtain ⟨σi, hσi⟩ := (mem_SLnZ_iff 2).mp (Gamma0_map_le_SLnZ N i.out.2)
    rw [coprimeDet_iff N hAy, intMatrix_mul_eq (hσi ▸ mapGL_coe_int σi) hA₁ hAy, Matrix.det_mul,
      σi.prop, one_mul]; exact (coprimeDet_iff N hA₁).mp hg₁_cop
  · obtain ⟨h₁, hh₁, h₂, hh₂, hw_eq⟩ := DoubleCoset.mem_doubleCoset.mp hw
    exact hw_eq ▸ (posDetInt 2).mul_mem ((posDetInt 2).mul_mem (SLnZ_le_posDetInt 2 hh₁)
      (Delta0_le_posDetInt N hg₂)) (SLnZ_le_posDetInt 2 hh₂)

private lemma coprimeDetCoset_of_multiplicity_ne_zero (N : ℕ) [NeZero N] {D₁ D₂ E : HC0 N}
    (hD₁ : CoprimeDetCoset N N D₁) (hD₂ : CoprimeDetCoset N N D₂)
    (hmul : DoubleCoset.multiplicity (G0Q N) (G0Q N) (G0Q N)
      (D₁.rep : GL (Fin 2) ℚ) (D₂.rep : GL (Fin 2) ℚ) (E.rep : GL (Fin 2) ℚ) ≠ 0) :
    CoprimeDetCoset N N E := by
  obtain ⟨x, hx, h₃, hh₃, hEq⟩ :=
    DoubleCoset.mem_doubleCoset.mp (DoubleCoset.multiplicity_ne_zero_iff.mp hmul)
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  obtain ⟨A₁, hA₁, -, -, -⟩ := (mem_Delta0_iff N).mp D₁.rep.2
  obtain ⟨A₂, hA₂, -, -, -⟩ := (mem_Delta0_iff N).mp D₂.rep.2
  obtain ⟨AE, hAE, -, -, -⟩ := (mem_Delta0_iff N).mp E.rep.2
  have hdetE : AE.det = A₁.det * A₂.det := by exact_mod_cast (by
    rw [Int.cast_mul, Int.cast_det AE, Int.cast_det A₁, Int.cast_det A₂, ← hAE, ← hA₁, ← hA₂, hEq]
    simp [Matrix.det_mul, det_eq_one_of_mem_SLnZ (Gamma0_map_le_SLnZ N hh₁),
      det_eq_one_of_mem_SLnZ (Gamma0_map_le_SLnZ N hh₂),
      det_eq_one_of_mem_SLnZ (Gamma0_map_le_SLnZ N hh₃)] :
    ((AE.det : ℤ) : ℚ) = ((A₁.det * A₂.det : ℤ) : ℚ))
  rw [← HeckeCoset.mk_rep E, coprimeDetCoset_self_mk, coprimeDet_iff N hAE, hdetE,
    ← Int.isCoprime_iff_gcd_eq_one]
  exact (Int.isCoprime_iff_gcd_eq_one.mpr ((coprimeDet_iff N hA₁).mp
      ((coprimeDetCoset_self_mk N D₁.rep).mp (by rwa [HeckeCoset.mk_rep])))).mul_left
    (Int.isCoprime_iff_gcd_eq_one.mpr ((coprimeDet_iff N hA₂).mp
      ((coprimeDetCoset_self_mk N D₂.rep).mp (by rwa [HeckeCoset.mk_rep]))))

private lemma exists_preimage_toLevelOneCoset_of_det_coprime (N : ℕ)
    {E' : HeckeCoset (posDetInt 2) (SLnZ 2) (SLnZ 2)}
    (hcop : ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      (↑(E'.rep : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ) →
        Int.gcd A.det N = 1) :
    ∃ E : HC0 N, CoprimeDetCoset N N E ∧ toLevelOneCoset N E = E' := by
  obtain ⟨a, hpos, -, rfl⟩ := HeckeRing.GLn.exists_diagonal_representative E'
  obtain ⟨A, hA⟩ := (hasIntEntries_iff 2).mp ((mem_posDetInt_iff 2).mp (diagCoset a).rep.2).1
  have hAdet : A.det = ((a 0 * a 1 : ℕ) : ℤ) := by exact_mod_cast (by
    rw [Int.cast_det A, ← hA, diagCoset_rep_det a hpos, Fin.prod_univ_two]; push_cast; rfl :
    ((A.det : ℤ) : ℚ) = ((a 0 * a 1 : ℕ) : ℚ))
  have hcop_prod : Nat.Coprime (a 0 * a 1) N := by
    have h := hcop A hA; rw [hAdet, Int.gcd, Int.natAbs_natCast] at h
    exact Nat.coprime_iff_gcd_eq_one.mpr h
  have hcop0 := hcop_prod.coprime_dvd_left (dvd_mul_right _ _)
  exact ⟨diagCosetGamma0 N a fun _ ↦ hcop0,
    coprimeDetCoset_diagCosetGamma0_of_coprime N hpos (fun _ ↦ hcop0) hcop_prod,
    toLevelOneCoset_diagCosetGamma0 N a fun _ ↦ hcop0⟩

private lemma heckeGamma0ToLevelOne_structureConstants (N : ℕ) [NeZero N] {D₁ D₂ : HC0 N}
    (hD₁ : CoprimeDetCoset N N D₁) (hD₂ : CoprimeDetCoset N N D₂) :
    heckeGamma0ToLevelOne N
        (HeckeCosetModule.structureConstants ℤ (G0Q N) (G0Q N) (G0Q N) D₁.rep D₂.rep) =
      HeckeCosetModule.structureConstants ℤ (SLnZ 2) (SLnZ 2) (SLnZ 2)
        (toLevelOneCoset N D₁).rep (toLevelOneCoset N D₂).rep := by
  have hg₁_cop := (coprimeDetCoset_self_mk N D₁.rep).mp (by rwa [HeckeCoset.mk_rep])
  have hg₂_cop := (coprimeDetCoset_self_mk N D₂.rep).mp (by rwa [HeckeCoset.mk_rep])
  have hsup : ((HeckeCosetModule.structureConstants ℤ (G0Q N) (G0Q N) (G0Q N)
      D₁.rep D₂.rep).support : Set _) ⊆ {D | CoprimeDetCoset N N D} := fun F hF ↦ by
    have hnz := HeckeCosetModule.mem_support_iff.mp hF
    rw [HeckeCosetModule.structureConstants_apply] at hnz
    exact coprimeDetCoset_of_multiplicity_ne_zero N hD₁ hD₂ (by exact_mod_cast hnz)
  refine HeckeCosetModule.ext fun E' ↦ ?_; rw [HeckeCosetModule.structureConstants_apply]
  change (Finsupp.mapDomain (toLevelOneCoset N) _) E' = _
  by_cases hE' : ∃ E, CoprimeDetCoset N N E ∧ toLevelOneCoset N E = E'
  · obtain ⟨E, hE, rfl⟩ := hE'
    rw [Finsupp.mapDomain_apply' {D | CoprimeDetCoset N N D} _ hsup (toLevelOneCoset_injOn N) hE]
    change HeckeCosetModule.structureConstants ℤ _ _ _ _ _ E = _
    rw [HeckeCosetModule.structureConstants_apply]; congr 1
    rw [toLevelOneCoset_eq_map N D₁, toLevelOneCoset_eq_map N D₂, toLevelOneCoset_eq_map N E,
      HeckeCoset.multiplicity_map_rep (Delta0_le_posDetInt N) (Gamma0_map_le_SLnZ N)
        (Gamma0_map_le_SLnZ N) (Gamma0_map_le_SLnZ N) D₁ D₂ E]
    exact (multiplicity_SLnZ_eq_Gamma0 N D₁.rep.2 hg₁_cop D₂.rep.2 hg₂_cop E.rep.2).symm
  · have hlhs : (Finsupp.mapDomain (toLevelOneCoset N)
        (HeckeCosetModule.structureConstants ℤ (G0Q N) (G0Q N) (G0Q N) D₁.rep D₂.rep)) E' = 0 := by
      classical
      by_contra hne; obtain ⟨F, hF, hFE⟩ :=
        Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
      exact hE' ⟨F, hsup hF, hFE⟩
    rw [hlhs]; symm; suffices h0 : DoubleCoset.multiplicity (SLnZ 2) (SLnZ 2) (SLnZ 2)
        ((toLevelOneCoset N D₁).rep : GL (Fin 2) ℚ) ((toLevelOneCoset N D₂).rep : GL (Fin 2) ℚ)
        (E'.rep : GL (Fin 2) ℚ) = 0 by simp [h0]
    by_contra hnz
    obtain ⟨x, hx, h₃, hh₃, hEq⟩ :=
      DoubleCoset.mem_doubleCoset.mp (DoubleCoset.multiplicity_ne_zero_iff.mp hnz)
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    obtain ⟨A₁, hA₁, -, -, -⟩ := (mem_Delta0_iff N).mp D₁.rep.2
    obtain ⟨A₂, hA₂, -, -, -⟩ := (mem_Delta0_iff N).mp D₂.rep.2
    refine hE' (exists_preimage_toLevelOneCoset_of_det_coprime N fun A hA ↦ ?_)
    have hdetA : A.det = A₁.det * A₂.det := by exact_mod_cast (by
      rw [Int.cast_mul, Int.cast_det A, Int.cast_det A₁, Int.cast_det A₂, ← hA, ← hA₁, ← hA₂, hEq]
      simp only [Units.val_mul, Matrix.det_mul, det_eq_one_of_mem_SLnZ hh₁,
        det_eq_one_of_mem_SLnZ hh₂, det_eq_one_of_mem_SLnZ hh₃, one_mul, mul_one]
      change (((toLevelOneCoset N D₁).rep : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det *
          (((toLevelOneCoset N D₂).rep : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = _
      rw [toLevelOneCoset_eq_map N D₁, toLevelOneCoset_eq_map N D₂,
        det_eq_of_mem_doubleCoset_of_le_SLnZ 2 le_rfl le_rfl (HeckeCoset.rep_map_mem_doubleCoset
          (Delta0_le_posDetInt N) (Gamma0_map_le_SLnZ N) (Gamma0_map_le_SLnZ N) D₁),
        det_eq_of_mem_doubleCoset_of_le_SLnZ 2 le_rfl le_rfl (HeckeCoset.rep_map_mem_doubleCoset
          (Delta0_le_posDetInt N) (Gamma0_map_le_SLnZ N) (Gamma0_map_le_SLnZ N) D₂)] :
      ((A.det : ℤ) : ℚ) = ((A₁.det * A₂.det : ℤ) : ℚ))
    rw [hdetA, ← Int.isCoprime_iff_gcd_eq_one]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr ((coprimeDet_iff N hA₁).mp hg₁_cop)).mul_left
      (Int.isCoprime_iff_gcd_eq_one.mpr ((coprimeDet_iff N hA₂).mp hg₂_cop))

private lemma smul_hecke_eq_zsmul {Δ : Submonoid (GL (Fin 2) ℚ)} {H : Subgroup (GL (Fin 2) ℚ)} :
    (@Module.toDistribMulAction ℤ (HeckeCosetModule Δ H H ℤ) _ _
        (HeckeCosetModule.instModule ℤ)).toDistribSMul.toSMul =
      (ZSMul.toSMul : SMul ℤ (HeckeCosetModule Δ H H ℤ)) :=
  congrArg (fun m : Module ℤ (HeckeCosetModule Δ H H ℤ) ↦ m.toDistribMulAction.toDistribSMul.toSMul)
    (((@AddCommGroup.uniqueIntModule _ _).uniq (HeckeCosetModule.instModule ℤ)).trans
      ((@AddCommGroup.uniqueIntModule _ _).uniq (AddCommGroup.toIntModule _)).symm)

/-- `heckeGamma0ToLevelOne` preserves multiplication on coprime-determinant elements. -/
theorem heckeGamma0ToLevelOne_mul_of_coprimeDet (N : ℕ) [NeZero N]
    {x y : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ}
    (hx : ∀ D ∈ x.support, CoprimeDetCoset N N D)
    (hy : ∀ D ∈ y.support, CoprimeDetCoset N N D) :
    heckeGamma0ToLevelOne N (x * y) =
      heckeGamma0ToLevelOne N x * heckeGamma0ToLevelOne N y := by
  conv_lhs => rw [← HeckeCosetModule.sum_single ℤ x, ← HeckeCosetModule.sum_single ℤ y]
  conv_rhs => rw [← HeckeCosetModule.sum_single ℤ x, ← HeckeCosetModule.sum_single ℤ y]
  simp only [HeckeCosetModule.sum_def, Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun E hE ↦ Finset.sum_congr rfl fun D hD ↦ ?_
  rw [HeckeCosetModule.single_mul_single, map_smul, map_smul, heckeGamma0ToLevelOne_single,
    heckeGamma0ToLevelOne_single, HeckeCosetModule.single_mul_single,
    heckeGamma0ToLevelOne_structureConstants N (hx D hD) (hy E hE)]
  convert rfl <;> exact smul_hecke_eq_zsmul

/-- `heckeGamma0ToLevelOne` preserves multiplication of two coprime-determinant basis cosets. -/
theorem heckeGamma0ToLevelOne_mul_single_single (N : ℕ) [NeZero N]
    {D₁ D₂ : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))}
    (hD₁ : CoprimeDetCoset N N D₁) (hD₂ : CoprimeDetCoset N N D₂) :
    heckeGamma0ToLevelOne N (HeckeCosetModule.single ℤ D₁ 1 * HeckeCosetModule.single ℤ D₂ 1) =
      heckeGamma0ToLevelOne N (HeckeCosetModule.single ℤ D₁ 1) *
        heckeGamma0ToLevelOne N (HeckeCosetModule.single ℤ D₂ 1) :=
  heckeGamma0ToLevelOne_mul_of_coprimeDet N
    (fun _ h ↦ eq_of_mem_support_single h ▸ hD₁) (fun _ h ↦ eq_of_mem_support_single h ▸ hD₂)

private lemma support_add_subset {N : ℕ} {a b : 𝕋 (Delta0 N) (G0Q N) ℤ} {P : HC0 N → Prop}
    (ha : ∀ D ∈ a.support, P D) (hb : ∀ D ∈ b.support, P D) : ∀ D ∈ (a + b).support, P D :=
  fun D hD ↦ by
    have hnz : a D + b D ≠ 0 := by
      simpa only [HeckeCosetModule.mem_support_iff, HeckeCosetModule.add_apply] using hD
    by_cases ha0 : a D = 0
    · exact hb D (HeckeCosetModule.mem_support_iff.mpr (by simpa [ha0] using hnz))
    · exact ha D (HeckeCosetModule.mem_support_iff.mpr ha0)

private lemma support_mul_subset_coprimeDet (N : ℕ) [NeZero N] {x y : 𝕋 (Delta0 N) (G0Q N) ℤ}
    (hx : ∀ D ∈ x.support, CoprimeDetCoset N N D) (hy : ∀ D ∈ y.support, CoprimeDetCoset N N D) :
    ∀ E ∈ (x * y).support, CoprimeDetCoset N N E := fun E hE ↦ by
  have hnz : (x * y) E ≠ 0 := HeckeCosetModule.mem_support_iff.mp hE
  rw [HeckeCosetModule.mul_def, HeckeCosetModule.mul_eq_sum,
    HeckeCosetModule.sum_apply, HeckeCosetModule.sum_def] at hnz
  obtain ⟨D₁, hD₁, hnz₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [HeckeCosetModule.sum_apply, HeckeCosetModule.sum_def] at hnz₁
  obtain ⟨D₂, hD₂, hnz₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz₁
  have hsc : HeckeCosetModule.structureConstants ℤ (G0Q N) (G0Q N) (G0Q N) D₁.rep D₂.rep E ≠ 0 :=
    fun h0 ↦ hnz₂ (show x D₁ * (y D₂ * HeckeCosetModule.structureConstants ℤ
      (G0Q N) (G0Q N) (G0Q N) D₁.rep D₂.rep E) = 0 by simp [h0])
  rw [HeckeCosetModule.structureConstants_apply] at hsc
  exact coprimeDetCoset_of_multiplicity_ne_zero N (hx D₁ hD₁) (hy D₂ hD₂) (by exact_mod_cast hsc)

private lemma coprimeDetCoset_one (N : ℕ) : CoprimeDetCoset N N (1 : HC0 N) := by
  rw [HeckeCoset.one_def, coprimeDetCoset_self_mk, coprimeDet_iff N
    (show ((1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) by
      ext i j; by_cases hij : i = j <;> simp [hij])]; simp

private lemma support_subset_coprimeDet_of_mem_closure (N : ℕ) [NeZero N]
    {x : 𝕋 (Delta0 N) (G0Q N) ℤ}
    (hx : x ∈ Subring.closure
      {t : 𝕋 (Delta0 N) (G0Q N) ℤ |
        ∃ D, CoprimeDetCoset N N D ∧ t = HeckeCosetModule.single ℤ D 1}) :
    ∀ D ∈ x.support, CoprimeDetCoset N N D :=
  (Subring.closure_le.mpr (by rintro t ⟨D, hD, rfl⟩ E hE; exact eq_of_mem_support_single hE ▸ hD) :
    _ ≤ ({ carrier := {t | ∀ D ∈ t.support, CoprimeDetCoset N N D}
           mul_mem' := fun ha hb ↦ support_mul_subset_coprimeDet N ha hb
           one_mem' := fun D hD ↦ by
             rw [HeckeCosetModule.one_def] at hD
             exact eq_of_mem_support_single hD ▸ coprimeDetCoset_one N
           add_mem' := fun ha hb ↦ support_add_subset ha hb
           zero_mem' := by simp
           neg_mem' := fun {a} ha D hD ↦ ha D (HeckeCosetModule.mem_support_iff.mpr fun h0 ↦
             HeckeCosetModule.mem_support_iff.mp hD (by change -(a D) = 0; simp [h0])) } :
      Subring (𝕋 (Delta0 N) (G0Q N) ℤ))) hx

/-- `heckeGamma0ToLevelOne` sends `diagElemGamma0 N ![a, d]` to `heckeTDiag a d`. -/
theorem heckeGamma0ToLevelOne_diagElemGamma0 (N : ℕ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (had : a ∣ d) (hcop : Nat.Coprime a N) :
    heckeGamma0ToLevelOne N (diagElemGamma0 N ![a, d]) = heckeTDiag a d := by
  have hpos : ∀ i : Fin 2, 0 < (![a, d] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  rw [diagElemGamma0_of_pos_of_coprime N hpos (by simpa using hcop),
    heckeGamma0ToLevelOne_single, toLevelOneCoset_diagCosetGamma0,
    heckeTDiag_eq_diagElem hd had, diagElem_def]

/-- `heckeGamma0ToLevelOne` sends `heckeTScalarGamma0 N c` to `heckeTScalar c`. -/
theorem heckeGamma0ToLevelOne_heckeTScalarGamma0 (N : ℕ) {c : ℕ} (hc : Nat.Coprime c N) :
    heckeGamma0ToLevelOne N (heckeTScalarGamma0 N c) = heckeTScalar c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [heckeTScalarGamma0_zero, heckeTScalar_zero, map_zero]
  · rw [heckeTScalarGamma0_def, heckeTScalar_def]
    exact heckeGamma0ToLevelOne_diagElemGamma0 N (Nat.pos_of_ne_zero hc0)
      (Nat.pos_of_ne_zero hc0) dvd_rfl hc

private lemma heckeGamma0ToLevelOne_heckeTGeneratorRecGamma0 (N : ℕ) [NeZero N] {p : ℕ}
    (hp : p.Prime) (hpN : Nat.Coprime p N) :
    ∀ r : ℕ, heckeGamma0ToLevelOne N (heckeTGeneratorRecGamma0 N p r) = heckeT (p ^ r) := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => rw [heckeTGeneratorRecGamma0_zero, heckeGamma0ToLevelOne_one, pow_zero, heckeT_one]
    | 1 => rw [heckeTGeneratorRecGamma0_one, heckeTGeneratorGamma0_def, pow_one, heckeT_prime p hp]
           exact heckeGamma0ToLevelOne_diagElemGamma0 N Nat.one_pos hp.pos (one_dvd p)
             (Nat.coprime_one_left N)
    | m + 2 =>
      rw [heckeTGeneratorRecGamma0_succ_succ, map_sub]
      have hrec_sup : ∀ s, ∀ D ∈ (heckeTGeneratorRecGamma0 N p s).support, CoprimeDetCoset N N D :=
        fun s ↦ support_subset_coprimeDet_of_mem_closure N (by
          rw [← heckeTCompositeGamma0_prime_pow N hp s]
          exact heckeTCompositeGamma0_mem_closure_coprimeDetCoset N (hpN.pow_left s))
      have hS_sup : ∀ D ∈ (((p : ℤ) • heckeTScalarGamma0 N p)).support, CoprimeDetCoset N N D :=
        fun D hD ↦ by
          have hD' : D ∈ (heckeTScalarGamma0 N p).support := Finsupp.support_smul hD
          rw [heckeTScalarGamma0_of_coprime N hp.pos hpN] at hD'
          exact eq_of_mem_support_single hD' ▸ coprimeDetCoset_diagCosetGamma0_of_coprime N
            (fun i ↦ by fin_cases i <;> exact hp.pos) (fun _ ↦ by simpa using hpN)
            (by simpa using hpN.mul_left hpN)
      rw [heckeGamma0ToLevelOne_mul_of_coprimeDet N (heckeTGeneratorRecGamma0_one N p ▸ hrec_sup 1)
          (hrec_sup (m + 1)), heckeGamma0ToLevelOne_mul_of_coprimeDet N hS_sup (hrec_sup m),
        map_smul, heckeGamma0ToLevelOne_heckeTScalarGamma0 N hpN,
        ← heckeTGeneratorRecGamma0_one N p, ih 1 (by omega), pow_one, ih (m + 1) (by omega),
        ih m (by omega), smul_mul_assoc]
      simpa [Nat.add_sub_cancel] using (HeckeRing.GL2.heckeT_prime_pow_recurrence (p := p)
        (hp := hp) (m + 1) (Nat.succ_pos m)).symm

/-- For $m \neq 0$ coprime to $N$, `heckeGamma0ToLevelOne N` maps `heckeTCompositeGamma0 N m` to
`HeckeRing.GL2.heckeT m`. -/
theorem heckeGamma0ToLevelOne_heckeTCompositeGamma0 (N : ℕ) [NeZero N] {m : ℕ} (hm : m ≠ 0)
    (hcop : Nat.Coprime m N) :
    heckeGamma0ToLevelOne N (heckeTCompositeGamma0 N m) = heckeT m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; rw [heckeTCompositeGamma0_one, heckeGamma0ToLevelOne_one, heckeT_one]
    · rw [heckeTCompositeGamma0_of_one_lt N (by omega)]
      set p := m.minFac; set v := m.factorization p; set m' := m / p ^ v
      have hp := Nat.minFac_prime hm1; have hpN := hcop.coprime_dvd_left (Nat.minFac_dvd m)
      have hm_eq : p ^ v * m' = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hm'N : Nat.Coprime m' N := hcop.coprime_dvd_left ⟨p ^ v, by rw [mul_comm, hm_eq]⟩
      have hv_pos := (Nat.Prime.factorization_pos_of_dvd hp hm (Nat.minFac_dvd m)).ne'
      rw [heckeGamma0ToLevelOne_mul_of_coprimeDet N (support_subset_coprimeDet_of_mem_closure N
          (by rw [← heckeTCompositeGamma0_prime_pow N hp v]
              exact heckeTCompositeGamma0_mem_closure_coprimeDetCoset N (hpN.pow_left v)))
          (support_subset_coprimeDet_of_mem_closure N
            (heckeTCompositeGamma0_mem_closure_coprimeDetCoset N hm'N)),
        heckeGamma0ToLevelOne_heckeTGeneratorRecGamma0 N hp hpN v,
        ih m' (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (one_lt_pow₀ hp.one_lt hv_pos))
          (fun h0 ↦ hm (by rw [← hm_eq, h0, mul_zero])) hm'N,
        HeckeRing.GL2.heckeT_mul_of_coprime (p ^ v) m' ((Nat.coprime_ordCompl hp hm).pow_left v),
        hm_eq]

private noncomputable def levelOneCosetLiftBasis (N : ℕ)
    (E : HeckeCoset (posDetInt 2) (SLnZ 2) (SLnZ 2)) :
    𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ := by classical
  exact if h : ∃ D, CoprimeDetCoset N N D ∧ toLevelOneCoset N D = E then
    HeckeCosetModule.single ℤ h.choose 1 else 0

/-- Inverse coprime lift from `IntegralHeckeRing 2` to $\mathbb{T}(\Delta_0(N), \Gamma_0(N))$,
sending coprime-determinant cosets to their unique preimages and others to $0$. -/
noncomputable def heckeLevelOneToGamma0 (N : ℕ) :
    IntegralHeckeRing 2 →ₗ[ℤ] 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun y ↦ y.sum fun E c ↦ c • levelOneCosetLiftBasis N E
      map_zero' := by rw [HeckeCosetModule.sum_def]; simp
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_smul ℤ _)
        (fun _ _ _ ↦ add_smul _ _ _) }

private lemma heckeLevelOneToGamma0_single (N : ℕ)
    (E : HeckeCoset (posDetInt 2) (SLnZ 2) (SLnZ 2)) (c : ℤ) :
    heckeLevelOneToGamma0 N (HeckeCosetModule.single ℤ E c) = c • levelOneCosetLiftBasis N E :=
  HeckeCosetModule.sum_single_index ℤ (F := fun E c ↦ c • levelOneCosetLiftBasis N E)
    (zero_smul ℤ _)

/-- On the image of a `CoprimeDetCoset N N` coset, `heckeLevelOneToGamma0 N` recovers it. -/
@[simp]
theorem heckeLevelOneToGamma0_single_of_coprimeDet (N : ℕ)
    {D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))}
    (hD : CoprimeDetCoset N N D) (c : ℤ) :
    heckeLevelOneToGamma0 N (HeckeCosetModule.single ℤ (toLevelOneCoset N D) c) =
      HeckeCosetModule.single ℤ D c := by
  have hex : ∃ D', CoprimeDetCoset N N D' ∧ toLevelOneCoset N D' = toLevelOneCoset N D :=
    ⟨D, hD, rfl⟩
  rw [heckeLevelOneToGamma0_single]; simp only [levelOneCosetLiftBasis, dite_eq_left hex,
    toLevelOneCoset_injOn N hex.choose_spec.1 hD hex.choose_spec.2]
  rw [← HeckeCosetModule.smul_single_one ℤ D c]; convert rfl; exact smul_hecke_eq_zsmul.symm

/-- Outside the coprime-determinant image, `heckeLevelOneToGamma0 N` vanishes on a basis coset. -/
theorem heckeLevelOneToGamma0_single_of_not_mem_image (N : ℕ)
    {E : HeckeCoset (posDetInt 2) (SLnZ 2) (SLnZ 2)}
    (hE : E ∉ toLevelOneCoset N '' {D | CoprimeDetCoset N N D}) (c : ℤ) :
    heckeLevelOneToGamma0 N (HeckeCosetModule.single ℤ E c) = 0 := by
  rw [heckeLevelOneToGamma0_single]; simp only [levelOneCosetLiftBasis,
    dite_eq_right (show ¬ ∃ D, CoprimeDetCoset N N D ∧ toLevelOneCoset N D = E from
      fun ⟨D, hD, hEq⟩ ↦ hE ⟨D, hD, hEq⟩), smul_zero]

/-- `heckeLevelOneToGamma0 N` maps $1$ to $1$. -/
@[simp]
theorem heckeLevelOneToGamma0_one (N : ℕ) : heckeLevelOneToGamma0 N 1 = 1 := by
  have hmap1 : toLevelOneCoset N 1 = 1 := by
    rw [HeckeCoset.one_def, HeckeCoset.one_def, toLevelOneCoset_mk]; rfl
  rw [HeckeCosetModule.one_def, HeckeCosetModule.one_def, ← hmap1]
  exact heckeLevelOneToGamma0_single_of_coprimeDet N (coprimeDetCoset_one N) 1

/-- Left-inverse identity on elements supported on `CoprimeDetCoset N N`. -/
theorem heckeLevelOneToGamma0_heckeGamma0ToLevelOne_of_coprimeDet (N : ℕ)
    {x : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ}
    (hx : ∀ D ∈ x.support, CoprimeDetCoset N N D) :
    heckeLevelOneToGamma0 N (heckeGamma0ToLevelOne N x) = x := by
  conv_lhs => rw [← HeckeCosetModule.sum_single ℤ x]
  conv_rhs => rw [← HeckeCosetModule.sum_single ℤ x]
  rw [HeckeCosetModule.sum_def, map_sum, map_sum]; exact Finset.sum_congr rfl fun D hD ↦ by
    rw [heckeGamma0ToLevelOne_single, heckeLevelOneToGamma0_single_of_coprimeDet N (hx D hD)]

/-- Right-inverse identity on level-one elements supported on the coprime-determinant image. -/
theorem heckeGamma0ToLevelOne_heckeLevelOneToGamma0_of_coprimeDet (N : ℕ)
    {y : IntegralHeckeRing 2}
    (hy : ∀ E ∈ y.support, E ∈ toLevelOneCoset N '' {D | CoprimeDetCoset N N D}) :
    heckeGamma0ToLevelOne N (heckeLevelOneToGamma0 N y) = y := by
  conv_lhs => rw [← HeckeCosetModule.sum_single ℤ y]
  conv_rhs => rw [← HeckeCosetModule.sum_single ℤ y]
  rw [HeckeCosetModule.sum_def, map_sum, map_sum]; exact Finset.sum_congr rfl fun E hE ↦ by
    obtain ⟨D, hD, rfl⟩ := hy E hE
    rw [heckeLevelOneToGamma0_single_of_coprimeDet N hD, heckeGamma0ToLevelOne_single]

private lemma support_heckeLevelOneToGamma0_subset_coprimeDet (N : ℕ) (y : IntegralHeckeRing 2) :
    ∀ D ∈ (heckeLevelOneToGamma0 N y).support, CoprimeDetCoset N N D := by
  induction y using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd f g hf hg => rw [map_add]; exact support_add_subset hf hg
  | hsingle E c =>
    intro D hD; by_cases hex : ∃ D', CoprimeDetCoset N N D' ∧ toLevelOneCoset N D' = E
    · obtain ⟨D', hD', rfl⟩ := hex
      rw [heckeLevelOneToGamma0_single_of_coprimeDet N hD' c] at hD
      exact eq_of_mem_support_single hD ▸ hD'
    · rw [heckeLevelOneToGamma0_single_of_not_mem_image N (fun ⟨D', hD', hEq⟩ ↦
        hex ⟨D', hD', hEq⟩) c] at hD; simp at hD

/-- `heckeLevelOneToGamma0 N` lifts `heckeTDiag a d` to `diagElemGamma0 N ![a, d]`. -/
theorem heckeLevelOneToGamma0_heckeTDiag (N : ℕ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (had : a ∣ d) (hcop : Nat.Coprime (a * d) N) :
    heckeLevelOneToGamma0 N (heckeTDiag a d) = diagElemGamma0 N ![a, d] := by
  have haN := hcop.coprime_dvd_left (dvd_mul_right a d)
  have hpos : ∀ i : Fin 2, 0 < (![a, d] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  rw [← heckeGamma0ToLevelOne_diagElemGamma0 N ha hd had haN,
    diagElemGamma0_of_pos_of_coprime N hpos (by simpa using haN), heckeGamma0ToLevelOne_single]
  exact heckeLevelOneToGamma0_single_of_coprimeDet N
    (coprimeDetCoset_diagCosetGamma0_of_coprime N hpos (fun _ ↦ by simpa using haN)
      (by simpa using hcop)) 1

/-- `heckeLevelOneToGamma0 N` lifts `heckeTScalar c` to `heckeTScalarGamma0 N c`. -/
theorem heckeLevelOneToGamma0_heckeTScalar (N : ℕ) {c : ℕ} (hc : Nat.Coprime c N) :
    heckeLevelOneToGamma0 N (heckeTScalar c) = heckeTScalarGamma0 N c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [heckeTScalar_zero, heckeTScalarGamma0_zero, map_zero]
  · rw [heckeTScalar_def, heckeTScalarGamma0_def]
    exact heckeLevelOneToGamma0_heckeTDiag N (Nat.pos_of_ne_zero hc0) (Nat.pos_of_ne_zero hc0)
      dvd_rfl (hc.mul_left hc)

/-- For $m \neq 0$ coprime to $N$, `heckeLevelOneToGamma0 N` lifts `heckeT m` to
`heckeTCompositeGamma0 N m`. -/
theorem heckeLevelOneToGamma0_heckeT (N : ℕ) [NeZero N] {m : ℕ} (hm : m ≠ 0)
    (hcop : Nat.Coprime m N) :
    heckeLevelOneToGamma0 N (heckeT m) = heckeTCompositeGamma0 N m := by
  rw [← heckeGamma0ToLevelOne_heckeTCompositeGamma0 N hm hcop]
  exact heckeLevelOneToGamma0_heckeGamma0ToLevelOne_of_coprimeDet N <|
    support_subset_coprimeDet_of_mem_closure N
      (heckeTCompositeGamma0_mem_closure_coprimeDetCoset N hcop)

/-- `heckeLevelOneToGamma0 N` preserves multiplication on coprime-determinant elements. -/
theorem heckeLevelOneToGamma0_mul_of_coprimeDet (N : ℕ) [NeZero N] {x y : IntegralHeckeRing 2}
    (hx : ∀ E ∈ x.support, E ∈ toLevelOneCoset N '' {D | CoprimeDetCoset N N D})
    (hy : ∀ E ∈ y.support, E ∈ toLevelOneCoset N '' {D | CoprimeDetCoset N N D}) :
    heckeLevelOneToGamma0 N (x * y) =
      heckeLevelOneToGamma0 N x * heckeLevelOneToGamma0 N y := by
  have hsupx := support_heckeLevelOneToGamma0_subset_coprimeDet N x
  have hsupy := support_heckeLevelOneToGamma0_subset_coprimeDet N y
  rw [show x * y = heckeGamma0ToLevelOne N (heckeLevelOneToGamma0 N x * heckeLevelOneToGamma0 N y)
    by rw [heckeGamma0ToLevelOne_mul_of_coprimeDet N hsupx hsupy,
      heckeGamma0ToLevelOne_heckeLevelOneToGamma0_of_coprimeDet N hx,
      heckeGamma0ToLevelOne_heckeLevelOneToGamma0_of_coprimeDet N hy]]
  exact heckeLevelOneToGamma0_heckeGamma0ToLevelOne_of_coprimeDet N
    (support_mul_subset_coprimeDet N hsupx hsupy)

/-- Coprime multiplicativity of `heckeLevelOneToGamma0 N` on `HeckeRing.GL2.heckeT`. -/
theorem heckeLevelOneToGamma0_heckeT_mul (N : ℕ) [NeZero N] {m n : ℕ}
    (hm : Nat.Coprime m N) (hn : Nat.Coprime n N) :
    heckeLevelOneToGamma0 N (heckeT m * heckeT n) =
      heckeLevelOneToGamma0 N (heckeT m) * heckeLevelOneToGamma0 N (heckeT n) := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0; · simp [heckeT_zero]
  rcases eq_or_ne n 0 with rfl | hn0; · simp [heckeT_zero]
  have hsup : ∀ {r : ℕ}, r ≠ 0 → Nat.Coprime r N → ∀ E ∈ (heckeT r).support,
      E ∈ toLevelOneCoset N '' {D | CoprimeDetCoset N N D} := fun hr0 hr E hE ↦ by
    rw [← heckeGamma0ToLevelOne_heckeTCompositeGamma0 N hr0 hr] at hE
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hE)
    exact ⟨D, support_subset_coprimeDet_of_mem_closure N
      (heckeTCompositeGamma0_mem_closure_coprimeDetCoset N hr) D hD, rfl⟩
  exact heckeLevelOneToGamma0_mul_of_coprimeDet N (hsup hm0 hm) (hsup hn0 hn)

/-! ### 3. $\Gamma_0(N)$ Hecke Ring Action and Commutation with Coprime Atkin–Lehner Operators -/
private noncomputable def conjEndRingHom {R V W : Type*} [Semiring R] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (φ : R →+* Module.End ℂ V) :
    R →+* Module.End ℂ W where
  toFun T := e.conj (φ T)
  map_one' := LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  map_mul' _ _ := LinearMap.ext fun _ ↦ by rw [map_mul]; simp [LinearEquiv.conj_apply]
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Ring homomorphism giving the $\Gamma_0(N)$ Hecke ring action on $M_k(\Gamma_0(N))$. -/
noncomputable def heckeRingHomGamma0ModularForm (N : ℕ) [NeZero N] (k : ℤ) :
    𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ →+*
      Module.End ℂ (ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  conjEndRingHom (TauCeti.modFormCharSpaceOneEquiv N k) (heckeRingHomCharSpace k 1)

/-- Application rule for `heckeRingHomGamma0ModularForm`. -/
@[simp]
theorem heckeRingHomGamma0ModularForm_apply (N : ℕ) [NeZero N] (k : ℤ)
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    heckeRingHomGamma0ModularForm N k T f =
      TauCeti.modFormCharSpaceOneEquiv N k
        (heckeRingHomCharSpace k 1 T ((TauCeti.modFormCharSpaceOneEquiv N k).symm f)) :=
  LinearEquiv.conj_apply_apply (TauCeti.modFormCharSpaceOneEquiv N k)
    (heckeRingHomCharSpace k 1 T) f

/-- Ring homomorphism giving the $\Gamma_0(N)$ Hecke ring action on $S_k(\Gamma_0(N))$. -/
noncomputable def heckeRingHomGamma0CuspForm (N : ℕ) [NeZero N] (k : ℤ) :
    𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ →+*
      Module.End ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  conjEndRingHom (TauCeti.cuspFormCharSpaceOneEquiv N k) (heckeRingHomCuspCharSpace k 1)

/-- Application rule for `heckeRingHomGamma0CuspForm`. -/
@[simp]
theorem heckeRingHomGamma0CuspForm_apply (N : ℕ) [NeZero N] (k : ℤ)
    (T : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    heckeRingHomGamma0CuspForm N k T f =
      TauCeti.cuspFormCharSpaceOneEquiv N k
        (heckeRingHomCuspCharSpace k 1 T ((TauCeti.cuspFormCharSpaceOneEquiv N k).symm f)) :=
  LinearEquiv.conj_apply_apply (TauCeti.cuspFormCharSpaceOneEquiv N k)
    (heckeRingHomCuspCharSpace k 1 T) f

/-- On single basis cosets, `heckeRingHomGamma0ModularForm` agrees with the slash operator. -/
@[simp]
theorem heckeRingHomGamma0ModularForm_single_one (N : ℕ) [NeZero N] (k : ℤ)
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))) :
    heckeRingHomGamma0ModularForm N k (HeckeCosetModule.single ℤ D 1) =
      heckeSlashGamma0ModularFormEnd k D := LinearMap.ext fun _ ↦ DFunLike.coe_injective <| by
    rw [heckeRingHomGamma0ModularForm_apply, heckeRingHomCharSpace_apply,
    twistedHeckeSlashModularFormCharLinearMap_single, one_smul,
    TauCeti.coe_modFormCharSpaceOneEquiv_apply, coe_twistedHeckeSlashModularFormCharEnd,
    TauCeti.coe_modFormCharSpaceOneEquiv_symm_apply, ModularForm.coe_restrict,
    twistedHeckeSlashSum_eq_heckeSlashSum, coe_heckeSlashGamma0ModularFormEnd]

/-- On single basis cosets, `heckeRingHomGamma0CuspForm` agrees with the slash operator. -/
@[simp]
theorem heckeRingHomGamma0CuspForm_single_one (N : ℕ) [NeZero N] (k : ℤ)
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))) :
    heckeRingHomGamma0CuspForm N k (HeckeCosetModule.single ℤ D 1) =
      heckeSlashGamma0CuspFormEnd k D := LinearMap.ext fun _ ↦ DFunLike.coe_injective <| by
    rw [heckeRingHomGamma0CuspForm_apply, heckeRingHomCuspCharSpace_apply,
      twistedHeckeSlashCuspFormCharLinearMap_single, one_smul,
      TauCeti.coe_cuspFormCharSpaceOneEquiv_apply, coe_twistedHeckeSlashCuspFormCharEnd,
      TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply, CuspForm.coe_restrict,
      twistedHeckeSlashSum_eq_heckeSlashSum, coe_heckeSlashGamma0CuspFormEnd]

/-- On $S_k(\Gamma_0(N))$, $\mathcal{W}_Q$ commutes with `heckeTCompositeGamma0 N m`. -/
theorem commute_normalizedAtkinLehnerOperatorCusp_heckeTCompositeGamma0 {N Q m : ℕ} [NeZero N]
    (h : Q ∥ N) (hm : Nat.Coprime m Q) (k : ℤ) :
    Commute (h.normalizedAtkinLehnerOperatorCusp k)
      (heckeRingHomGamma0CuspForm N k (heckeTCompositeGamma0 N m)) :=
  commute_map_heckeTCompositeGamma0_of_forall_coprimeDetCoset N _ hm fun _ hD ↦ by
    rw [heckeRingHomGamma0CuspForm_single_one]
    exact h.commute_normalizedAtkinLehnerOperatorCusp_heckeSlashGamma0CuspFormEnd hD

/-- Raw Atkin–Lehner $W_Q$ commutation on $S_k(\Gamma_0(N))$ for $\gcd(m, Q) = 1$. -/
theorem commute_atkinLehnerOperatorCusp_heckeTCompositeGamma0 {N Q m : ℕ} [NeZero N]
    (h : Q ∥ N) (hm : Nat.Coprime m Q) (k : ℤ) :
    Commute (h.atkinLehnerOperatorCusp k)
      (heckeRingHomGamma0CuspForm N k (heckeTCompositeGamma0 N m)) :=
  commute_map_heckeTCompositeGamma0_of_forall_coprimeDetCoset N _ hm fun _ hD ↦ by
    have hM := TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix h
    rw [heckeRingHomGamma0CuspForm_single_one,
      show h.atkinLehnerOperatorCusp k = TauCeti.atkinLehnerOperatorCusp h.pos h.dvd hM k from
        LinearMap.ext fun f ↦ h.atkinLehnerOperatorCusp_eq hM f]
    exact TauCeti.commute_atkinLehnerOperatorCusp_heckeSlashGamma0CuspFormEnd h.pos h.dvd hM hD

/-- On $M_k(\Gamma_0(N))$, $\mathcal{W}_Q$ commutes with `heckeTCompositeGamma0 N m`. -/
theorem commute_normalizedAtkinLehnerOperator_heckeTCompositeGamma0 {N Q m : ℕ} [NeZero N]
    (h : Q ∥ N) (hm : Nat.Coprime m Q) (k : ℤ) :
    Commute (h.normalizedAtkinLehnerOperator k)
      (heckeRingHomGamma0ModularForm N k (heckeTCompositeGamma0 N m)) :=
  commute_map_heckeTCompositeGamma0_of_forall_coprimeDetCoset N _ hm fun _ hD ↦ by
    rw [heckeRingHomGamma0ModularForm_single_one]
    exact h.commute_normalizedAtkinLehnerOperator_heckeSlashGamma0ModularFormEnd hD

/-- Raw Atkin–Lehner $W_Q$ commutation on $M_k(\Gamma_0(N))$ for $\gcd(m, Q) = 1$. -/
theorem commute_atkinLehnerOperator_heckeTCompositeGamma0 {N Q m : ℕ} [NeZero N]
    (h : Q ∥ N) (hm : Nat.Coprime m Q) (k : ℤ) :
    Commute (h.atkinLehnerOperator k)
      (heckeRingHomGamma0ModularForm N k (heckeTCompositeGamma0 N m)) :=
  commute_map_heckeTCompositeGamma0_of_forall_coprimeDetCoset N _ hm fun _ hD ↦ by
    have hM := TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix h
    rw [heckeRingHomGamma0ModularForm_single_one,
      show h.atkinLehnerOperator k = TauCeti.atkinLehnerOperator h.pos h.dvd hM k from
        LinearMap.ext fun f ↦ h.atkinLehnerOperator_eq hM f]
    exact TauCeti.commute_atkinLehnerOperator_heckeSlashGamma0ModularFormEnd h.pos h.dvd hM hD

/-- For $\gcd(m, N) = 1$, lifted `heckeT m` commutes with $\mathcal{W}_Q$ on $S_k(\Gamma_0(N))$. -/
theorem heckeT_commutes_coprime_atkinLehner {N Q m : ℕ} [NeZero N] (h : Q ∥ N)
    (hm : Nat.Coprime m N) (k : ℤ) :
    Commute (h.normalizedAtkinLehnerOperatorCusp k)
      (heckeRingHomGamma0CuspForm N k (heckeLevelOneToGamma0 N (heckeT m))) := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp [heckeT_zero]
  rw [heckeLevelOneToGamma0_heckeT N hm0 hm]
  exact commute_normalizedAtkinLehnerOperatorCusp_heckeTCompositeGamma0 h
    (hm.coprime_dvd_right h.dvd) k

/-- Raw Atkin–Lehner counterpart of `heckeT_commutes_coprime_atkinLehner` on $S_k(\Gamma_0(N))$. -/
theorem heckeT_commutes_coprime_atkinLehner_rawCusp {N Q m : ℕ} [NeZero N] (h : Q ∥ N)
    (hm : Nat.Coprime m N) (k : ℤ) :
    Commute (h.atkinLehnerOperatorCusp k)
      (heckeRingHomGamma0CuspForm N k (heckeLevelOneToGamma0 N (heckeT m))) := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp [heckeT_zero]
  rw [heckeLevelOneToGamma0_heckeT N hm0 hm]
  exact commute_atkinLehnerOperatorCusp_heckeTCompositeGamma0 h (hm.coprime_dvd_right h.dvd) k

/-- Modular-form counterpart of `heckeT_commutes_coprime_atkinLehner` on $M_k(\Gamma_0(N))$. -/
theorem heckeT_commutes_coprime_atkinLehner_modularForm {N Q m : ℕ} [NeZero N] (h : Q ∥ N)
    (hm : Nat.Coprime m N) (k : ℤ) :
    Commute (h.normalizedAtkinLehnerOperator k)
        (heckeRingHomGamma0ModularForm N k (heckeLevelOneToGamma0 N (heckeT m))) ∧
      Commute (h.atkinLehnerOperator k)
        (heckeRingHomGamma0ModularForm N k (heckeLevelOneToGamma0 N (heckeT m))) := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp [heckeT_zero]
  rw [heckeLevelOneToGamma0_heckeT N hm0 hm]
  exact ⟨commute_normalizedAtkinLehnerOperator_heckeTCompositeGamma0 h
      (hm.coprime_dvd_right h.dvd) k,
    commute_atkinLehnerOperator_heckeTCompositeGamma0 h (hm.coprime_dvd_right h.dvd) k⟩

/-- The operator `heckeTCompositeGamma0 N m` preserves $S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
theorem heckeRingHomGamma0CuspForm_heckeTCompositeGamma0_mem_cuspFormsNewGamma0
    {N : ℕ} [NeZero N] (m : ℕ) {k : ℤ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : f ∈ ModularForm.cuspFormsNewGamma0 N k) :
    heckeRingHomGamma0CuspForm N k (heckeTCompositeGamma0 N m) f ∈
      ModularForm.cuspFormsNewGamma0 N k := by
  rw [ModularForm.mem_cuspFormsNewGamma0_iff] at hf ⊢
  rw [heckeRingHomGamma0CuspForm_apply, ← TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]
  exact TauCeti.coe_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_cuspFormsNew m <|
    by rwa [TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply]

/-- Restriction of lifted `heckeT m` ($\gcd(m, N) = 1$) to $S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
noncomputable def heckeTNewEnd {N m : ℕ} [NeZero N] (hm : Nat.Coprime m N) (k : ℤ) :
    Module.End ℂ (ModularForm.cuspFormsNewGamma0 N k) :=
  (heckeRingHomGamma0CuspForm N k (heckeLevelOneToGamma0 N (heckeT m))).restrict fun _ hf ↦ by
    rcases eq_or_ne m 0 with rfl | hm0; · simp [heckeT_zero]
    rw [heckeLevelOneToGamma0_heckeT N hm0 hm]
    exact heckeRingHomGamma0CuspForm_heckeTCompositeGamma0_mem_cuspFormsNewGamma0 m hf

/-- Coercion rule for `heckeTNewEnd`. -/
@[simp, grind =]
theorem coe_heckeTNewEnd_apply {N m : ℕ} [NeZero N] (hm : Nat.Coprime m N) (k : ℤ)
    (f : ModularForm.cuspFormsNewGamma0 N k) :
    (heckeTNewEnd hm k f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) =
      heckeRingHomGamma0CuspForm N k (heckeLevelOneToGamma0 N (heckeT m)) f.1 := by rfl

/-- On $S_k^{\mathrm{new}}(\Gamma_0(N))$, `heckeTNewEnd` commutes with
`normalizedAtkinLehnerNewEnd`. -/
theorem heckeT_commutes_coprime_normalizedAtkinLehnerNewEnd {N Q m : ℕ} [NeZero N]
    (h : Q ∥ N) (hm : Nat.Coprime m N) (k : ℤ) :
    Commute (ModularForm.normalizedAtkinLehnerNewEnd h k) (heckeTNewEnd hm k) :=
  LinearMap.ext fun f ↦ Subtype.ext <| by
    simpa [mul_apply_eq_comp, ModularForm.coe_normalizedAtkinLehnerNewEnd_apply,
      coe_heckeTNewEnd_apply] using
      LinearMap.congr_fun (heckeT_commutes_coprime_atkinLehner h hm k).eq f.1

/-! ### 4. Level-Raising Intertwining with the Atkin–Lehner Divisor Swap -/
private lemma nat_gcd_mul_of_coprime {a b c : ℕ} (hab : Nat.Coprime a b) :
    Nat.gcd (a * b) c = Nat.gcd a c * Nat.gcd b c := by
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul c hab, Nat.gcd_comm, Nat.gcd_comm c b]

/-- For $Q \parallel N$ and $M \mid N$, $\gcd(Q, M)$ is an exact divisor of $M$. -/
theorem exactDivisorGcd {N Q M : ℕ} (hQ : Q ∥ N) (hMN : M ∣ N) : Nat.gcd Q M ∥ M := by
  rcases eq_or_ne M 0 with rfl | hM0
  · obtain rfl : N = 0 := zero_dvd_iff.mp hMN
    obtain rfl : Q = 1 := TauCeti.Nat.isExactDivisor_zero_iff.mp hQ; simp
  · refine ⟨Nat.gcd_dvd_right Q M, ?_⟩
    have hM_eq : M = Nat.gcd Q M * Nat.gcd (N / Q) M := by
      have h1 := Nat.gcd_eq_right ((Nat.mul_div_cancel' hQ.dvd).symm ▸ hMN)
      rw [nat_gcd_mul_of_coprime hQ.coprime] at h1; exact h1.symm
    rw [Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_left M hQ.pos) (by rw [mul_comm, ← hM_eq])]
    exact (hQ.coprime.coprime_dvd_left (Nat.gcd_dvd_left Q M)).coprime_dvd_right
      (Nat.gcd_dvd_left (N / Q) M)

private lemma exactDivisor_divisor_decomp {N Q M : ℕ} (hQ : Q ∥ N) (hMN : M ∣ N)
    (e : (N / M).divisors) :
    let Q₁ := Nat.gcd Q M; let R := N / Q; let M' := Nat.gcd R M
    let q := Q / Q₁; let r := R / M'; let d₁ := Nat.gcd e.1 q
    M = Q₁ * M' ∧ N = Q * R ∧ N / M = q * r ∧ Nat.Coprime q r ∧ Q₁ ∣ Q ∧ M' ∣ R ∧
      e.1 / d₁ ∣ r := by
  intro Q₁ R M' q r d₁
  have hM0 : M ≠ 0 := fun h0 ↦ (Nat.mem_divisors.mp e.2).2 (by simp [h0])
  have hN_eq : Q * R = N := Nat.mul_div_cancel' hQ.dvd; have hM_eq : M = Q₁ * M' := by
    have h1 := Nat.gcd_eq_right (hN_eq.symm ▸ hMN)
    rw [nat_gcd_mul_of_coprime hQ.coprime] at h1; exact h1.symm
  have hQ1_dvd : Q₁ ∣ Q := Nat.gcd_dvd_left Q M; have hM'_dvd : M' ∣ R := Nat.gcd_dvd_left R M
  have hcop : Nat.Coprime q r :=
    (hQ.coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hQ1_dvd)).coprime_dvd_right
      (Nat.div_dvd_of_dvd hM'_dvd)
  have hNM_eq : N / M = q * r := Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hM0) <| by
    rw [show q * r * M = (Q₁ * q) * (M' * r) by rw [hM_eq]; ring,
      Nat.mul_div_cancel' hQ1_dvd, Nat.mul_div_cancel' hM'_dvd, hN_eq]
  have he_eq : e.1 = d₁ * Nat.gcd e.1 r := by
    have h1 : Nat.gcd (q * r) e.1 = e.1 := Nat.gcd_eq_right (hNM_eq ▸ Nat.dvd_of_mem_divisors e.2)
    rw [nat_gcd_mul_of_coprime hcop, Nat.gcd_comm q e.1, Nat.gcd_comm r e.1] at h1; exact h1.symm
  refine ⟨hM_eq, hN_eq.symm, hNM_eq, hcop, hQ1_dvd, hM'_dvd, ?_⟩
  rw [Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_left q (Nat.pos_of_mem_divisors e.2))
    (by rw [mul_comm, ← he_eq])]; exact Nat.gcd_dvd_right _ _

/-- Atkin–Lehner divisor-swap map on $(N / M).\mathrm{divisors}$ for arbitrary $N$, $Q \parallel N$,
and $M \mid N$, swapping the $(Q / \gcd(Q, M))$-part of $e$. -/
def levelRaiseSwapDivisor {N Q M : ℕ} (hQ : Q ∥ N) (hMN : M ∣ N)
    (e : (N / M).divisors) : (N / M).divisors :=
  let q := Q / Nat.gcd Q M; let d₁ := Nat.gcd e.1 q
  ⟨(q / d₁) * (e.1 / d₁), by
    obtain ⟨-, -, hNM_eq, -, -, -, hd₂_dvd⟩ := exactDivisor_divisor_decomp hQ hMN e
    exact Nat.mem_divisors.mpr
      ⟨(Nat.mul_dvd_mul (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right e.1 q)) hd₂_dvd).trans
          (dvd_of_eq hNM_eq.symm), (Nat.mem_divisors.mp e.2).2⟩⟩

/-- Value formula for `levelRaiseSwapDivisor`. -/
theorem val_levelRaiseSwapDivisor {N Q M : ℕ} (hQ : Q ∥ N) (hMN : M ∣ N)
    (e : (N / M).divisors) :
    (levelRaiseSwapDivisor hQ hMN e).1 =
      (Q / Nat.gcd Q M) / Nat.gcd e.1 (Q / Nat.gcd Q M) *
        (e.1 / Nat.gcd e.1 (Q / Nat.gcd Q M)) := by rfl

/-- `levelRaiseSwapDivisor` is involutive for arbitrary $N$, $Q \parallel N$, and $M \mid N$. -/
theorem levelRaiseSwapDivisor_involutive {N Q M : ℕ} (hQ : Q ∥ N) (hMN : M ∣ N) :
    Function.Involutive (levelRaiseSwapDivisor hQ hMN) := fun e ↦ by
  obtain ⟨-, -, -, hcop, hQ1_dvd, -, hd₂_dvd_r⟩ := exactDivisor_divisor_decomp hQ hMN e
  set q := Q / Nat.gcd Q M; set d₁ := Nat.gcd e.1 q; set e₁ := q / d₁; set d₂ := e.1 / d₁
  have hd₁_dvd_q : d₁ ∣ q := Nat.gcd_dvd_right e.1 q
  have hq_pos := Nat.div_pos (Nat.le_of_dvd hQ.pos hQ1_dvd) (Nat.gcd_pos_of_pos_left M hQ.pos)
  have he₁_pos := Nat.div_pos (Nat.le_of_dvd hq_pos hd₁_dvd_q)
    (Nat.gcd_pos_of_pos_left q (Nat.pos_of_mem_divisors e.2))
  have hgcd' : Nat.gcd (e₁ * d₂) q = e₁ := by
    rw [(hcop.symm.coprime_dvd_left hd₂_dvd_r).gcd_mul_right_cancel e₁,
      Nat.gcd_eq_left (Nat.div_dvd_of_dvd hd₁_dvd_q)]
  apply Subtype.ext; rw [val_levelRaiseSwapDivisor, val_levelRaiseSwapDivisor]
  change q / Nat.gcd (e₁ * d₂) q * ((e₁ * d₂) / Nat.gcd (e₁ * d₂) q) = e.1
  rw [hgcd', Nat.mul_div_cancel_left d₂ he₁_pos, Nat.div_eq_of_eq_mul_left he₁_pos
    (Nat.mul_div_cancel' hd₁_dvd_q).symm, Nat.mul_div_cancel' (Nat.gcd_dvd_left e.1 q)]

/-- Applying `levelRaiseSwapDivisor` twice returns the original divisor. -/
@[simp]
theorem levelRaiseSwapDivisor_self {N Q M : ℕ} (hQ : Q ∥ N) (hMN : M ∣ N)
    (e : (N / M).divisors) :
    levelRaiseSwapDivisor hQ hMN (levelRaiseSwapDivisor hQ hMN e) = e :=
  levelRaiseSwapDivisor_involutive hQ hMN e

/-- When $Q \mid M$, `levelRaiseSwapDivisor` is the identity on $(N / M).\mathrm{divisors}$. -/
@[simp]
theorem levelRaiseSwapDivisor_of_dvd {N Q M : ℕ} (hQ : Q ∥ N) (hMN : M ∣ N) (hQM : Q ∣ M)
    (e : (N / M).divisors) : levelRaiseSwapDivisor hQ hMN e = e := by
  apply Subtype.ext; rw [val_levelRaiseSwapDivisor, Nat.gcd_eq_left hQM, Nat.div_self hQ.pos]; simp

/-- At the Fricke divisor $Q = N$, `levelRaiseSwapDivisor` sends $e$ to $(N / M) / e$. -/
@[simp]
theorem val_levelRaiseSwapDivisor_fricke {N M : ℕ} (hN : N ∥ N) (hMN : M ∣ N)
    (e : (N / M).divisors) : (levelRaiseSwapDivisor hN hMN e).1 = (N / M) / e.1 := by
  rw [val_levelRaiseSwapDivisor, Nat.gcd_eq_right hMN,
    Nat.gcd_eq_left (Nat.dvd_of_mem_divisors e.2),
    Nat.div_self (Nat.pos_of_mem_divisors e.2), mul_one]

private lemma levelRaiseNewformGamma0_eq {N M : ℕ} [NeZero M] (hMN : M ∣ N) {k : ℤ}
    (g : Newform M k) (hg : g.χ = 1) (e : (N / M).divisors) :
    have : NeZero e.1 := ⟨(Nat.pos_of_mem_divisors e.2).ne'⟩
    ModularForm.levelRaiseNewformGamma0 hMN g hg e =
      TauCeti.CuspForm.levelRaise e.1
        (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd
          (mul_comm M e.1 ▸ Nat.mul_dvd_of_dvd_div hMN (Nat.dvd_of_mem_divisors e.2)))
        (g.toCuspFormGamma0 hg) := by
  have : NeZero e.1 := ⟨(Nat.pos_of_mem_divisors e.2).ne'⟩
  refine DFunLike.coe_injective <| funext fun τ ↦ by
    simpa only [CuspForm.coe_restrict, TauCeti.CuspForm.levelRaise_apply,
      HeckeRing.GL2.Newform.coe_toCuspFormGamma0] using congrArg
      (fun f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k ↦ f τ)
      (ModularForm.restrict_levelRaiseNewformGamma0 hMN g hg e)

/-- Exact intertwining of normalized Atkin–Lehner involutions with newform level-raising:
$\mathcal{W}_Q (V_e g)$ is an explicit multiple of $V_{\mathrm{swap}_Q(e)} g$. -/
theorem levelRaise_intertwines_atkinLehner_swap {N Q M : ℕ} [NeZero M] (hQ : Q ∥ N)
    (hMN : M ∣ N) {k : ℤ} (g : Newform M k) (hg : g.χ = 1) (e : (N / M).divisors) :
    hQ.normalizedAtkinLehnerOperatorCusp k (ModularForm.levelRaiseNewformGamma0 hMN g hg e) =
      (g.atkinLehnerSign hg (exactDivisorGcd hQ hMN) *
        TauCeti.atkinLehnerNormalizer (Q / Nat.gcd Q M) k *
        (Nat.gcd e.1 (Q / Nat.gcd Q M) : ℂ)⁻¹ *
        (((Q / Nat.gcd Q M) / Nat.gcd e.1 (Q / Nat.gcd Q M) : ℕ) : ℂ) ^ (k - 1)) •
      ModularForm.levelRaiseNewformGamma0 hMN g hg (levelRaiseSwapDivisor hQ hMN e) := by
  obtain ⟨hM_eq, hN_eq, -, -, hQ1_dvd, hM'_dvd, hd₂_dvd_r⟩ :=
    exactDivisor_divisor_decomp hQ hMN e
  set Q₁ := Nat.gcd Q M; set R := N / Q; set M' := Nat.gcd R M
  set q := Q / Q₁; set r := R / M'; set d₁ := Nat.gcd e.1 q; set e₁ := q / d₁
  set d₂ := e.1 / d₁; set e₂ := r / d₂; have hd₁_dvd_q : d₁ ∣ q := Nat.gcd_dvd_right e.1 q
  have hQ_fac : Q = d₁ * e₁ * Q₁ := by
    rw [Nat.mul_div_cancel' hd₁_dvd_q, mul_comm, Nat.mul_div_cancel' hQ1_dvd]
  have hN_fac : N = Q * (d₂ * e₂ * M') := by
    rw [Nat.mul_div_cancel' hd₂_dvd_r, mul_comm r M', Nat.mul_div_cancel' hM'_dvd, ← hN_eq]
  have : NeZero e.1 := ⟨(Nat.pos_of_mem_divisors e.2).ne'⟩
  have : NeZero (levelRaiseSwapDivisor hQ hMN e).1 :=
    ⟨(Nat.pos_of_mem_divisors (levelRaiseSwapDivisor hQ hMN e).2).ne'⟩
  have hlr := hQ.normalizedAtkinLehnerOperatorCusp_levelRaise
    (e := (levelRaiseSwapDivisor hQ hMN e).1) (exactDivisorGcd hQ hMN) hQ_fac hN_fac hM_eq
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left e.1 q)).symm (val_levelRaiseSwapDivisor hQ hMN e)
    (g.toCuspFormGamma0 hg)
  rw [g.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul
    hg (exactDivisorGcd hQ hMN), Nat.mul_div_cancel' hd₁_dvd_q] at hlr
  rw [levelRaiseNewformGamma0_eq hMN g hg e,
    levelRaiseNewformGamma0_eq hMN g hg (levelRaiseSwapDivisor hQ hMN e)]
  refine DFunLike.coe_injective (funext fun τ ↦ ?_)
  have hτ := congrArg (fun f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k ↦ f τ) hlr
  simp only [FunLike.coe_smul, Pi.smul_apply, TauCeti.CuspForm.levelRaise_apply,
    smul_eq_mul] at hτ ⊢; rw [hτ]; ring

private lemma atkinLehnerNormalizer_ne_zero {d : ℕ} (hd : 0 < d) (k : ℤ) :
    TauCeti.atkinLehnerNormalizer d k ≠ 0 := by
  rw [TauCeti.atkinLehnerNormalizer_def]
  exact zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd)))

/-- Raw Atkin–Lehner counterpart of `levelRaise_intertwines_atkinLehner_swap`. -/
theorem levelRaise_intertwines_atkinLehner_swap_raw {N Q M : ℕ} [NeZero M] (hQ : Q ∥ N)
    (hMN : M ∣ N) {k : ℤ} (g : Newform M k) (hg : g.χ = 1) (e : (N / M).divisors) :
    hQ.atkinLehnerOperatorCusp k (ModularForm.levelRaiseNewformGamma0 hMN g hg e) =
      ((TauCeti.atkinLehnerNormalizer (Nat.gcd Q M) k)⁻¹ *
        g.atkinLehnerSign hg (exactDivisorGcd hQ hMN) *
        (Nat.gcd e.1 (Q / Nat.gcd Q M) : ℂ)⁻¹ *
        (((Q / Nat.gcd Q M) / Nat.gcd e.1 (Q / Nat.gcd Q M) : ℕ) : ℂ) ^ (k - 1)) •
      ModularForm.levelRaiseNewformGamma0 hMN g hg (levelRaiseSwapDivisor hQ hMN e) := by
  have hQ1_pos := Nat.gcd_pos_of_pos_left M hQ.pos
  have hnorm_Q := atkinLehnerNormalizer_ne_zero hQ.pos k
  have hnorm_Q1 := atkinLehnerNormalizer_ne_zero hQ1_pos k
  have hnorm_q := atkinLehnerNormalizer_ne_zero
    (Nat.div_pos (Nat.le_of_dvd hQ.pos (Nat.gcd_dvd_left Q M)) hQ1_pos) k
  have hmain := levelRaise_intertwines_atkinLehner_swap hQ hMN g hg e
  rw [TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_def,
    LinearMap.smul_apply] at hmain
  have hinv := congrArg (fun x ↦ (TauCeti.atkinLehnerNormalizer Q k)⁻¹ • x) hmain
  rw [smul_smul, inv_mul_cancel₀ hnorm_Q, one_smul, smul_smul] at hinv; rw [hinv]; congr 1
  rw [show TauCeti.atkinLehnerNormalizer Q k = TauCeti.atkinLehnerNormalizer (Nat.gcd Q M) k *
      TauCeti.atkinLehnerNormalizer (Q / Nat.gcd Q M) k by
    rw [← TauCeti.atkinLehnerNormalizer_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left Q M)]]
  field_simp

/-- When $Q \mid M$, every $V_e g$ is a $\mathcal{W}_Q$-eigenvector with eigenvalue
`g.atkinLehnerSign`. -/
theorem levelRaise_intertwines_atkinLehner_of_dvd {N Q M : ℕ} [NeZero M] (hQ : Q ∥ N)
    (hMN : M ∣ N) (hQM : Q ∣ M) {k : ℤ} (g : Newform M k) (hg : g.χ = 1) (e : (N / M).divisors) :
    hQ.normalizedAtkinLehnerOperatorCusp k (ModularForm.levelRaiseNewformGamma0 hMN g hg e) =
      g.atkinLehnerSign hg (exactDivisorGcd hQ hMN) •
        ModularForm.levelRaiseNewformGamma0 hMN g hg e := by
  rw [levelRaise_intertwines_atkinLehner_swap hQ hMN g hg e,
    levelRaiseSwapDivisor_of_dvd hQ hMN hQM e]; congr 1
  simp [show Q / Nat.gcd Q M = 1 by rw [Nat.gcd_eq_left hQM, Nat.div_self hQ.pos],
    TauCeti.atkinLehnerNormalizer_one]

/-- Fricke ($Q = N$) specialization of `levelRaise_intertwines_atkinLehner_swap`. -/
theorem levelRaise_intertwines_fricke_swap {N M : ℕ} [NeZero M] (hN : N ∥ N)
    (hMN : M ∣ N) {k : ℤ} (g : Newform M k) (hg : g.χ = 1) (e : (N / M).divisors) :
    hN.normalizedAtkinLehnerOperatorCusp k (ModularForm.levelRaiseNewformGamma0 hMN g hg e) =
      (g.frickeSign hg * TauCeti.atkinLehnerNormalizer (N / M) k * (e.1 : ℂ)⁻¹ *
        (((N / M) / e.1 : ℕ) : ℂ) ^ (k - 1)) •
      ModularForm.levelRaiseNewformGamma0 hMN g hg (levelRaiseSwapDivisor hN hMN e) := by
  rw [levelRaise_intertwines_atkinLehner_swap hN hMN g hg e,
    show g.atkinLehnerSign hg (exactDivisorGcd hN hMN) = g.frickeSign hg by
      rw [← g.atkinLehnerSign_self hg (TauCeti.Nat.isExactDivisor_self (NeZero.ne M))]
      exact g.atkinLehnerSign_congr hg (exactDivisorGcd hN hMN)
        (TauCeti.Nat.isExactDivisor_self (NeZero.ne M)) (Nat.gcd_eq_right hMN),
    Nat.gcd_eq_right hMN, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors e.2)]

/-! ### 5. Stability of $S_k^{\mathrm{new}}(\Gamma_0(N))$ and $S_k^{\mathrm{old}}(\Gamma_0(N))$ -/
private lemma mem_iff_of_involutive_stable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : Module.End ℂ V} {S : Submodule ℂ V} (hW : Function.Involutive W)
    (hS : ∀ ⦃f⦄, f ∈ S → W f ∈ S) {f : V} : W f ∈ S ↔ f ∈ S :=
  ⟨fun hf ↦ hW f ▸ hS hf, fun hf ↦ hS hf⟩

private lemma map_eq_of_involutive_stable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : Module.End ℂ V} {S : Submodule ℂ V} (hW : Function.Involutive W)
    (hS : ∀ ⦃f⦄, f ∈ S → W f ∈ S) : S.map W = S :=
  le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ hf ↦ hS hf) fun f hf ↦ ⟨W f, hS hf, hW f⟩

private lemma raw_mem_iff_of_normalized {N d : ℕ} (hd : d ∥ N) {k : ℤ}
    {S : Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)}
    (hS : ∀ ⦃f⦄, f ∈ S → hd.normalizedAtkinLehnerOperatorCusp k f ∈ S)
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    hd.atkinLehnerOperatorCusp k f ∈ S ↔ f ∈ S := by
  rw [← S.smul_mem_iff (atkinLehnerNormalizer_ne_zero hd.pos k),
    ← show hd.normalizedAtkinLehnerOperatorCusp k f = TauCeti.atkinLehnerNormalizer d k •
      hd.atkinLehnerOperatorCusp k f by
      rw [TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_def, LinearMap.smul_apply]]
  exact mem_iff_of_involutive_stable (hd.normalizedAtkinLehnerOperatorCusp_involutive k) hS

private lemma raw_map_eq_of_normalized {N d : ℕ} (hd : d ∥ N) {k : ℤ}
    {S : Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)}
    (hS : ∀ ⦃f⦄, f ∈ S → hd.normalizedAtkinLehnerOperatorCusp k f ∈ S) :
    S.map (hd.atkinLehnerOperatorCusp k) = S := by
  refine le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun _ hf ↦ (raw_mem_iff_of_normalized hd hS).mpr hf)
    fun f hf ↦ ⟨(TauCeti.atkinLehnerNormalizer d k ^ 2) • hd.atkinLehnerOperatorCusp k f,
      Submodule.smul_mem _ _ ((raw_mem_iff_of_normalized hd hS).mpr hf), by
        rw [map_smul, hd.atkinLehnerOperatorCusp_atkinLehnerOperatorCusp, smul_smul,
          TauCeti.atkinLehnerNormalizer_sq, ← zpow_add₀ (Nat.cast_ne_zero.mpr hd.ne_zero)]; simp⟩

/-- Membership in $S_k^{\mathrm{new}}(\Gamma_0(N))$ is invariant under $\mathcal{W}_d$. -/
@[simp]
theorem normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0_iff {N d : ℕ} (hd : d ∥ N)
    {k : ℤ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    hd.normalizedAtkinLehnerOperatorCusp k f ∈ ModularForm.cuspFormsNewGamma0 N k ↔
      f ∈ ModularForm.cuspFormsNewGamma0 N k :=
  mem_iff_of_involutive_stable (hd.normalizedAtkinLehnerOperatorCusp_involutive k)
    fun _ hf ↦ ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0 hd hf

/-- Membership in $S_k^{\mathrm{old}}(\Gamma_0(N))$ is invariant under $\mathcal{W}_d$. -/
@[simp]
theorem normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOldGamma0_iff {N d : ℕ} (hd : d ∥ N)
    {k : ℤ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    hd.normalizedAtkinLehnerOperatorCusp k f ∈ ModularForm.cuspFormsOldGamma0 N k ↔
      f ∈ ModularForm.cuspFormsOldGamma0 N k :=
  mem_iff_of_involutive_stable (hd.normalizedAtkinLehnerOperatorCusp_involutive k)
    fun _ hf ↦ ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOldGamma0 hd hf

/-- The image of $S_k^{\mathrm{new}}(\Gamma_0(N))$ under $\mathcal{W}_d$ is itself. -/
theorem cuspFormsNew_atkinLehner_stable {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    (ModularForm.cuspFormsNewGamma0 N k).map (hd.normalizedAtkinLehnerOperatorCusp k) =
      ModularForm.cuspFormsNewGamma0 N k :=
  map_eq_of_involutive_stable (hd.normalizedAtkinLehnerOperatorCusp_involutive k)
    fun _ hf ↦ ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0 hd hf

/-- The image of $S_k^{\mathrm{old}}(\Gamma_0(N))$ under $\mathcal{W}_d$ is itself. -/
theorem cuspFormsOld_atkinLehner_stable {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    (ModularForm.cuspFormsOldGamma0 N k).map (hd.normalizedAtkinLehnerOperatorCusp k) =
      ModularForm.cuspFormsOldGamma0 N k :=
  map_eq_of_involutive_stable (hd.normalizedAtkinLehnerOperatorCusp_involutive k)
    fun _ hf ↦ ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOldGamma0 hd hf

/-- Membership in $S_k^{\mathrm{new}}(\Gamma_0(N))$ is invariant under the raw operator $W_d$. -/
@[simp]
theorem atkinLehnerOperatorCusp_mem_cuspFormsNewGamma0_iff {N d : ℕ} (hd : d ∥ N)
    {k : ℤ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    hd.atkinLehnerOperatorCusp k f ∈ ModularForm.cuspFormsNewGamma0 N k ↔
      f ∈ ModularForm.cuspFormsNewGamma0 N k :=
  raw_mem_iff_of_normalized hd fun _ hf ↦
    ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0 hd hf

/-- Exact image stability of $S_k^{\mathrm{new}}(\Gamma_0(N))$ under the raw operator $W_d$. -/
theorem cuspFormsNew_atkinLehner_raw_stable {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    (ModularForm.cuspFormsNewGamma0 N k).map (hd.atkinLehnerOperatorCusp k) =
      ModularForm.cuspFormsNewGamma0 N k :=
  raw_map_eq_of_normalized hd fun _ hf ↦
    ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0 hd hf

/-- Membership in $S_k^{\mathrm{old}}(\Gamma_0(N))$ is invariant under the raw operator $W_d$. -/
@[simp]
theorem atkinLehnerOperatorCusp_mem_cuspFormsOldGamma0_iff {N d : ℕ} (hd : d ∥ N)
    {k : ℤ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    hd.atkinLehnerOperatorCusp k f ∈ ModularForm.cuspFormsOldGamma0 N k ↔
      f ∈ ModularForm.cuspFormsOldGamma0 N k :=
  raw_mem_iff_of_normalized hd fun _ hf ↦
    ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOldGamma0 hd hf

/-- Exact image stability of $S_k^{\mathrm{old}}(\Gamma_0(N))$ under the raw operator $W_d$. -/
theorem cuspFormsOld_atkinLehner_raw_stable {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    (ModularForm.cuspFormsOldGamma0 N k).map (hd.atkinLehnerOperatorCusp k) =
      ModularForm.cuspFormsOldGamma0 N k :=
  raw_map_eq_of_normalized hd fun _ hf ↦
    ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOldGamma0 hd hf

/-- Involutive $\mathbb{C}$-linear equivalence induced by $\mathcal{W}_d$ on
$S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
noncomputable def normalizedAtkinLehnerNewEquiv {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    ModularForm.cuspFormsNewGamma0 N k ≃ₗ[ℂ] ModularForm.cuspFormsNewGamma0 N k where
  toLinearMap := ModularForm.normalizedAtkinLehnerNewEnd hd k
  invFun := ModularForm.normalizedAtkinLehnerNewEnd hd k
  left_inv := ModularForm.normalizedAtkinLehnerNewEnd_involutive hd k
  right_inv := ModularForm.normalizedAtkinLehnerNewEnd_involutive hd k

/-- Application rule for `normalizedAtkinLehnerNewEquiv`. -/
@[simp, grind =]
theorem normalizedAtkinLehnerNewEquiv_apply {N d : ℕ} (hd : d ∥ N) (k : ℤ)
    (f : ModularForm.cuspFormsNewGamma0 N k) :
    normalizedAtkinLehnerNewEquiv hd k f = ModularForm.normalizedAtkinLehnerNewEnd hd k f := by rfl

/-- Inverse application rule for `normalizedAtkinLehnerNewEquiv`. -/
@[simp, grind =]
theorem normalizedAtkinLehnerNewEquiv_symm_apply {N d : ℕ} (hd : d ∥ N) (k : ℤ)
    (f : ModularForm.cuspFormsNewGamma0 N k) :
    (normalizedAtkinLehnerNewEquiv hd k).symm f =
      ModularForm.normalizedAtkinLehnerNewEnd hd k f := by rfl

/-- `normalizedAtkinLehnerNewEquiv` agrees with `normalizedAtkinLehnerOperatorCuspEquiv`. -/
theorem coe_normalizedAtkinLehnerNewEquiv_apply {N d : ℕ} (hd : d ∥ N) (k : ℤ)
    (f : ModularForm.cuspFormsNewGamma0 N k) :
    (normalizedAtkinLehnerNewEquiv hd k f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) =
      hd.normalizedAtkinLehnerOperatorCuspEquiv k f.1 := by
  rw [normalizedAtkinLehnerNewEquiv_apply, ModularForm.coe_normalizedAtkinLehnerNewEnd_apply,
    hd.normalizedAtkinLehnerOperatorCuspEquiv_apply]

/-- Transported Atkin–Lehner linear equivalence on $S_k(N, 1)^{\mathrm{new}}$. -/
noncomputable def normalizedAtkinLehnerNewCharSpaceEquiv {N d : ℕ} [NeZero N] (hd : d ∥ N)
    (k : ℤ) :
    (TauCeti.cuspFormsNew N k).comap
        (TauCeti.cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)).subtype ≃ₗ[ℂ]
      (TauCeti.cuspFormsNew N k).comap
        (TauCeti.cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)).subtype :=
  (ModularForm.cuspFormsNewGamma0EquivCharSpace N k).symm.trans
    ((normalizedAtkinLehnerNewEquiv hd k).trans (ModularForm.cuspFormsNewGamma0EquivCharSpace N k))

/-- On $S_k(N, 1)$, `normalizedAtkinLehnerNewCharSpaceEquiv` agrees with
`hd.normalizedAtkinLehnerCharCuspOneEnd k`. -/
@[simp]
theorem coe_normalizedAtkinLehnerNewCharSpaceEquiv_apply {N d : ℕ} [NeZero N] (hd : d ∥ N)
    (k : ℤ)
    (g : (TauCeti.cuspFormsNew N k).comap
      (TauCeti.cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)).subtype) :
    (normalizedAtkinLehnerNewCharSpaceEquiv hd k g :
      TauCeti.cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) =
      hd.normalizedAtkinLehnerCharCuspOneEnd k g.1 := by
  rw [normalizedAtkinLehnerNewCharSpaceEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    hd.normalizedAtkinLehnerCharCuspOneEnd_apply]
  apply (TauCeti.cuspFormCharSpaceOneEquiv N k).injective; rw [LinearEquiv.apply_symm_apply]
  set x := normalizedAtkinLehnerNewEquiv hd k
    ((ModularForm.cuspFormsNewGamma0EquivCharSpace N k).symm g)
  have hsymm := ModularForm.coe_cuspFormsNewGamma0EquivCharSpace_symm_apply
    (ModularForm.cuspFormsNewGamma0EquivCharSpace N k x)
  rw [LinearEquiv.symm_apply_apply] at hsymm; rw [← hsymm]
  simp only [x, normalizedAtkinLehnerNewEquiv_apply,
    ModularForm.coe_normalizedAtkinLehnerNewEnd_apply,
    ModularForm.coe_cuspFormsNewGamma0EquivCharSpace_symm_apply]

/-! ### 6. Concrete Non-Degenerate Witnesses -/

/-- Ramanujan's discriminant cusp form $\Delta \in S_{12}(\Gamma_0(1))$ via $\Gamma_0(1) = \top$. -/
noncomputable def discriminantGamma0One : CuspForm ((Gamma0 1).map (mapGL ℝ)) 12 :=
  CuspForm.restrict (le_of_eq (by rw [CongruenceSubgroup.Gamma0_one_top, Subgroup.map_top]))
    CuspForm.discriminant

/-- `discriminantGamma0One` is nonzero in $S_{12}(\Gamma_0(1))$. -/
theorem discriminantGamma0One_ne_zero : discriminantGamma0One ≠ 0 := fun h0 ↦
  ModularForm.discriminant_ne_zero UpperHalfPlane.I <| by
    simpa [discriminantGamma0One] using
      congrArg (fun f : CuspForm ((Gamma0 1).map (mapGL ℝ)) 12 ↦ f UpperHalfPlane.I) h0

/-- Non-degenerate Atkin–Lehner newform witness: $\Delta \in S_{12}^{\mathrm{new}}(\Gamma_0(1))$
is nonzero, fixed by $\mathcal{W}_1$, acts as `normalizedAtkinLehnerNewEquiv`, and satisfies
$\mathrm{i}^{12} \cdot 1 = 1$. -/
theorem discriminantGamma0One_atkinLehner_witness :
    let h1 : 1 ∥ 1 := TauCeti.Nat.isExactDivisor_self Nat.one_ne_zero
    let f : ModularForm.cuspFormsNewGamma0 1 12 :=
      ⟨discriminantGamma0One, by simp [ModularForm.cuspFormsNewGamma0_one]⟩
    f ≠ 0 ∧ ModularForm.normalizedAtkinLehnerNewEnd h1 12 f = (1 : ℂ) • f ∧
      normalizedAtkinLehnerNewEquiv h1 12 f = f ∧ Complex.I ^ (12 : ℤ) * (1 : ℂ) = 1 :=
  ⟨fun hf ↦ discriminantGamma0One_ne_zero (congrArg Subtype.val hf),
    by rw [one_smul, ModularForm.normalizedAtkinLehnerNewEnd_one, LinearMap.id_apply],
    by rw [normalizedAtkinLehnerNewEquiv_apply, ModularForm.normalizedAtkinLehnerNewEnd_one,
      LinearMap.id_apply],
    by rw [mul_one, show (12 : ℤ) = 2 * 6 by norm_num, _root_.zpow_mul, zpow_two, Complex.I_mul_I]
       norm_num⟩

/-- Non-degenerate Hecke-ring lift and operator-action witness at level $N = 5$ for `heckeT 2` and
`heckeT 3`. -/
theorem heckeLevelOneToGamma0_heckeT_witness :
    heckeLevelOneToGamma0 5 (heckeT 2) = heckeTCompositeGamma0 5 2 ∧
      heckeLevelOneToGamma0 5 (heckeT 2) ≠ 0 ∧
      heckeGamma0ToLevelOne 5 (heckeTCompositeGamma0 5 2) = heckeT 2 ∧
      heckeLevelOneToGamma0 5 (heckeT 2 * heckeT 3) =
        heckeLevelOneToGamma0 5 (heckeT 2) * heckeLevelOneToGamma0 5 (heckeT 3) ∧
      heckeRingHomGamma0CuspForm 5 12 (heckeLevelOneToGamma0 5 (1 : IntegralHeckeRing 2)) =
        LinearMap.id ∧
      heckeRingHomGamma0ModularForm 5 12 (heckeLevelOneToGamma0 5 (1 : IntegralHeckeRing 2)) =
        LinearMap.id ∧
      (∀ (hm : Nat.Coprime 1 5) (f : ModularForm.cuspFormsNewGamma0 5 12),
        heckeTNewEnd hm 12 f = f) := by
  classical
  have h25 : Nat.Coprime 2 5 := by decide
  have h35 : Nat.Coprime 3 5 := by decide
  have hlift := heckeLevelOneToGamma0_heckeT 5 (by decide) h25
  have hne : heckeTCompositeGamma0 5 2 ≠ 0 := fun h0 ↦ by
    rw [heckeTCompositeGamma0_prime 5 Nat.prime_two,
      heckeTGeneratorGamma0_eq_single 5 (by decide)] at h0
    simpa using congrArg (fun x ↦ x (diagCosetGamma0 5 ![1, 2] fun _ ↦ Nat.coprime_one_left 5)) h0
  have h1lift : heckeLevelOneToGamma0 5 (1 : IntegralHeckeRing 2) = 1 := heckeLevelOneToGamma0_one 5
  refine ⟨hlift, hlift ▸ hne, heckeGamma0ToLevelOne_heckeTCompositeGamma0 5 (by decide) h25,
    heckeLevelOneToGamma0_heckeT_mul 5 h25 h35, by rw [h1lift, map_one]; rfl,
    by rw [h1lift, map_one]; rfl, fun hm f ↦ Subtype.ext <| by
      rw [coe_heckeTNewEnd_apply, show (heckeT 1 : IntegralHeckeRing 2) = 1 from heckeT_one,
        h1lift, map_one]; rfl⟩

private noncomputable def discNewformOne : Newform 1 12 where
  toEigenformAwayFromLevel := TauCeti.discriminantEigenform.toEigenformAwayFromLevel
  isNew := by simp [TauCeti.cuspFormsNew_one]
  isNorm := by simpa using ModularForm.discriminant_qExpansion_coeff_one

private lemma discNewformOne_χ : discNewformOne.χ = 1 := by
  rw [discNewformOne, HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_χ,
    TauCeti.discriminantEigenform_χ]

private lemma coe_discNewformOne : (discNewformOne.toCuspForm : ℍ → ℂ) = ⇑discriminantGamma0One :=
  (congrArg DFunLike.coe (HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_toCuspForm _)).trans
    TauCeti.coe_discriminantEigenform

/-- Non-degenerate level-raising divisor-swap and Atkin–Lehner intertwining witness:
at level $N = 6$, exact divisor $Q = 2$, base level $M = 1$, `levelRaiseSwapDivisor` sends
$e = 3 \mapsto 6$ and $6 \mapsto 3$; at level $N = 2$, the raised discriminant newform
$V_1(\Delta) \in S_{12}(\Gamma_0(2))$ is nonzero and satisfies
$\mathcal{W}_2(V_1(\Delta)) = 64\,V_2(\Delta)$. -/
theorem levelRaise_atkinLehner_swap_witness :
    let hQ6 : (2 : ℕ) ∥ 6 := ⟨by decide, by decide⟩; let hM6 : (1 : ℕ) ∣ 6 := one_dvd 6
    let e3 : (6 / 1).divisors := ⟨3, by decide⟩; let e6 : (6 / 1).divisors := ⟨6, by decide⟩
    let hQ2 : (2 : ℕ) ∥ 2 := TauCeti.Nat.isExactDivisor_self (by decide : (2 : ℕ) ≠ 0)
    let hM2 : (1 : ℕ) ∣ 2 := one_dvd 2
    let e1 : (2 / 1).divisors := ⟨1, by decide⟩; let e2 : (2 / 1).divisors := ⟨2, by decide⟩
    (levelRaiseSwapDivisor hQ6 hM6 e3).1 = 6 ∧ (levelRaiseSwapDivisor hQ6 hM6 e6).1 = 3 ∧
      ∃ (g : Newform 1 12) (hg : g.χ = 1),
        (g.toCuspForm : ℍ → ℂ) = ⇑discriminantGamma0One ∧
        g.atkinLehnerSign hg (exactDivisorGcd hQ2 hM2) = 1 ∧
        ModularForm.levelRaiseNewformGamma0 hM2 g hg e1 ≠ 0 ∧
        hQ2.normalizedAtkinLehnerOperatorCusp 12
            (ModularForm.levelRaiseNewformGamma0 hM2 g hg e1) =
          (64 : ℂ) • ModularForm.levelRaiseNewformGamma0 hM2 g hg e2 := by
  intro hQ6 hM6 e3 e6 hQ2 hM2 e1 e2
  have hsign1 : discNewformOne.atkinLehnerSign discNewformOne_χ (exactDivisorGcd hQ2 hM2) = 1 := by
    rw [discNewformOne.atkinLehnerSign_congr discNewformOne_χ (exactDivisorGcd hQ2 hM2)
        (TauCeti.Nat.isExactDivisor_self one_ne_zero) (Nat.gcd_one_right 2),
      discNewformOne.atkinLehnerSign_one]
  have hne : ModularForm.levelRaiseNewformGamma0 hM2 discNewformOne discNewformOne_χ e1 ≠ 0 := by
    intro h0
    have heq := congrArg (fun f : CuspForm ((Gamma0 2).map (mapGL ℝ)) 12 ↦ f UpperHalfPlane.I)
      (levelRaiseNewformGamma0_eq hM2 discNewformOne discNewformOne_χ e1)
    rw [h0, FunLike.coe_zero, Pi.zero_apply, TauCeti.CuspForm.levelRaise_one_apply,
      HeckeRing.GL2.Newform.coe_toCuspFormGamma0,
      show discNewformOne.toCuspForm = TauCeti.discriminantEigenform.toCuspForm from
        HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_toCuspForm _,
      TauCeti.coe_discriminantEigenform] at heq
    exact ModularForm.discriminant_ne_zero UpperHalfPlane.I heq.symm
  have hnorm : TauCeti.atkinLehnerNormalizer 2 12 = (2 : ℂ) ^ (-5 : ℤ) := by
    rw [TauCeti.atkinLehnerNormalizer_def, show (2 - (12 : ℤ)) = 2 * (-5 : ℤ) by norm_num,
      _root_.zpow_mul, zpow_two, show ((Real.sqrt (2 : ℕ) : ℂ)) * ((Real.sqrt (2 : ℕ) : ℂ)) =
        (2 : ℂ) by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨by rw [val_levelRaiseSwapDivisor]; decide, by rw [val_levelRaiseSwapDivisor]; decide,
    discNewformOne, discNewformOne_χ, coe_discNewformOne, hsign1, hne, ?_⟩
  rw [levelRaise_intertwines_atkinLehner_swap hQ2 hM2 discNewformOne discNewformOne_χ e1,
    Subtype.ext (by rw [val_levelRaiseSwapDivisor]; decide :
      (levelRaiseSwapDivisor hQ2 hM2 e1).1 = e2.1)]; congr 1
  have hq : (2 : ℕ) / Nat.gcd 2 1 = 2 := by decide
  have hg1 : Nat.gcd e1.1 2 = 1 := by decide
  rw [hsign1, one_mul, hq, hg1, show (2 : ℕ) / 1 = 2 from rfl, hnorm]; norm_num

end NumberTheory.AtkinLehnerEtaInterop
