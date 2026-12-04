/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.RankOneHecke
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobius
import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.SatakeEuler
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Local Godement–Jacquet Matrix Zeta Calculation and Finite-Place Euler Adjustment
-/
public noncomputable section

open AutomorphicForm

open Complex Filter IsDedekindDomain Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions
open scoped BigOperators InnerProductSpace MatrixGroups NumberField nonZeroDivisors Topology
open scoped ValuativeRel

namespace PaperLib

open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.GodementZeta
/-- Finite place (height-one prime ideal) of `𝓞 F`. -/
abbrev PrimePl (F : Type*) [Field F] := HeightOneSpectrum (𝓞 F)
/-- Non-archimedean completion `F_v` at a finite place `v`. -/
abbrev Adic (F : Type*) [Field F] [NumberField F] (v : PrimePl F) := v.adicCompletion F
private abbrev AdicInt (F : Type*) [Field F] [NumberField F] (v : PrimePl F) :=
    v.adicCompletionIntegers F
/-- Shorthand for the local hyperspecial subgroup `GL_n(𝓞_v)`. -/
abbrev HypK := localHyperspecialSubgroup
/-- Shorthand for the stabilizer of a spherical double-coset representative in `GL_n(𝓞_v)`. -/
abbrev SphStab := sphericalDoubleCosetStab
/-- Fundamental coweight diagonal element `diag(ϖ, ..., ϖ, 1, ..., 1)` with `r` entries `ϖ`. -/
abbrev cowDiag {F : Type*} [Field F] [NumberField F] (n : ℕ) {v : PrimePl F} (ϖ : (Adic F
    v)ˣ) (r : ℕ) : GL (Fin n) (Adic F v) := fundamentalCoweightDiag (n := n) ϖ r
/-- Left coset space `GL_n(F_v) / GL_n(𝓞_v)`. -/
abbrev LocCoset (F : Type*) [Field F] [NumberField F] (n : ℕ) (v : PrimePl F) := GL (Fin n)
    (Adic F v) ⧸ HypK F n v
/-- Finite quotient `GL_n(𝓞_v) / SphStab` indexing cosets in a fundamental Hecke shell. -/
abbrev SphCoset (F : Type*) [Field F] [NumberField F] (n : ℕ) (v : PrimePl F) (ϖ : (Adic F
    v)ˣ) (r : ℕ) := HypK F n v ⧸ SphStab F n v ϖ r
private abbrev resField (F : Type*) [Field F] [NumberField F] (v : PrimePl F) :=
    IsLocalRing.ResidueField (AdicInt F v)
/-- Real absolute norm `q_v = |𝓞 F / v|` of a finite place `v`. -/
abbrev absNormR {F : Type*} [Field F] [NumberField F] (v : PrimePl F) : ℝ :=
    (Ideal.absNorm v.asIdeal : ℝ)
/-- Complex absolute norm `q_v = |𝓞 F / v|` of a finite place `v`. -/
abbrev absNormC {F : Type*} [Field F] [NumberField F] (v : PrimePl F) : ℂ :=
    (Ideal.absNorm v.asIdeal : ℂ)
/-- Half-weight Satake normalization shift `m (n - 1) / 2` in `ℂ`. -/
abbrev halfShiftC (m n : ℕ) : ℂ := (((m : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)
private abbrev cowShiftC (r n : ℕ) : ℂ := (((r : ℝ) * ((n - r : ℕ) : ℝ) / 2 : ℝ) : ℂ)
local notation "SatakeInv" => unramifiedSatakeInvPoly
local notation "StdCoeff" => partialStandardLIdealCoeff
local notation "mvAeval" => MvPolynomial.aeval
local notation "mvHsymm" => MvPolynomial.hsymm
local notation "mvEsymm" => MvPolynomial.esymm
local notation "adicGl" => glOfAdicCompletion
local notation "valShell" => GodementJacquet.SatakeEuler.valuationShell
local notation "cSymm" => GodementJacquet.SatakeEuler.completeSymmPoly
local notation "sphTerm" => sphericalCosetTerm
local notation "QuotMk" => QuotientGroup.mk
local notation "mulVecL" => Matrix.mulVecLin
local notation "resK" => resField
section LocalMatrixIntegralHecke
section ExplicitField
variable (F : Type*) [Field F] [NumberField F]
/-- Predicate asserting that $g \in \mathrm{GL}_n(F_v)$ has all entries in $\mathcal{O}_{F_v}$. -/
def IsIntegralAdicGL (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin n) (v.adicCompletion F)) :
    Prop := ∀ i j : Fin n, g.val i j ∈ v.adicCompletionIntegers F
theorem isIntegralAdicGL_def (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin n)
    (v.adicCompletion F)) :
    IsIntegralAdicGL F n v g ↔ ∀ i j : Fin n, g.val i j ∈ v.adicCompletionIntegers F := by rfl
@[simp] theorem isIntegralAdicGL_one (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : IsIntegralAdicGL F n v
    1 := fun i j ↦ by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v]
  exact (eq_or_ne i j).elim (fun h ↦ by simp [h]) fun h ↦ by simp [one_apply_ne h]
/-- Level-$m$ matrix-integral determinant shell ($g \in \mathrm{M}_n(\mathcal{O}_{F_v})$, $|\det
g|_v = N(v)^{-m}$). -/
def IsInIntegralDetShell (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (g : GL (Fin n)
    (v.adicCompletion F)) : Prop := IsIntegralAdicGL F n v g ∧
    ‖Matrix.det g.val‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-(m : ℤ))
theorem isInIntegralDetShell_def (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (g : GL (Fin n)
    (v.adicCompletion F)) : IsInIntegralDetShell F n v m g ↔ IsIntegralAdicGL F n v g ∧
        ‖Matrix.det g.val‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-(m : ℤ)) := by rfl
end ExplicitField
section ImplicitField
variable {F : Type*} [Field F] [NumberField F]
private lemma mem_adicInt_iff {v : PrimePl F} {x : Adic F v} : x ∈ AdicInt F v ↔ Valued.v x ≤ 1 :=
    HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v
private lemma valued_det_le_one {m : ℕ} {v : PrimePl F} (M : Matrix (Fin m) (Fin m) (Adic F v)) (hM
    : ∀ i j : Fin m, Valued.v (M i j) ≤ 1) : Valued.v (det M) ≤ 1 := by
  rw [det_apply']
  refine Valuation.map_sum_le _ fun σ _ ↦ ?_
  rw [map_mul, map_prod]
  exact mul_le_one' ((Int.units_eq_one_or (Equiv.Perm.sign σ)).elim (fun h ↦ by simp [h])
    fun h ↦ by simp [h]) (Finset.prod_le_one fun i _ ↦ hM (σ i) i)
private lemma valued_adj_le_one {n : ℕ} {v : PrimePl F} (M : Matrix (Fin n) (Fin n) (Adic F v)) (hM
    : ∀ i j : Fin n, Valued.v (M i j) ≤ 1) (i j : Fin n) : Valued.v (adjugate M i j) ≤ 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ _ =>
    rw [adjugate_apply]
    exact valued_det_le_one _ fun a b ↦ (eq_or_ne a j).elim
      (fun ha ↦ (eq_or_ne b i).elim (fun hb ↦ by simp [ha, hb]) fun hb ↦ by simp [ha, hb])
      fun ha ↦ by simp [updateRow_ne ha, hM a b]
private lemma inv_val_eq_inv_det_mul_adj {n : ℕ} {v : PrimePl F} (g : GL (Fin n) (Adic F v)) (i j :
    Fin n) : (g⁻¹).val i j = (det g.val)⁻¹ * adjugate g.val i j := by
  have hdet : det g.val = (GeneralLinearGroup.det g : Adic F v) := rfl
  have hne : det g.val ≠ 0 := hdet ▸ Units.ne_zero _
  have hadj := congrArg ((g⁻¹).val * ·) (mul_adjugate g.val)
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hadj
  have hij : adjugate g.val i j = det g.val * (g⁻¹).val i j := by
    simpa [smul_apply, smul_eq_mul] using congrFun (congrFun hadj i) j
  field_simp [hne]
  linear_combination -hij
theorem isIntegralAdicGL_mul {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {g₁ g₂ : GL (Fin n)
    (v.adicCompletion F)} (hg₁ : IsIntegralAdicGL F n v g₁) (hg₂ : IsIntegralAdicGL F n v g₂) :
    IsIntegralAdicGL F n v (g₁ * g₂) := fun i j ↦ by
  change (g₁.val * g₂.val) i j ∈ AdicInt F v
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _ (hg₁ i k) (hg₂ k j)
theorem mem_localHyperspecialSubgroup_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} (g : GL (Fin n)
    (v.adicCompletion F)) : g ∈ localHyperspecialSubgroup F n v ↔ IsIntegralAdicGL F n v g ∧
    Valued.v (Matrix.det g.val) = 1 := by
  rw [localHyperspecialSubgroup_def]
  refine ⟨?_, fun ⟨hg, hdet⟩ ↦ ?_⟩
  · rintro ⟨k_int, rfl⟩
    set k := GeneralLinearGroup.map (AdicInt F v).subtype k_int
    have hle1 := valued_det_le_one k.val fun i j ↦ mem_adicInt_iff.mp (k_int.val i j).2
    have hle2 := valued_det_le_one (k⁻¹).val fun i j ↦ mem_adicInt_iff.mp ((k_int⁻¹).val i j).2
    have hprod : Valued.v (det k.val) * Valued.v (det (k⁻¹).val) = 1 := by
      rw [← map_mul, ← det_mul, Units.mul_inv, det_one, map_one]
    refine ⟨fun i j ↦ (k_int.val i j).2, le_antisymm hle1 (not_lt.mp fun hlt ↦ ?_)⟩
    have hpos : 0 < Valued.v (det (k⁻¹).val) := zero_lt_iff.mpr fun hz ↦
      zero_ne_one (by rwa [hz, mul_zero] at hprod)
    exact lt_irrefl 1 (hprod ▸ (mul_lt_mul_of_pos_right hlt hpos).trans_le (by simpa using hle2))
  · have hginv : ∀ i j : Fin n, (g⁻¹).val i j ∈ AdicInt F v := fun i j ↦ by
      rw [mem_adicInt_iff, inv_val_eq_inv_det_mul_adj, map_mul, map_inv₀, hdet, inv_one, one_mul]
      exact valued_adj_le_one _ (fun a b ↦ mem_adicInt_iff.mp (hg a b)) i j
    let M : Matrix (Fin n) (Fin n) (AdicInt F v) := of fun i j ↦ ⟨g.val i j, hg i j⟩
    let Minv : Matrix (Fin n) (Fin n) (AdicInt F v) := of fun i j ↦ ⟨(g⁻¹).val i j, hginv i j⟩
    have hM : (AdicInt F v).subtype.mapMatrix M = g.val := ext fun _ _ ↦ rfl
    have hMinv : (AdicInt F v).subtype.mapMatrix Minv = (g⁻¹).val := ext fun _ _ ↦ rfl
    have hinj : Function.Injective ((AdicInt F v).subtype.mapMatrix : Matrix (Fin n) (Fin n)
      (AdicInt F v) →+* Matrix (Fin n) (Fin n) (Adic F v)) := fun _ _ h ↦ ext fun i j ↦ Subtype.ext
      (congrFun (congrFun h i) j)
    exact ⟨⟨M, Minv, hinj (by rw [map_mul, map_one, hM, hMinv, Units.mul_inv]),
      hinj (by rw [map_mul, map_one, hMinv, hM, Units.inv_mul])⟩, Units.ext (ext fun _ _ ↦ rfl)⟩
theorem isInIntegralDetShell_iff_valued {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {m : ℕ} {g : GL (Fin
    n) (v.adicCompletion F)} : IsInIntegralDetShell F n v m g ↔ IsIntegralAdicGL F n v g ∧ Valued.v
    (Matrix.det g.val) = WithZero.exp (-(m : ℤ)) := by
  have hdet_eq : det g.val = (GeneralLinearGroup.det g : Adic F v) := rfl
  have hdet_ne : det g.val ≠ 0 := hdet_eq ▸ Units.ne_zero _
  have hq1 : (1 : ℝ) < (absNormR v) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [isInIntegralDetShell_def, FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hdet_ne]
  refine and_congr_right fun _ ↦ ⟨fun hpow ↦ ?_, fun hv ↦ by rw [hv, WithZero.log_exp]⟩
  rw [← WithZero.exp_log ((Valued.v).ne_zero_iff.mpr hdet_ne), (zpow_right_strictMono₀
    hq1).injective hpow]
@[simp, grind =] theorem isInIntegralDetShell_zero_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {g :
    GL (Fin n) (v.adicCompletion F)} : IsInIntegralDetShell F n v 0 g ↔ g ∈
    localHyperspecialSubgroup F n v := by
  rw [isInIntegralDetShell_iff_valued, mem_localHyperspecialSubgroup_iff, Nat.cast_zero, neg_zero,
    WithZero.exp_zero]
theorem isInIntegralDetShell_mul_left {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {m : ℕ} {k g : GL (Fin
    n) (v.adicCompletion F)} (hk : k ∈ localHyperspecialSubgroup F n v) : IsInIntegralDetShell F n
    v m (k * g) ↔ IsInIntegralDetShell F n v m g := by
  obtain ⟨hk_int, hk_det⟩ := (mem_localHyperspecialSubgroup_iff k).mp hk
  obtain ⟨hkinv_int, _⟩ := (mem_localHyperspecialSubgroup_iff k⁻¹).mp (Subgroup.inv_mem _ hk)
  have hmul : Valued.v (det (k * g).val) = Valued.v (det g.val) := by
    change Valued.v (det (k.val * g.val)) = _
    rw [det_mul, map_mul, hk_det, one_mul]
  simp only [isInIntegralDetShell_iff_valued, hmul]
  exact and_congr_left fun _ ↦ ⟨fun hkg ↦ (show g = k⁻¹ * (k * g) by group) ▸
    isIntegralAdicGL_mul hkinv_int hkg, isIntegralAdicGL_mul hk_int⟩
theorem isInIntegralDetShell_mul_right {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {m : ℕ} {g k : GL (Fin
    n) (v.adicCompletion F)} (hk : k ∈ localHyperspecialSubgroup F n v) : IsInIntegralDetShell F n
    v m (g * k) ↔ IsInIntegralDetShell F n v m g := by
  obtain ⟨hk_int, hk_det⟩ := (mem_localHyperspecialSubgroup_iff k).mp hk
  obtain ⟨hkinv_int, _⟩ := (mem_localHyperspecialSubgroup_iff k⁻¹).mp (Subgroup.inv_mem _ hk)
  have hmul : Valued.v (det (g * k).val) = Valued.v (det g.val) := by
    change Valued.v (det (g.val * k.val)) = _
    rw [det_mul, map_mul, hk_det, mul_one]
  simp only [isInIntegralDetShell_iff_valued, hmul]
  exact and_congr_left fun _ ↦ ⟨fun hgk ↦ (show g = (g * k) * k⁻¹ by group) ▸
    isIntegralAdicGL_mul hgk hkinv_int, fun hg ↦ isIntegralAdicGL_mul hg hk_int⟩
private lemma valued_algebraMap_le_of_mem_pow {v : PrimePl F} {r : 𝓞 F} {k : ℕ} (hr : r ∈ v.asIdeal
    ^ k) : Valued.v (algebraMap (𝓞 F) (Adic F v) r) ≤ WithZero.exp (-(k : ℤ)) := by
  have hle := le_of_eq (v.under_maximalIdeal_adicCompletionIntegers (K := F)).symm
  have hmap : Ideal.map (algebraMap (𝓞 F) (AdicInt F v)) (v.asIdeal ^ k) ≤ IsLocalRing.maximalIdeal
    (AdicInt F v) ^ k := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hle) k
  have hv := (v.mem_maximalIdeal_pow_iff (K := F)).mp (hmap (Ideal.mem_map_of_mem _ hr))
  rwa [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply] at hv
end ImplicitField
theorem finite_isInIntegralDetShell_cosets (F : Type*) [Field F] [NumberField F] (n : ℕ) (v :
    HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    { q : GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v | IsInIntegralDetShell
      F n v m q.out }.Finite := by
  let instFinQuot : Finite (𝓞 F ⧸ v.asIdeal ^ (m + 1)) := Ring.HasFiniteQuotients.finiteQuotient
    (pow_ne_zero (m + 1) v.ne_bot)
  let approx (q : { q : LocCoset F n v // IsInIntegralDetShell F n v m q.out }) (i j : Fin n) :=
    Classical.choose (v.exists_valued_sub_le (K := F) ⟨q.1.out.val i j, q.2.1 i j⟩ (m + 1))
  have happrox (q : { q : LocCoset F n v // IsInIntegralDetShell F n v m q.out }) (i j : Fin n) :=
    Classical.choose_spec (v.exists_valued_sub_le (K := F) ⟨q.1.out.val i j, q.2.1 i j⟩ (m + 1))
  refine Finite.of_injective (fun q i j ↦ Ideal.Quotient.mk (v.asIdeal ^ (m + 1)) (approx q i j))
    fun q₁ q₂ hφ ↦ Subtype.ext ?_
  obtain ⟨hg₁_int, hg₁_det⟩ := isInIntegralDetShell_iff_valued.mp q₁.2
  obtain ⟨_, hg₂_det⟩ := isInIntegralDetShell_iff_valued.mp q₂.2
  let c : 𝓞 F →+* Adic F v := algebraMap (𝓞 F) (Adic F v)
  have hdiff_val : ∀ i j : Fin n, Valued.v (q₂.1.out.val i j - q₁.1.out.val i j) ≤ WithZero.exp
    (-((m + 1 : ℕ) : ℤ)) := fun i j ↦ by
      have halg : Valued.v (c (approx q₂ i j) - c (approx q₁ i j)) ≤ WithZero.exp (-((m + 1 : ℕ) :
        ℤ)) := map_sub c _ _ ▸ valued_algebraMap_le_of_mem_pow (Ideal.Quotient.eq.mp (congrFun
        (congrFun hφ i) j).symm)
      have hdecomp : q₂.1.out.val i j - q₁.1.out.val i j = (q₂.1.out.val i j - c (approx q₂ i j)) +
        ((c (approx q₂ i j) - c (approx q₁ i j)) - (q₁.1.out.val i j - c (approx q₁ i j))) := by
        ring
      rw [hdecomp]
      exact Valuation.map_add_le _ (happrox q₂ i j) (Valuation.map_sub_le _ halg (happrox q₁ i j))
  have hinv_val : ∀ i k : Fin n, Valued.v ((q₁.1.out⁻¹).val i k) ≤ WithZero.exp (m : ℤ) := fun i k
    ↦ by
      rw [inv_val_eq_inv_det_mul_adj, map_mul, map_inv₀, hg₁_det, ← WithZero.exp_neg, neg_neg]
      exact mul_le_of_le_one_right' (valued_adj_le_one _ (fun a b ↦ mem_adicInt_iff.mp (hg₁_int a
        b)) i k)
  set u := (q₁.1.out)⁻¹ * q₂.1.out
  have hu_mem : u ∈ HypK F n v := by
    rw [mem_localHyperspecialSubgroup_iff]
    refine ⟨fun i j ↦ mem_adicInt_iff.mpr ?_, ?_⟩
    · have hm : (q₁.1.out⁻¹).val * (q₂.1.out.val - q₁.1.out.val) = u.val - 1 := by
        rw [Matrix.mul_sub, Units.inv_mul]
        rfl
      have hsub_le : Valued.v ((u.val - 1) i j) ≤ 1 := by
        have hsum : (u.val - 1) i j = ∑ k : Fin n,
            (q₁.1.out⁻¹).val i k * (q₂.1.out.val k j - q₁.1.out.val k j) := by
          rw [← hm, Matrix.mul_apply]
          rfl
        rw [hsum]
        refine Valuation.map_sum_le _ fun k _ ↦ ((Valued.v).map_mul _ _).trans_le
          ((mul_le_mul' (hinv_val i k) (hdiff_val k j)).trans ?_)
        rw [← WithZero.exp_add, ← WithZero.exp_zero]
        exact WithZero.exp_le_exp.mpr (by omega)
      rw [show u.val i j = (u.val - 1) i j + (1 : Matrix (Fin n) (Fin n) _) i j by simp]
      exact Valuation.map_add_le _ hsub_le (mem_adicInt_iff.mp (isIntegralAdicGL_one F n v i j))
    · change Valued.v (det ((q₁.1.out⁻¹).val * q₂.1.out.val)) = 1
      have h1 : det q₁.1.out.val * det (q₁.1.out⁻¹).val = 1 := by
        rw [← det_mul, Units.mul_inv, det_one]
      rw [det_mul, map_mul, eq_inv_of_mul_eq_one_right h1, map_inv₀, hg₁_det, hg₂_det,
        inv_mul_cancel₀ WithZero.exp_ne_zero]
  have hmk_eq : (QuotMk q₁.1.out : LocCoset F n v) = QuotMk q₂.1.out := Quotient.sound
    (QuotientGroup.leftRel_apply.mpr hu_mem)
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hmk_eq
/-- Finite set of left $K_v$-cosets in the level-$m$ matrix-integral determinant shell. -/
def integralDetShellCosets (F : Type*) [Field F] [NumberField F] (n : ℕ) (v : HeightOneSpectrum (𝓞
    F)) (m : ℕ) : Finset (GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v) :=
    (finite_isInIntegralDetShell_cosets F n v m).toFinset
@[simp, grind =] theorem mem_integralDetShellCosets_iff {F : Type*} [Field F] [NumberField F] {n :
    ℕ} {v : HeightOneSpectrum (𝓞 F)} {m : ℕ} (q : GL (Fin n) (v.adicCompletion F) ⧸
    localHyperspecialSubgroup F n v) : q ∈ integralDetShellCosets F n v m ↔ IsInIntegralDetShell F
    n v m q.out := by
  simp [integralDetShellCosets]
@[grind =] theorem mem_integralDetShellCosets_mk_iff {F : Type*} [Field F] [NumberField F] {n
    : ℕ} {v : HeightOneSpectrum (𝓞 F)} {m : ℕ} (g : GL (Fin n) (v.adicCompletion F)) :
    (QuotientGroup.mk g : GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v) ∈
    integralDetShellCosets F n v m ↔ IsInIntegralDetShell F n v m g := by
  rw [mem_integralDetShellCosets_iff]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (HypK F n v) g
  exact hk ▸ isInIntegralDetShell_mul_right k.2
@[simp, grind =] theorem integralDetShellCosets_zero (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) : integralDetShellCosets F n v 0 = {(QuotientGroup.mk 1 : GL (Fin
    n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v)} := by
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [mem_integralDetShellCosets_mk_iff, isInIntegralDetShell_zero_iff, Finset.mem_singleton,
    QuotientGroup.eq, mul_one]
  exact ⟨fun hg ↦ Subgroup.inv_mem _ hg, fun hginv ↦ inv_inv g ▸ Subgroup.inv_mem _ hginv⟩
variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
/-- Choice-free left-$K_v$-coset action $g K_v \mapsto \pi(\iota_v(g)) x$ for $K_v$-fixed $x$. -/
def localCosetTerm {v : HeightOneSpectrum (𝓞 F)} {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) (locHom : GL (Fin n) (v.adicCompletion
    F) →* G) (x : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (locHom k) x = x) : GL (Fin
    n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v → H := Quotient.lift (fun g ↦ π
    (locHom g) x) fun a b hab ↦ by
    conv_rhs => rw [show b = a * (a⁻¹ * b) by group, map_mul, map_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hinv _ (QuotientGroup.leftRel_apply.mp hab)]
@[simp, grind =] theorem localCosetTerm_mk {v : HeightOneSpectrum (𝓞 F)} {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) (locHom : GL (Fin
    n) (v.adicCompletion F) →* G) (x : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (locHom
    k) x = x) (g : GL (Fin n) (v.adicCompletion F)) :
    localCosetTerm π locHom x hinv (QuotientGroup.mk g) = π (locHom g) x := by rfl
/-- Matrix-integral spherical Hecke operator $T_v(m) x$ over $\mathcal{S}_{v, n}(m)$. -/
def matrixIntegralHeckeOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π :
    ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (v : HeightOneSpectrum (𝓞 F)) (x : H)
    (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x) (m : ℕ) :
    H := ∑ q ∈ integralDetShellCosets F n v m, localCosetTerm π (adicGl F n v) x hinv q
theorem matrixIntegralHeckeOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π :
    ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (v : HeightOneSpectrum (𝓞 F)) (x : H)
    (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x) (m : ℕ) :
    matrixIntegralHeckeOp π v x hinv m = ∑ q ∈ integralDetShellCosets F n v m,
      localCosetTerm π (glOfAdicCompletion F n v) x hinv q := by rfl
@[simp, grind =] theorem matrixIntegralHeckeOp_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (v :
    HeightOneSpectrum (𝓞 F)) (x : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π
    (glOfAdicCompletion F n v k) x = x) : matrixIntegralHeckeOp π v x hinv 0 = x := by
  rw [matrixIntegralHeckeOp_def, integralDetShellCosets_zero, Finset.sum_singleton,
    localCosetTerm_mk, map_one, map_one]
  exact one_apply_eq_self x
end LocalMatrixIntegralHecke
/-- Shorthand for `integralDetShellCosets`. -/
abbrev shellCosets := integralDetShellCosets
local notation "locTerm" => localCosetTerm
local notation "heckeOp" => matrixIntegralHeckeOp
local notation "memHyp_iff" => mem_localHyperspecialSubgroup_iff
local notation "memShell_iff" => isInIntegralDetShell_iff_valued
local notation "memCosets_iff" => mem_integralDetShellCosets_iff
local notation "memCosets_mk" => mem_integralDetShellCosets_mk_iff
section LocalGodementJacquetZeta
private def stdSubspace (κ : Type*) [Field κ] (n r : ℕ) : Submodule κ (Fin n → κ) where
  carrier := { w | ∀ i : Fin n, ¬ i.1 < r → w i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx i hi := by simp [hx i hi]
local notation "stdSub" => stdSubspace
section ResidueAndBruhatHelpers
private def mulVecLinEquiv {κ : Type*} [Field κ] {n : ℕ} (B : GL (Fin n) κ) : (Fin n → κ) ≃ₗ[κ]
    (Fin n → κ) where
  toLinearMap := mulVecL B.val
  invFun := mulVecL (B⁻¹).val
  left_inv w := by simp [mulVec_mulVec]
  right_inv w := by simp [mulVec_mulVec]
private lemma finrank_map_mulVecLin {κ : Type*} [Field κ] {n : ℕ} (B : GL (Fin n) κ) (W : Submodule
    κ (Fin n → κ)) : Module.finrank κ (W.map (mulVecL B.val)) = Module.finrank κ W :=
    (W.equivMapOfInjective _ (mulVecLinEquiv B).injective).finrank_eq.symm
private lemma map_mulVecLin_mul {κ : Type*} [Field κ] {n : ℕ} (A B : GL (Fin n) κ) (S : Submodule κ
    (Fin n → κ)) : S.map (mulVecL (A * B).val) = (S.map (mulVecL B.val)).map (mulVecL A.val) := by
  rw [Units.val_mul, mulVecLin_mul, Submodule.map_comp]
private lemma finrank_stdSubspace (κ : Type*) [Field κ] {n r : ℕ} (hr : r ≤ n) : Module.finrank κ
    (stdSubspace κ n r) = r := by
  let e : stdSubspace κ n r ≃ₗ[κ] (Fin r → κ) :=
    { toFun := fun w j ↦ w.1 ⟨j.1, lt_of_lt_of_le j.2 hr⟩
      invFun := fun f ↦ ⟨fun i ↦ if h : i.1 < r then f ⟨i.1, h⟩ else 0, fun _ hi ↦ by simp [hi]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ Subtype.ext <| funext fun i ↦
        (Classical.em (i.1 < r)).elim (fun hi ↦ by simp [hi]) fun hi ↦ by simp [hi, w.2 i hi]
      right_inv := fun f ↦ funext fun j ↦ by simp [j.2] }
  rw [e.finrank_eq, Module.finrank_fin_fun]
private lemma exists_gl_map_stdSubspace {κ : Type*} [Field κ] {n r : ℕ} (hr : r ≤ n) {W : Submodule
    κ (Fin n → κ)} (hW : Module.finrank κ W = r) : ∃ A : GL (Fin n) κ, (stdSubspace κ n r).map
    (mulVecL A.val) = W := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  obtain ⟨E', hComplE⟩ := Submodule.exists_isCompl (stdSubspace κ n r)
  have hsumE := Submodule.finrank_add_eq_of_isCompl hComplE
  have hsumW := Submodule.finrank_add_eq_of_isCompl hW'
  have hfrE := finrank_stdSubspace κ hr
  let e₁ : stdSubspace κ n r ≃ₗ[κ] W := LinearEquiv.ofFinrankEq _ _ (hfrE.trans hW.symm)
  let e₂ : E' ≃ₗ[κ] W' := LinearEquiv.ofFinrankEq _ _ (by omega)
  let pE := Submodule.prodEquivOfIsCompl _ _ hComplE
  let pW := Submodule.prodEquivOfIsCompl _ _ hW'
  let e : (Fin n → κ) ≃ₗ[κ] (Fin n → κ) := pE.symm.trans ((e₁.prodCongr e₂).trans pW)
  let A : GL (Fin n) κ :=
    { val := LinearMap.toMatrix' e.toLinearMap
      inv := LinearMap.toMatrix' e.symm.toLinearMap
      val_inv := (LinearMap.toMatrix'_mul _ _).symm.trans
        ((congrArg LinearMap.toMatrix' e.comp_symm).trans LinearMap.toMatrix'_id)
      inv_val := (LinearMap.toMatrix'_mul _ _).symm.trans
        ((congrArg LinearMap.toMatrix' e.symm_comp).trans LinearMap.toMatrix'_id) }
  have hmul : mulVecL A.val = e.toLinearMap := toLin'_toMatrix' e.toLinearMap
  refine ⟨A, hmul ▸ Submodule.ext fun y ↦ Submodule.mem_map.trans ⟨?_, fun hy ↦ ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    have hpE : pE.symm x = (⟨x, hx⟩, 0) := pE.symm_apply_eq.mpr (by simp [pE])
    simp [e, hpE, pW]
  · refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    have hpE : pE.symm (e₁.symm ⟨y, hy⟩).1 = (e₁.symm ⟨y, hy⟩, 0) :=
      pE.symm_apply_eq.mpr (by simp [pE])
    simp [e, hpE, pW]
private lemma map_stdSubspace_eq_self_iff {κ : Type*} [Field κ] {n r : ℕ} (B : GL (Fin n) κ) :
    (stdSubspace κ n r).map (mulVecL B.val) = stdSubspace κ n r ↔ ∀ i j : Fin n, ¬ i.1 < r → j.1 <
    r → B.val i j = 0 := by
  have hle_iff : (stdSubspace κ n r).map (mulVecL B.val) ≤ stdSubspace κ n r ↔ ∀ i j : Fin n, ¬ i.1
    < r → j.1 < r → B.val i j = 0 := ⟨fun hle i j hi hj ↦ by
      have hs : Pi.single j (1 : κ) ∈ stdSubspace κ n r := fun k hk ↦ Pi.single_eq_of_ne (fun h : k
        = j ↦ hk (h ▸ hj)) 1
      simpa [mulVec, dotProduct, Pi.single_apply] using hle (Submodule.mem_map_of_mem hs) i hi,
    fun hB y hy i hi ↦ by
      rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
      change (∑ j : Fin n, B.val i j * w j) = 0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact (Classical.em (j.1 < r)).elim (fun hj ↦ by simp [hB i j hi hj])
        fun hj ↦ by simp [hw j hj]⟩
  exact ⟨fun heq ↦ hle_iff.mp heq.le, fun hB ↦ Submodule.eq_of_le_of_finrank_eq (hle_iff.mpr hB)
    (finrank_map_mulVecLin B _)⟩
variable {F : Type*} [Field F] [NumberField F] {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
private lemma residue_adicInt_eq_zero_iff (x : AdicInt F v) : IsLocalRing.residue (AdicInt F v) x =
    0 ↔ Valued.v (x : Adic F v) ≤ WithZero.exp (-1 : ℤ) := by
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (AdicInt F v)) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, ← pow_one (IsLocalRing.maximalIdeal (AdicInt F v)),
    v.mem_maximalIdeal_pow_iff (K := F), Nat.cast_one]
private def resEntry (x : Adic F v) : resK F v := @dite _ (x ∈ AdicInt F v)
    (Classical.propDecidable _) (fun hx ↦ IsLocalRing.residue (AdicInt F v) ⟨x, hx⟩) (fun _ ↦ 0)
private lemma resEntry_of_mem {x : Adic F v} (hx : x ∈ AdicInt F v) : resEntry x =
    IsLocalRing.residue (AdicInt F v) ⟨x, hx⟩ := dite_eq_left_of_eq_true (eq_true hx)
private def resMat (M : Matrix (Fin n) (Fin n) (Adic F v)) : Matrix (Fin n) (Fin n) (resK F v) :=
    of fun i j ↦ resEntry (M i j)
private lemma resMat_eq_mapMatrix (M : Matrix (Fin n) (Fin n) (Adic F v)) (hM : ∀ i j : Fin n, M i
    j ∈ AdicInt F v) : resMat M = (IsLocalRing.residue (AdicInt F v)).mapMatrix (of fun i j ↦ ⟨M i
    j, hM i j⟩) := ext fun i j ↦ resEntry_of_mem (hM i j)
private lemma resMat_one : resMat (1 : Matrix (Fin n) (Fin n) (Adic F v)) = 1 := by
  rw [resMat_eq_mapMatrix 1 (isIntegralAdicGL_one F n v)]
  have h1 : (of fun i j : Fin n ↦ (⟨(1 : Matrix (Fin n) (Fin n) (Adic F v)) i j,
    isIntegralAdicGL_one F n v i j⟩ : AdicInt F v)) = 1 := ext fun i j ↦ Subtype.ext <| by
      exact (eq_or_ne i j).elim (fun h ↦ h ▸ by simp) fun h ↦ by simp [one_apply_ne h]
  rw [h1, map_one]
private lemma resMat_mul {M₁ M₂ : Matrix (Fin n) (Fin n) (Adic F v)} (hM₁ : ∀ i j : Fin n, M₁ i j ∈
    AdicInt F v) (hM₂ : ∀ i j : Fin n, M₂ i j ∈ AdicInt F v) : resMat (M₁ * M₂) = resMat M₁ *
    resMat M₂ := by
  have hM₁₂ : ∀ i j : Fin n, (M₁ * M₂) i j ∈ AdicInt F v := fun i j ↦ by
    rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _ (hM₁ i k) (hM₂ k j)
  rw [resMat_eq_mapMatrix _ hM₁₂, resMat_eq_mapMatrix _ hM₁, resMat_eq_mapMatrix _ hM₂, ← map_mul]
  exact congrArg _ (ext fun i j ↦ Subtype.ext (by simp [Matrix.mul_apply]))
private def resGL : HypK F n v →* GL (Fin n) (resK F v) where
  toFun u :=
    { val := resMat u.1.val
      inv := resMat (u.1⁻¹).val
      val_inv := by
        rw [← resMat_mul ((memHyp_iff u.1).mp u.2).1 ((memHyp_iff u.1⁻¹).mp (Subgroup.inv_mem _
          u.2)).1, Units.mul_inv, resMat_one]
      inv_val := by
        rw [← resMat_mul ((memHyp_iff u.1⁻¹).mp (Subgroup.inv_mem _ u.2)).1 ((memHyp_iff u.1).mp
          u.2).1, Units.inv_mul, resMat_one] }
  map_one' := Units.ext resMat_one
  map_mul' a b := Units.ext (resMat_mul ((memHyp_iff a.1).mp a.2).1
    ((memHyp_iff b.1).mp b.2).1)
private lemma resGL_surjective : Function.Surjective (resGL (F := F) (n := n) (v := v)) := fun A ↦
    by
    let M : Matrix (Fin n) (Fin n) (AdicInt F v) := of fun i j ↦ Classical.choose
      (IsLocalRing.residue_surjective (A.val i j))
    have hM : (IsLocalRing.residue (AdicInt F v)).mapMatrix M = A.val := ext fun i j ↦
      Classical.choose_spec (IsLocalRing.residue_surjective (A.val i j))
    have hdet_ne : IsLocalRing.residue (AdicInt F v) (det M) ≠ 0 := by
      simpa [RingHom.map_det, hM] using Units.ne_zero (GeneralLinearGroup.det A)
    obtain ⟨k_int, _⟩ := (isUnit_iff_isUnit_det M).mpr (IsLocalRing.notMem_maximalIdeal.mp (mt
      Ideal.Quotient.eq_zero_iff_mem.mpr hdet_ne))
    have hu_mem : GeneralLinearGroup.map (AdicInt F v).subtype k_int ∈ HypK F n v := by
      rw [HypK, localHyperspecialSubgroup_def]
      exact ⟨k_int, rfl⟩
    let u : HypK F n v := ⟨GeneralLinearGroup.map (AdicInt F v).subtype k_int, hu_mem⟩
    refine ⟨u, Units.ext ?_⟩
    change resMat u.1.val = A.val
    rw [resMat_eq_mapMatrix u.1.val ((memHyp_iff u.1).mp u.2).1, ← hM]
    congr 1
private lemma coweight_val_diag (ϖ : (Adic F v)ˣ) (r : ℕ) (i : Fin n) : (cowDiag n ϖ r).val i i =
    ((if i.1 < r then ϖ else 1 : (Adic F v)ˣ) : Adic F v) := by
  rw [cowDiag, coe_fundamentalCoweightDiag, diagonal_apply_eq]
private lemma coweight_val_ne (ϖ : (Adic F v)ˣ) (r : ℕ) {i j : Fin n} (h : i ≠ j) : (cowDiag n ϖ
    r).val i j = 0 := by
  rw [cowDiag, coe_fundamentalCoweightDiag, diagonal_apply_ne _ h]
private lemma inv_coweight_val_eq_diagonal (ϖ : (Adic F v)ˣ) (r : ℕ) : ((cowDiag n ϖ r)⁻¹).val =
    diagonal fun k : Fin n ↦ ((if k.1 < r then ϖ⁻¹ else 1 : (Adic F v)ˣ) : Adic F v) := by
  let d : Fin n → Adic F v := fun k ↦ ((if k.1 < r then ϖ⁻¹ else 1 : (Adic F v)ˣ) : Adic F v)
  have hmul : (cowDiag n ϖ r).val * diagonal d = 1 := by
    rw [cowDiag, coe_fundamentalCoweightDiag, diagonal_mul_diagonal]
    ext a b
    exact (eq_or_ne a b).elim (fun h ↦ h ▸ (Classical.em (a.1 < r)).elim (fun ha ↦ by simp [d, ha])
      fun ha ↦ by simp [d, ha]) fun hab ↦ by simp [one_apply_ne hab, hab]
  rw [← Matrix.one_mul (diagonal d), ← Units.inv_mul (cowDiag n ϖ r), Matrix.mul_assoc, hmul,
    Matrix.mul_one]
private lemma mul_inv_coweight_apply (M : Matrix (Fin n) (Fin n) (Adic F v)) (ϖ : (Adic F v)ˣ) (r :
    ℕ) (i j : Fin n) : (M * ((cowDiag n ϖ r)⁻¹).val) i j = M i j * ((if j.1 < r then ϖ⁻¹ else 1 :
    (Adic F v)ˣ) : Adic F v) := by
  rw [inv_coweight_val_eq_diagonal, Matrix.mul_apply, Finset.sum_eq_single j
    (fun k _ hkj ↦ by simp [diagonal_apply_ne _ hkj]) (fun hj ↦ absurd (Finset.mem_univ j) hj),
    diagonal_apply_eq]
private lemma valued_mul_inv_unif_le_one_iff {ϖ : (Adic F v)ˣ} (hϖ : IsUniformizer (Adic F v) ϖ) (x
    : AdicInt F v) : Valued.v ((x : Adic F v) * ((ϖ⁻¹ : (Adic F v)ˣ) : Adic F v)) ≤ 1 ↔
    IsLocalRing.residue (AdicInt F v) x = 0 := by
  have hϖ_inv : Valued.v ((ϖ⁻¹ : (Adic F v)ˣ) : Adic F v) = WithZero.exp (1 : ℤ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ, ←
      WithZero.exp_neg, neg_neg]
  rw [residue_adicInt_eq_zero_iff, map_mul, hϖ_inv]
  rcases eq_or_ne (Valued.v (x : Adic F v)) 0 with hx0 | hx0
  · simp [hx0]
  · rw [← WithZero.exp_log hx0, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp,
      WithZero.exp_le_exp]
    omega
private lemma conj_coweight_mem_hyperspecial_iff {ϖ : (Adic F v)ˣ} (hϖ : IsUniformizer (Adic F v)
    ϖ) (r : ℕ) (u : HypK F n v) : cowDiag n ϖ r * u.1 * (cowDiag n ϖ r)⁻¹ ∈ HypK F n v ↔ (stdSub
    (resK F v) n r).map (mulVecL (resGL u).val) = stdSub (resK F v) n r := by
  rw [map_stdSubspace_eq_self_iff, memHyp_iff]
  obtain ⟨hu_int, hu_det⟩ := (memHyp_iff u.1).mp u.2
  have hdet1 : Valued.v (det (cowDiag n ϖ r * u.1 * (cowDiag n ϖ r)⁻¹).val) = 1 := by
    change Valued.v (det ((cowDiag n ϖ r).val * u.1.val * ((cowDiag n ϖ r)⁻¹).val)) = 1
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul, hu_det]
  simp only [hdet1, and_true, isIntegralAdicGL_def]
  have hentry : ∀ i j : Fin n, (cowDiag n ϖ r * u.1 * (cowDiag n ϖ r)⁻¹).val i j = ((if i.1 < r
    then ϖ else 1 : (Adic F v)ˣ) : Adic F v) * u.1.val i j * ((if j.1 < r then ϖ⁻¹ else 1 : (Adic F
    v)ˣ) : Adic F v) := fun i j ↦ by
    change ((cowDiag n ϖ r).val * u.1.val * ((cowDiag n ϖ r)⁻¹).val) i j = _
    rw [mul_inv_coweight_apply, Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [coweight_val_ne ϖ r (Ne.symm hki)])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), coweight_val_diag]
  have hϖ_le : Valued.v (ϖ : Adic F v) ≤ 1 := by
    rw [v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by omega)
  refine ⟨fun hint i j hi hj ↦ ?_, fun hres i j ↦ ?_⟩
  · have hij : Valued.v (u.1.val i j * ((ϖ⁻¹ : (Adic F v)ˣ) : Adic F v)) ≤ 1 := by
      simpa [hentry i j, hi, hj] using mem_adicInt_iff.mp (hint i j)
    exact (resEntry_of_mem (hu_int i j)).trans ((valued_mul_inv_unif_le_one_iff hϖ ⟨u.1.val i j,
      hu_int i j⟩).mp hij)
  · rw [mem_adicInt_iff, hentry i j]
    by_cases hj : j.1 < r
    · refine (Classical.em (i.1 < r)).elim (fun hi ↦ ?_) fun hi ↦ ?_
      · simp only [hi, hj, ↓reduceIte, mul_assoc]
        rw [show (ϖ : Adic F v) * (u.1.val i j * ((ϖ⁻¹ : (Adic F v)ˣ) : Adic F v)) = u.1.val i j by
          rw [mul_left_comm, Units.mul_inv, mul_one]]
        exact mem_adicInt_iff.mp (hu_int i j)
      · simpa [hi, hj] using (valued_mul_inv_unif_le_one_iff hϖ ⟨u.1.val i j, hu_int i j⟩).mpr
          ((resEntry_of_mem (hu_int i j)).symm.trans (hres i j hi hj))
    · simp only [hj, ↓reduceIte, Units.val_one, mul_one, map_mul]
      refine mul_le_one' ?_ (mem_adicInt_iff.mp (hu_int i j))
      exact (Classical.em (i.1 < r)).elim (fun hi ↦ by simp [hi, hϖ_le]) fun hi ↦ by simp [hi]
private lemma map_stdSubspace_eq_iff_conj_mem {ϖ : (Adic F v)ˣ} (hϖ : IsUniformizer (Adic F v) ϖ)
    (r : ℕ) (u₁ u₂ : HypK F n v) : (stdSub (resK F v) n r).map (mulVecL (resGL u₁).val) = (stdSub
    (resK F v) n r).map (mulVecL (resGL u₂).val) ↔ cowDiag n ϖ r * (u₁⁻¹ * u₂).1 * (cowDiag n ϖ
    r)⁻¹ ∈ HypK F n v := by
  rw [conj_coweight_mem_hyperspecial_iff hϖ r (u₁⁻¹ * u₂)]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [map_mul, map_mulVecLin_mul, ← heq, ← map_mulVecLin_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, mulVecLin_one, Submodule.map_id]
  · calc (stdSub (resK F v) n r).map (mulVecL (resGL u₁).val)
        = ((stdSub (resK F v) n r).map (mulVecL (resGL (u₁⁻¹ * u₂)).val)).map
            (mulVecL (resGL u₁).val) := by rw [heq]
      _ = (stdSub (resK F v) n r).map (mulVecL (resGL u₂).val) := by
            rw [← map_mulVecLin_mul, ← map_mul, mul_inv_cancel_left]
private lemma isIntegralAdicGL_mul_inv_coweight_iff {ϖ : (Adic F v)ˣ} (hϖ : IsUniformizer (Adic F
    v) ϖ) (r : ℕ) {g : GL (Fin n) (Adic F v)} (hg : IsIntegralAdicGL F n v g) (u : HypK F n v) :
    IsIntegralAdicGL F n v (g * u.1 * (cowDiag n ϖ r)⁻¹) ↔ (stdSub (resK F v) n r).map (mulVecL
    (resGL u).val) ≤ LinearMap.ker (mulVecL (resMat g.val)) := by
  have hu_int : IsIntegralAdicGL F n v u.1 := ((memHyp_iff u.1).mp u.2).1
  have hgu_int : IsIntegralAdicGL F n v (g * u.1) := isIntegralAdicGL_mul hg hu_int
  have hres_mul : resMat (g * u.1).val = resMat g.val * (resGL u).val := resMat_mul hg hu_int
  have hentry : ∀ i j : Fin n, (g * u.1 * (cowDiag n ϖ r)⁻¹).val i j = (g * u.1).val i j * ((if j.1
    < r then ϖ⁻¹ else 1 : (Adic F v)ˣ) : Adic F v) := fun i j ↦ mul_inv_coweight_apply (g *
    u.1).val ϖ r i j
  refine ⟨fun hint y hy ↦ ?_, fun hker i j ↦ ?_⟩
  · rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hres_mul]
    ext i
    change (∑ j : Fin n, resMat (g * u.1).val i j * w j) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 < r
    · have hij : Valued.v ((g * u.1).val i j * ((ϖ⁻¹ : (Adic F v)ˣ) : Adic F v)) ≤ 1 := by
        simpa [hentry i j, hj] using mem_adicInt_iff.mp (hint i j)
      have h0 : resMat (g * u.1).val i j = 0 := (resEntry_of_mem (hgu_int i j)).trans
        ((valued_mul_inv_unif_le_one_iff hϖ ⟨_, hgu_int i j⟩).mp hij)
      rw [h0, zero_mul]
    · rw [hw j hj, mul_zero]
  · rw [mem_adicInt_iff, hentry i j]
    by_cases hj : j.1 < r
    · simp only [hj, ↓reduceIte]
      refine (valued_mul_inv_unif_le_one_iff hϖ ⟨(g * u.1).val i j, hgu_int i j⟩).mpr ?_
      rw [← resEntry_of_mem (hgu_int i j)]
      change resMat (g * u.1).val i j = 0
      have hs : Pi.single j (1 : resK F v) ∈ stdSub (resK F v) n r := fun k hk ↦ Pi.single_eq_of_ne
        (fun h : k = j ↦ hk (h ▸ hj)) 1
      have h0 := congrFun (LinearMap.mem_ker.mp (hker (Submodule.mem_map_of_mem hs))) i
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hres_mul] at h0
      simpa [mulVec, dotProduct, Pi.single_apply] using h0
    · simp only [hj, ↓reduceIte, Units.val_one, mul_one]
      exact mem_adicInt_iff.mp (hgu_int i j)
lemma card_fin_lt_eq {r : ℕ} (hr : r ≤ n) : (Finset.univ.filter (fun i : Fin n ↦ i.1 <
    r)).card = r := by
  have hmap : (Finset.univ : Finset (Fin r)).map ⟨fun j : Fin r ↦ ⟨j.1, lt_of_lt_of_le j.2 hr⟩, fun
    _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ = Finset.univ.filter (fun i : Fin n ↦ i.1 < r) := Finset.ext
    fun i ↦ by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_fin]
lemma isInIntegralDetShell_coweight {ϖ : (Adic F v)ˣ} (hϖ : IsUniformizer (Adic F v) ϖ) (r
    : ℕ) : IsInIntegralDetShell F n v ((Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card)
    (cowDiag n ϖ r) := by
  have hϖ_val : Valued.v (ϖ : Adic F v) = WithZero.exp (-1 : ℤ) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hϖ_le : Valued.v (ϖ : Adic F v) ≤ 1 := by
    rw [hϖ_val, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by omega)
  rw [memShell_iff]
  refine ⟨fun i j ↦ mem_adicInt_iff.mpr ?_, ?_⟩
  · exact (eq_or_ne i j).elim (fun h ↦ h ▸ coweight_val_diag ϖ r i ▸ (Classical.em (i.1 < r)).elim
      (fun hi ↦ by simp [hi, hϖ_le]) fun hi ↦ by simp [hi]) fun hij ↦ by simp [coweight_val_ne ϖ r
      hij]
  · rw [cowDiag, coe_fundamentalCoweightDiag, det_diagonal, map_prod]
    have hfun : (fun i : Fin n ↦ Valued.v (((if i.1 < r then ϖ else 1 : (Adic F v)ˣ) : Adic F v)))
      = fun i : Fin n ↦ if i.1 < r then WithZero.exp (-1 : ℤ) else 1 := funext fun i ↦
      (Classical.em (i.1 < r)).elim (fun hi ↦ by simp [hi, hϖ_val]) fun hi ↦ by simp [hi]
    rw [hfun, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ←
      WithZero.exp_nsmul]
    simp
private lemma valued_det_mul_inv_coweight {ϖ : (Adic F v)ˣ} (hϖ : IsUniformizer (Adic F v) ϖ) {m r
    : ℕ} (hr : r ≤ n) {g : GL (Fin n) (Adic F v)} (hg : IsInIntegralDetShell F n v m g) (u : HypK F
    n v) : Valued.v (det (g * u.1 * (cowDiag n ϖ r)⁻¹).val) = WithZero.exp (-(m : ℤ) + (r : ℤ)) :=
    by
  obtain ⟨_, hg_det⟩ := isInIntegralDetShell_iff_valued.mp hg
  obtain ⟨_, hu_det⟩ := (memHyp_iff u.1).mp u.2
  obtain ⟨_, ht_det⟩ := isInIntegralDetShell_iff_valued.mp (card_fin_lt_eq hr ▸
    isInIntegralDetShell_coweight (F := F) (n := n) hϖ r)
  have ht_inv : det ((cowDiag n ϖ r)⁻¹).val = (det (cowDiag n ϖ r).val)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← det_mul, Units.mul_inv, det_one])
  change Valued.v (det (g.val * u.1.val * ((cowDiag n ϖ r)⁻¹).val)) = _
  rw [det_mul, det_mul, map_mul, map_mul, hg_det, hu_det, mul_one, ht_inv, map_inv₀, ht_det, ←
    WithZero.exp_neg, neg_neg, ← WithZero.exp_add]
private lemma ker_finrank_le_and_ne_zero {m : ℕ} {ϖ : (Adic F v)ˣ} (hϖ : IsUniformizer (Adic F v)
    ϖ) (hm : 1 ≤ m) {g : GL (Fin n) (Adic F v)} (hg_shell : IsInIntegralDetShell F n v m g) :
    Module.finrank (resK F v) (LinearMap.ker (mulVecL (resMat g.val))) ≤ min n m ∧ Module.finrank
    (resK F v) (LinearMap.ker (mulVecL (resMat g.val))) ≠ 0 := by
  obtain ⟨hg, hdet⟩ := isInIntegralDetShell_iff_valued.mp hg_shell
  set V := LinearMap.ker (mulVecL (resMat g.val))
  set d := Module.finrank (resK F v) V
  have hdn : d ≤ n := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le V
  obtain ⟨A, hA⟩ := exists_gl_map_stdSubspace hdn (rfl : Module.finrank (resK F v) V = d)
  obtain ⟨u, hu⟩ := resGL_surjective (F := F) (n := n) (v := v) A
  have hint_d : IsIntegralAdicGL F n v (g * u.1 * (cowDiag n ϖ d)⁻¹) := by
    rw [isIntegralAdicGL_mul_inv_coweight_iff hϖ d hg u, hu, hA]
  have hv_le : Valued.v (det (g * u.1 * (cowDiag n ϖ d)⁻¹).val) ≤ 1 := valued_det_le_one _ fun i j
    ↦ mem_adicInt_iff.mp (hint_d i j)
  rw [valued_det_mul_inv_coweight hϖ hdn hg_shell u, ← WithZero.exp_zero, WithZero.exp_le_exp]
    at hv_le
  refine ⟨le_min hdn (by omega), fun hd0 ↦ ?_⟩
  have hdet_res : det (resMat g.val) = 0 := by
    let M : Matrix (Fin n) (Fin n) (AdicInt F v) := of fun i j ↦ ⟨g.val i j, hg i j⟩
    rw [resMat_eq_mapMatrix g.val hg, ← RingHom.map_det, residue_adicInt_eq_zero_iff]
    have hcoe : ((det M : AdicInt F v) : Adic F v) = det g.val :=
      RingHom.map_det (AdicInt F v).subtype M
    rw [hcoe, hdet, WithZero.exp_le_exp]
    omega
  obtain ⟨w, hw_ne, hw0⟩ := exists_mulVec_eq_zero_iff.mpr hdet_res
  have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hd0
  exact hw_ne ((Submodule.mem_bot (R := resK F v)).mp (hbot ▸ LinearMap.mem_ker.mpr hw0))
end ResidueAndBruhatHelpers
variable {F : Type*} [Field F] [NumberField F]
/-- Fiber of `(m - r)`-shell and `r`-spherical coset pairs multiplying to `q`. -/
@[expose] def convFiber {n : ℕ} {v : PrimePl F} (ϖ : (Adic F v)ˣ) (m r : ℕ)
    (sStab : Finset (SphCoset F n v ϖ r)) (decEqQ : DecidableEq (LocCoset F n v))
    (q : LocCoset F n v) : Finset (LocCoset F n v × SphCoset F n v ϖ r) :=
  @Finset.filter _ (fun p : LocCoset F n v × SphCoset F n v ϖ r ↦
    (QuotMk (p.1.out * p.2.out.1 * cowDiag n ϖ r) : LocCoset F n v) = q) (fun _ ↦ decEqQ _ _)
    (shellCosets F n v (m - r) ×ˢ sStab)
lemma localCosetTerm_out {n : ℕ} {v : PrimePl F} {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) (locHom : GL (Fin
    n) (Adic F v) →* G) (x : H) (hinv : ∀ k ∈ HypK F n v, π (locHom k) x = x) (q : LocCoset F n v)
    : locTerm π locHom x hinv q = π (locHom q.out) x :=
  congrArg (locTerm π locHom x hinv) (QuotientGroup.out_eq' q).symm
lemma sum_alt_conv_fiber_eq_zero {n m : ℕ} {v : PrimePl F} {ϖ : (Adic F v)ˣ} (hϖ :
    IsUniformizer (Adic F v) ϖ) (hm : 1 ≤ m) {q : LocCoset F n v} (hq : q ∈ shellCosets F n v m)
    (sStab : ∀ r : ℕ, Finset (SphCoset F n v ϖ r)) (hsStab : ∀ (r : ℕ) u, u ∈ sStab r) (decEqQ :
    DecidableEq (LocCoset F n v)) : (∑ r ∈ Finset.range (min n m + 1), (-1 : ℂ) ^ r * (absNormC v)
    ^ r.choose 2 * ((convFiber ϖ m r (sStab r) decEqQ q).card : ℂ)) = 0 := by
  have hg_shell := (memCosets_iff q).mp hq
  obtain ⟨hle_min, hd_ne⟩ := ker_finrank_le_and_ne_zero hϖ hm hg_shell
  set V := LinearMap.ker (mulVecL (resMat q.out.val))
  let ftV : Fintype (Submodule (resK F v) V) := Fintype.ofFinite _
  let decR (r : ℕ) (U : Submodule (resK F v) V) : Decidable (Module.finrank (resK F v) U = r) :=
    Nat.decEq _ _
  let subR (r : ℕ) := @Finset.filter _ (fun U : Submodule (resK F v) V ↦ Module.finrank (resK F v)
    U = r) (decR r) (@Finset.univ _ ftV)
  have hfr_comap : ∀ W : Submodule (resK F v) (Fin n → resK F v), W ≤ V → Module.finrank (resK F v)
    (W.comap V.subtype) = Module.finrank (resK F v) W := fun W hWV ↦ by
      have heq := ((W.comap V.subtype).equivMapOfInjective V.subtype
        Subtype.val_injective).finrank_eq
      rwa [Submodule.map_comap_eq_self (V.range_subtype.symm ▸ hWV)] at heq
  have hcard_eq : ∀ r ∈ Finset.range (min n m + 1), (convFiber ϖ m r (sStab r) decEqQ q).card =
    (subR r).card := fun r hr_mem ↦ by
    have hrn : r ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)).trans (min_le_left n m)
    set t_r := cowDiag n ϖ r
    let fibL := convFiber ϖ m r (sStab r) decEqQ q
    have hk_mem : ∀ p ∈ fibL, q.out⁻¹ * (p.1.out * p.2.out.1 * t_r) ∈ HypK F n v := fun p hp ↦
      QuotientGroup.eq.mp (((@Finset.mem_filter _ _ (fun _ ↦ decEqQ _ _) _ _).mp hp).2.trans
      (QuotientGroup.out_eq' q).symm).symm
    have hWV_of : ∀ p (hp : p ∈ fibL), (stdSub (resK F v) n r).map (mulVecL (resGL ⟨q.out⁻¹ *
      (p.1.out * p.2.out.1 * t_r), hk_mem p hp⟩).val) ≤ V := fun p hp ↦ by
        have hp_prod := ((@Finset.mem_filter _ _ (fun _ ↦ decEqQ _ _) _ _).mp hp).1
        let k : HypK F n v := ⟨q.out⁻¹ * (p.1.out * p.2.out.1 * t_r), hk_mem p hp⟩
        have hgk : q.out * (q.out⁻¹ * (p.1.out * p.2.out.1 * t_r)) * t_r⁻¹ =
            p.1.out * p.2.out.1 := by group
        exact (isIntegralAdicGL_mul_inv_coweight_iff hϖ r hg_shell.1 k).mp (hgk ▸
          isIntegralAdicGL_mul (((memCosets_iff p.1).mp (Finset.mem_product.mp hp_prod).1).1)
          (((memHyp_iff _).mp p.2.out.2).1))
    refine Finset.card_bij (fun p hp ↦ ((stdSub (resK F v) n r).map (mulVecL (resGL ⟨q.out⁻¹ *
      (p.1.out * p.2.out.1 * t_r), hk_mem p hp⟩).val)).comap V.subtype) (fun p hp ↦ ?_) (fun p₁ hp₁
      p₂ hp₂ heq ↦ ?_) (fun U hU ↦ ?_)
    · refine (@Finset.mem_filter _ _ (decR r) _ _).mpr ⟨@Finset.mem_univ _ ftV _, ?_⟩
      rw [hfr_comap _ (hWV_of p hp), finrank_map_mulVecLin, finrank_stdSubspace _ hrn]
    · let k₁ : HypK F n v := ⟨q.out⁻¹ * (p₁.1.out * p₁.2.out.1 * t_r), hk_mem p₁ hp₁⟩
      let k₂ : HypK F n v := ⟨q.out⁻¹ * (p₂.1.out * p₂.2.out.1 * t_r), hk_mem p₂ hp₂⟩
      have hm_eq := congrArg (Submodule.map V.subtype) heq
      rw [Submodule.map_comap_eq_self (V.range_subtype.symm ▸ hWV_of p₁ hp₁),
        Submodule.map_comap_eq_self (V.range_subtype.symm ▸ hWV_of p₂ hp₂)] at hm_eq
      have hconj := (map_stdSubspace_eq_iff_conj_mem hϖ r k₁ k₂).mp hm_eq
      have hq_rel : (p₁.1.out)⁻¹ * p₂.1.out ∈ HypK F n v := (show (p₁.1.out)⁻¹ * p₂.1.out =
        p₁.2.out.1 * (t_r * ((q.out⁻¹ * (p₁.1.out * p₁.2.out.1 *
          t_r))⁻¹ * (q.out⁻¹ * (p₂.1.out * p₂.2.out.1 * t_r))) * t_r⁻¹) * (p₂.2.out.1)⁻¹ by group)
          ▸
          Subgroup.mul_mem _ (Subgroup.mul_mem _ p₁.2.out.2 hconj) (Subgroup.inv_mem _ p₂.2.out.2)
      have hq₁₂ : p₁.1 = p₂.1 := (QuotientGroup.out_eq' p₁.1).symm.trans ((QuotientGroup.eq.mpr
        hq_rel).trans (QuotientGroup.out_eq' p₂.1))
      have hu_stab : (p₁.2.out)⁻¹ * p₂.2.out ∈ SphStab F n v ϖ r := by
        rw [mem_sphericalDoubleCosetStab_iff, Subgroup.coe_mul, Subgroup.coe_inv]
        have heq : t_r⁻¹ * (p₁.2.out.1⁻¹ * p₂.2.out.1) * t_r = k₁.1⁻¹ * k₂.1 := by
          dsimp only [k₁, k₂]
          rw [hq₁₂]
          group
        exact heq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ k₁.2) k₂.2
      exact Prod.ext hq₁₂ ((QuotientGroup.out_eq' p₁.2).symm.trans ((QuotientGroup.eq.mpr
        hu_stab).trans (QuotientGroup.out_eq' p₂.2)))
    · have hU_r := ((@Finset.mem_filter _ _ (decR r) _ _).mp hU).2
      let W := U.map V.subtype
      have hWV : W ≤ V := Submodule.map_subtype_le V U
      have hW_comap : W.comap V.subtype = U := Submodule.comap_map_eq_of_injective
        Subtype.val_injective U
      obtain ⟨A, hA⟩ := exists_gl_map_stdSubspace hrn
        (by rw [← hfr_comap W hWV, hW_comap, hU_r] : Module.finrank (resK F v) W = r)
      obtain ⟨k₀, hk₀⟩ := resGL_surjective (F := F) (n := n) (v := v) A
      have hmap_k₀ : (stdSub (resK F v) n r).map (mulVecL (resGL k₀).val) = W := by
        rw [hk₀, hA]
      let g₁ := q.out * k₀.1 * t_r⁻¹
      let q₁ : LocCoset F n v := QuotMk g₁
      have hrm : r ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)).trans (min_le_right n
        m)
      have hq₁_mem : q₁ ∈ shellCosets F n v (m - r) := by
        rw [memCosets_mk, memShell_iff]
        refine ⟨(isIntegralAdicGL_mul_inv_coweight_iff hϖ r hg_shell.1 k₀).mpr (hmap_k₀ ▸ hWV), ?_⟩
        rw [valued_det_mul_inv_coweight hϖ hrn hg_shell k₀]
        exact congrArg _ (by omega)
      have hv₁_mem : q₁.out⁻¹ * g₁ ∈ HypK F n v := QuotientGroup.eq.mp (QuotientGroup.out_eq' q₁)
      let u : SphCoset F n v ϖ r := QuotMk ⟨q₁.out⁻¹ * g₁, hv₁_mem⟩
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (SphStab F n v ϖ r) ⟨q₁.out⁻¹ * g₁, hv₁_mem⟩
      have hprod_eq : q₁.out * u.out.1 * t_r = q.out * (k₀.1 * (t_r⁻¹ * h.1.1 * t_r)) := by
        rw [congrArg Subtype.val hh, Subgroup.coe_mul]
        dsimp only [g₁]
        group
      have hp_fib : (q₁, u) ∈ fibL := (@Finset.mem_filter _ _ (fun _ ↦ decEqQ _ _) _ _).mpr
        ⟨Finset.mem_product.mpr ⟨hq₁_mem, hsStab r u⟩, hprod_eq.symm ▸ (QuotientGroup.eq.mpr ((show
        (q.out * (k₀.1 * (t_r⁻¹ * h.1.1 * t_r)))⁻¹ * q.out =
            (k₀.1 * (t_r⁻¹ * h.1.1 * t_r))⁻¹ by group) ▸ Subgroup.inv_mem _
            (Subgroup.mul_mem _ k₀.2 ((mem_sphericalDoubleCosetStab_iff ϖ r h.1).mp h.2)))).trans
          (QuotientGroup.out_eq' q)⟩
      refine ⟨(q₁, u), hp_fib, ?_⟩
      let kp : HypK F n v := ⟨q.out⁻¹ * (q₁.out * u.out.1 * t_r), hk_mem (q₁, u) hp_fib⟩
      have hconj_kp : t_r * (k₀⁻¹ * kp).1 * t_r⁻¹ ∈ HypK F n v := (hprod_eq.symm ▸ (show t_r *
        (k₀.1⁻¹ * (q.out⁻¹ * (q.out * (k₀.1 *
          (t_r⁻¹ * h.1.1 * t_r))))) * t_r⁻¹ = h.1.1 by group)) ▸ h.1.2
      rw [((map_stdSubspace_eq_iff_conj_mem hϖ r k₀ kp).mpr hconj_kp).symm, hmap_k₀, hW_comap]
  set d := Module.finrank (resK F v) V
  have hnat_q : Nat.card (resK F v) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
    exact (Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv).symm
  have hterm : ∀ r ∈ Finset.range (min n m + 1), (-1 : ℂ) ^ r * (absNormC v) ^ r.choose 2 *
    ((convFiber ϖ m r (sStab r) decEqQ q).card : ℂ) = (-1 : ℂ) ^ r * (absNormC v) ^ r.choose 2 *
    qBinom (absNormC v) d r := fun r hr ↦ by
    have hqb : (subR r).card = qBinom (Ideal.absNorm v.asIdeal) d r := by
      rw [← Nat.card_eq_finsetCard, Nat.card_congr (Equiv.subtypeEquivRight fun U ↦
        (@Finset.mem_filter _ _ (decR r) (@Finset.univ _ ftV) U).trans
          (and_iff_right (@Finset.mem_univ _ ftV U))),
        Submodule.natCard_finrank_eq (F := resK F v) (V := V) r, hnat_q]
    rw [hcard_eq r hr, hqb, show ((qBinom (Ideal.absNorm v.asIdeal) d r : ℕ) : ℂ) =
      qBinom (absNormC v) d r by
        simpa using RingHom.map_qBinom (Nat.castRingHom ℂ) (Ideal.absNorm v.asIdeal) d r]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
    hle_min))]
  · rw [Finset.sum_alternating_pow_choose_two_qBinom]
    simp [hd_ne]
  · intro r _ hnot
    have hlt : d < r := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hnot))
    rw [qBinom_eq_zero_of_lt _ hlt, mul_zero]
private lemma one_sub_C_mul_X_mul_mk_pow (c : ℂ) : (((1 - C c * X : ℂ[X]) : PowerSeries ℂ)) *
    PowerSeries.mk (fun m ↦ c ^ m) = 1 := by
  have hcoe : (((1 - C c * X : ℂ[X]) : PowerSeries ℂ)) = 1 - PowerSeries.C c * PowerSeries.X := by
    simp [coe_sub, coe_mul, coe_C, coe_X]
  rw [hcoe]
  refine PowerSeries.ext fun m ↦ Nat.casesOn m (by simp) fun m ↦ ?_
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ', sub_self]
  simp
theorem toPowerSeries_unramifiedSatakeInvPoly_mul_mk_hsymm {n : ℕ} (β : Fin n → ℂ) :
    ((unramifiedSatakeInvPoly β : PowerSeries ℂ)) * PowerSeries.mk (fun m ↦ MvPolynomial.aeval β
    (MvPolynomial.hsymm (Fin n) ℂ m)) = 1 := by
  have hcoe : ((SatakeInv β : PowerSeries ℂ)) = ∏ j : Fin n, (((1 - C (β j) * X : ℂ[X]) :
    PowerSeries ℂ)) := by
    change coeToPowerSeries.ringHom (SatakeInv β) = _
    rw [unramifiedSatakeInvPoly_def, map_prod]
    rfl
  rw [hcoe, mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) β, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ one_sub_C_mul_X_mul_mk_pow (β j)
lemma newton_wronski_esymm_hsymm {n m : ℕ} (hm : 1 ≤ m) (β : Fin n → ℂ) : (∑ r ∈
    Finset.range (min n m + 1), (-1 : ℂ) ^ r * mvAeval β (mvEsymm (Fin n) ℂ r) * mvAeval β (mvHsymm
    (Fin n) ℂ (m - r))) = 0 := by
  have h0 := congrArg (PowerSeries.coeff m) (toPowerSeries_unramifiedSatakeInvPoly_mul_mk_hsymm β)
  have hm_ne : m ≠ 0 := by omega
  simp only [PowerSeries.coeff_one, hm_ne, ↓reduceIte, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
  have hvan : ∀ r ∈ Finset.range (m + 1), r ∉ Finset.range (min n m + 1) → PowerSeries.coeff r
    (SatakeInv β : PowerSeries ℂ) * PowerSeries.coeff (m - r) (PowerSeries.mk fun k ↦ mvAeval β
    (mvHsymm (Fin n) ℂ k)) = 0 := fun r hr hnot ↦ by
      simp only [Finset.mem_range] at hr hnot
      have hemp : Finset.powersetCard r (Finset.univ : Finset (Fin n)) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simpa using (by omega : n < r))
      rw [coeff_coe, coeff_unramifiedSatakeInvPoly, MvPolynomial.esymm, hemp]
      simp
  rw [← Finset.sum_subset (Finset.range_mono (by omega : min n m + 1 ≤ m + 1)) hvan] at h0
  exact (Finset.sum_congr rfl fun r _ ↦ by
    rw [coeff_coe, coeff_unramifiedSatakeInvPoly, PowerSeries.coeff_mk]).trans h0
lemma matrixIntegralHeckeOp_eq_smul {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (v :
    PrimePl F) {x y : H} {c : ℂ} (hy : y = c • x) (hx : ∀ k ∈ HypK F n v, π (adicGl F n v k) x = x)
    (hy_inv : ∀ k ∈ HypK F n v, π (adicGl F n v k) y = y) (m : ℕ) : heckeOp π v y hy_inv m = c •
    heckeOp π v x hx m := by
  rw [matrixIntegralHeckeOp_def, matrixIntegralHeckeOp_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [localCosetTerm_out, localCosetTerm_out, hy, ContinuousLinearMap.map_smul]
/-- Local matrix-integral Hecke witness formula $T_v(m) x_0 = N(v)^{m(n-1)/2} h_m(\alpha) x_0$. -/
theorem exists_matrixIntegralHeckeOp_eq_hsymm_smul {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (v :
    HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂˣ) (hα : HasUnramifiedSatakeParameter π v α) : ∃ (x₀ :
    H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x₀ = x₀), x₀ ≠
    0 ∧ ∀ m : ℕ, matrixIntegralHeckeOp π v x₀ hinv m = (((Ideal.absNorm v.asIdeal : ℂ) ^ ((((m : ℝ)
    * ((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))) * MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
    (MvPolynomial.hsymm (Fin n) ℂ m)) • x₀ := by
  obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff π v α).mp hα
  refine ⟨x₀, hinv, hx₀, fun m ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (Adic F v)
  let decEqQ : DecidableEq (LocCoset F n v) := Classical.decEq _
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rcases eq_or_ne n 0 with rfl | hn0
      · have hemp : integralDetShellCosets F 0 v m = ∅ := Finset.ext fun q ↦ by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          simp only [memCosets_mk, memShell_iff, det_fin_zero, map_one, ← WithZero.exp_zero,
            WithZero.exp_inj, Finset.notMem_empty, iff_false, not_and]
          exact fun _ ↦ by omega
        have hhs0 : mvAeval (fun j : Fin 0 ↦ (α j : ℂ)) (mvHsymm (Fin 0) ℂ m) = 0 := by
          simpa [hm0] using congrArg (PowerSeries.coeff m) (mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ)
            (fun j : Fin 0 ↦ (α j : ℂ)))
        rw [matrixIntegralHeckeOp_def, hemp, Finset.sum_empty, hhs0, mul_zero, zero_smul]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        let ftStab (r : ℕ) : Fintype (SphCoset F n v ϖ r) := @Fintype.ofFinite _
          (AdelicRankinSelberg.QuotientHaar.finite_quotient_sphericalDoubleCosetStab hϖ r)
        let sphSum (r : ℕ) : H := (@Finset.univ _ (ftStab r)).sum (sphTerm π (adicGl F n v) x₀ hinv
          ϖ r)
        have ht0 : fundamentalCoweightDiag (n := n) ϖ 0 = 1 :=
          Units.ext (by simp [coe_fundamentalCoweightDiag])
        have hsph_eval : ∀ r : ℕ, r ≤ n → sphSum r = (((absNormC v) ^ (cowShiftC r n)) * mvAeval
          (fun j : Fin n ↦ (α j : ℂ)) (mvEsymm (Fin n) ℂ r)) • x₀ := fun r hrn ↦ by
          rcases eq_or_ne r 0 with rfl | hr0
          · have hrel : ∀ a : SphCoset F n v ϖ 0, a = QuotMk 1 := fun a ↦ by
              obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
              exact QuotientGroup.eq.mpr (by simp [mem_sphericalDoubleCosetStab_iff, ht0])
            have huniv : @Finset.univ _ (ftStab 0) = {QuotMk 1} := Finset.ext fun a ↦ by
              simp [hrel a]
            dsimp only [sphSum]
            rw [huniv, Finset.sum_singleton]
            change sphTerm π (adicGl F n v) x₀ hinv ϖ 0 (Quotient.mk (QuotientGroup.leftRel _) 1) =
              _
            simp [sphericalCosetTerm_mk, ht0, one_apply_eq_self]
          · let k : Fin n := ⟨r - 1, by omega⟩
            have hk : k.1 + 1 = r := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr0)
            obtain ⟨hfin_k, heig_k⟩ := heig ϖ hϖ k
            rw [show @Fintype.ofFinite _ hfin_k = ftStab (k.1 + 1) from Subsingleton.elim _ _, hk]
              at heig_k
            simpa only [hk] using heig_k
        have hsph_inv : ∀ r : ℕ, r ≤ n → ∀ k ∈ HypK F n v, π (adicGl F n v k) (sphSum r) = sphSum r
          := fun r hrn k hk ↦ by
          rw [hsph_eval r hrn, ContinuousLinearMap.map_smul, hinv k hk]
        have hconv_fib : ∀ (r : ℕ) (hrn : r ≤ n), r ≤ m → heckeOp π v (sphSum r) (hsph_inv r
          hrn) (m - r) = ∑ q ∈ shellCosets F n v m, ((convFiber ϖ m r (@Finset.univ _ (ftStab r))
          decEqQ q).card : ℂ) • locTerm π (adicGl F n v) x₀ hinv q := fun r hrn hrm ↦ by
          rw [matrixIntegralHeckeOp_def]
          have hterm : ∀ q₁ ∈ shellCosets F n v (m - r), locTerm π (adicGl F n v) (sphSum r)
            (hsph_inv r hrn) q₁ = ∑ u ∈ @Finset.univ _ (ftStab r), locTerm π (adicGl F n v) x₀ hinv
            (QuotMk (q₁.out * u.out.1 * cowDiag n ϖ r)) := fun q₁ _ ↦ by
            rw [localCosetTerm_out, map_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            conv_lhs => rw [← QuotientGroup.out_eq' u]
            rw [sphericalCosetTerm_mk, localCosetTerm_mk, ← ContinuousLinearMap.comp_apply, ←
              ContinuousLinearMap.mul_def, ← map_mul, ← map_mul, mul_assoc]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_product']
          let instDecEqQ : DecidableEq (LocCoset F n v) := decEqQ
          rw [← Finset.sum_fiberwise_of_maps_to (t := shellCosets F n v m) (g := fun p ↦ (QuotMk
            (p.1.out * p.2.out.1 * cowDiag n ϖ r) : LocCoset F n v))]
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            change ∑ p ∈ convFiber ϖ m r (@Finset.univ _ (ftStab r)) decEqQ q, locTerm π (adicGl F
              n v) x₀ hinv (QuotMk (p.1.out * p.2.out.1 * cowDiag n ϖ r)) = _
            rw [Finset.sum_congr rfl fun p hp ↦ by
              rw [((@Finset.mem_filter _ _ (fun _ ↦ decEqQ _ _) _ _).mp hp).2],
              Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
          · intro p hp
            rw [memCosets_mk, memShell_iff]
            obtain ⟨hq₁_int, hq₁_det⟩ := isInIntegralDetShell_iff_valued.mp ((memCosets_iff p.1).mp
              (Finset.mem_product.mp hp).1)
            obtain ⟨hu_int, hu_det⟩ := (memHyp_iff p.2.out.1).mp p.2.out.2
            obtain ⟨ht_int, ht_det⟩ := isInIntegralDetShell_iff_valued.mp (card_fin_lt_eq hrn ▸
              isInIntegralDetShell_coweight (F := F) (n := n) hϖ r)
            refine ⟨isIntegralAdicGL_mul (isIntegralAdicGL_mul hq₁_int hu_int) ht_int, ?_⟩
            change Valued.v (det (p.1.out.val * p.2.out.1.val * (cowDiag n ϖ r).val)) = _
            rw [det_mul, det_mul, map_mul, map_mul, hq₁_det, hu_det, mul_one, ht_det, ←
              WithZero.exp_add]
            exact congrArg _ (by omega)
        let term (r : ℕ) : H := if hr : r ≤ min n m then ((-1 : ℂ) ^ r * (absNormC v) ^ r.choose 2)
          • heckeOp π v (sphSum r) (hsph_inv r (hr.trans (min_le_left n m))) (m - r) else 0
        have halt_op : (∑ r ∈ Finset.range (min n m + 1), term r) = 0 := by
          have hrew : (∑ r ∈ Finset.range (min n m + 1), term r) = ∑ r ∈ Finset.range (min n m +
            1), ∑ q ∈ shellCosets F n v m, ((-1 : ℂ) ^ r * (absNormC v) ^ r.choose 2 * ((convFiber
            ϖ m r (@Finset.univ _ (ftStab r)) decEqQ q).card : ℂ)) • locTerm π (adicGl F n v) x₀
            hinv q := Finset.sum_congr rfl fun r hr_mem ↦ by
              have hr : r ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
              dsimp only [term]
              rw [dite_eq_left_of_eq_true (eq_true hr), hconv_fib r (hr.trans (min_le_left n m))
                (hr.trans (min_le_right n m)), Finset.smul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_assoc]
          rw [hrew, Finset.sum_comm]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          rw [← Finset.sum_smul, sum_alt_conv_fiber_eq_zero hϖ hm1 hq (fun r ↦ @Finset.univ _
            (ftStab r)) (fun r u ↦ @Finset.mem_univ _ (ftStab r) u) decEqQ, zero_smul]
        rw [Finset.sum_range_succ'] at halt_op
        have hr0_term : term 0 = heckeOp π v x₀ hinv m := by
          dsimp only [term]
          have hc0 : Nat.choose 0 2 = 0 := rfl
          rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le _)), Nat.sub_zero,
            matrixIntegralHeckeOp_eq_smul π v (hsph_eval 0 (Nat.zero_le n)) hinv _ m, hc0]
          simp
        rw [hr0_term] at halt_op
        have htail : (∑ i ∈ Finset.range (min n m), term (i + 1)) = ((absNormC v) ^ (halfShiftC m
          n) * ∑ i ∈ Finset.range (min n m), (-1 : ℂ) ^ (i + 1) * mvAeval (fun j : Fin n ↦ (α j :
          ℂ)) (mvEsymm (Fin n) ℂ (i + 1)) * mvAeval (fun j : Fin n ↦ (α j : ℂ)) (mvHsymm (Fin n) ℂ
          (m - (i + 1)))) • x₀ := by
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          set r := i + 1
          have hr_min : r ≤ min n m := Finset.mem_range.mp hi
          have hrn : r ≤ n := hr_min.trans (min_le_left n m)
          have hrm : r ≤ m := hr_min.trans (min_le_right n m)
          dsimp only [term]
          rw [dite_eq_left_of_eq_true (eq_true hr_min), matrixIntegralHeckeOp_eq_smul π v
            (hsph_eval r hrn) hinv _ (m - r),
            ih (m - r) (by omega), smul_smul, smul_smul]
          congr 1
          have hexp_real : (r.choose 2 : ℝ) + (r : ℝ) * ((n - r : ℕ) : ℝ) / 2 + ((m - r : ℕ) : ℝ) *
            ((n - 1 : ℕ) : ℝ) / 2 = (m : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
            have h2r : (2 : ℝ) * (r.choose 2 : ℝ) = (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.choose_two_right r ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self
                r).two_dvd : 2 * r.choose 2 = r * (r - 1))
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h2r
            have hch2 : (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by linarith
            rw [hch2, Nat.cast_sub hrn, Nat.cast_sub hrm, Nat.cast_sub hn1, Nat.cast_one]
            ring
          have hcpow_combine : ((absNormC v) ^ r.choose 2) * ((absNormC v) ^ (cowShiftC r n)) *
            ((absNormC v) ^ (halfShiftC (m - r) n)) = (absNormC v) ^ (halfShiftC m n) := by
            rw [← cpow_natCast, ← cpow_add _ _ v.natCast_absNorm_ne_zero, ← cpow_add _ _
              v.natCast_absNorm_ne_zero]
            dsimp only [cowShiftC, halfShiftC]
            exact congrArg _ (by exact_mod_cast hexp_real)
          linear_combination ((-1 : ℂ) ^ r * mvAeval (fun j : Fin n ↦ (α j : ℂ)) (mvEsymm (Fin n) ℂ
            r) * mvAeval (fun j : Fin n ↦ (α j : ℂ)) (mvHsymm (Fin n) ℂ (m - r))) * hcpow_combine
        have hnw := newton_wronski_esymm_hsymm hm1 (fun j : Fin n ↦ (α j : ℂ))
        rw [Finset.sum_range_succ'] at hnw
        simp only [pow_zero, MvPolynomial.esymm_zero, map_one, one_mul, Nat.sub_zero] at hnw
        rw [htail, eq_neg_of_add_eq_zero_left hnw, mul_neg, neg_smul, add_comm] at halt_op
        exact add_neg_eq_zero.mp halt_op
private lemma aeval_hsymm_prod_fin_one {n : ℕ} (β : Fin n → ℂ) (m : ℕ) : mvAeval (fun q : Fin n ×
    Fin 1 ↦ β q.1 * (1 : ℂ)) (mvHsymm (Fin n × Fin 1) ℂ m) = mvAeval β (mvHsymm (Fin n) ℂ m) := by
  have h1 := mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (fun q : Fin n × Fin 1 ↦ β q.1 * (1 : ℂ))
  have h2 : (∏ i : Fin n, ∏ _ : Fin 1, PowerSeries.mk fun k ↦ (β i * (1 : ℂ)) ^ k) =
      ∏ i : Fin n, PowerSeries.mk fun k ↦ β i ^ k := Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [Fintype.prod_prod_type, h2, ← mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) β] at h1
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff m) h1
private lemma stdCoeff_primeIdealPow_eq {n : ℕ} (S : Finset (PrimePl F)) (α : PrimePl F → Fin n →
    ℂˣ) (v : PrimePl F) (m : ℕ) : StdCoeff S α (v.primeIdealPow m) = mvAeval (@ite _ (v ∈ S)
    (Classical.propDecidable _) 0 (fun j : Fin n ↦ (α v j : ℂ))) (mvHsymm (Fin n) ℂ m) := by
  rw [partialStandardLIdealCoeff_apply, HeightOneSpectrum.coe_primeIdealPow,
    unramifiedRankinCoeff_prime_pow, aeval_hsymm_prod_fin_one]
theorem partialStandardLIdealCoeff_primeIdealPow_of_mem {n : ℕ} {S : Finset (HeightOneSpectrum (𝓞
    F))} (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) (m :
    ℕ) : partialStandardLIdealCoeff S α (v.primeIdealPow m) = if m = 0 then 1 else 0 := by
  rw [stdCoeff_primeIdealPow_eq]
  simp only [hv, ↓reduceIte]
  have hc := congrArg (PowerSeries.coeff m) (mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (0 : Fin n →
    ℂ))
  rw [Finset.prod_eq_one fun _ _ ↦ PowerSeries.ext fun k ↦ Nat.casesOn k (by simp) fun _ ↦ by simp]
    at hc
  simpa [PowerSeries.coeff_one] using hc
theorem partialStandardLIdealCoeff_primeIdealPow_of_notMem {n : ℕ} {S : Finset (HeightOneSpectrum
    (𝓞 F))} (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    (m : ℕ) : partialStandardLIdealCoeff S α (v.primeIdealPow m) = MvPolynomial.aeval (fun j : Fin
    n ↦ (α v j : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ m) := by
  rw [stdCoeff_primeIdealPow_eq]
  simp only [hv, ↓reduceIte]
theorem toPowerSeries_unramifiedSatakeInvPoly_mul_partialStandardLIdealCoeff {n : ℕ} {S : Finset
    (HeightOneSpectrum (𝓞 F))} (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) {v : HeightOneSpectrum (𝓞
    F)} (hv : v ∉ S) : ((unramifiedSatakeInvPoly (fun j : Fin n ↦ (α v j : ℂ)) : PowerSeries ℂ)) *
    PowerSeries.mk (fun m ↦ partialStandardLIdealCoeff S α (v.primeIdealPow m)) = 1 := by
  simp_rw [partialStandardLIdealCoeff_primeIdealPow_of_notMem α hv]
  exact toPowerSeries_unramifiedSatakeInvPoly_mul_mk_hsymm _
private lemma aeval_hsymm_mul_pow_eq {n : ℕ} (β : Fin n → ℂ) (z : ℂ) (m : ℕ) : mvAeval β (mvHsymm
    (Fin n) ℂ m) * z ^ m = mvAeval (fun j ↦ β j * z) (mvHsymm (Fin n) ℂ m) := by
  have h := (MvPolynomial.isHomogeneous_hsymm (σ := Fin n) (R := ℂ) m).eval₂_const_mul (algebraMap
    ℂ ℂ) β z
  have hfun : (fun j : Fin n ↦ z * β j) = fun j : Fin n ↦ β j * z := funext fun j ↦ mul_comm z (β
    j)
  simpa only [MvPolynomial.aeval_def, hfun, mul_comm (z ^ m)] using h.symm
private lemma aeval_hsymm_eq_completeSymmPoly {n : ℕ} (γ : Fin n → ℂ) (m : ℕ) : mvAeval γ (mvHsymm
    (Fin n) ℂ m) = cSymm n m γ := by
  rw [hsymm_eq_sum_piAntidiag (σ := Fin n) ℂ m, map_sum,
    GodementJacquet.SatakeEuler.completeSymmPoly_def]
  rw [show Finset.piAntidiag (Finset.univ : Finset (Fin n)) m = valShell n m from Finset.ext fun k
    ↦ by
      simp [Finset.mem_piAntidiag, GodementJacquet.SatakeEuler.multiIndexWeight_def]]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [map_prod]
theorem hasSum_hsymm_mul_pow {n : ℕ} (β : Fin n → ℂ) {z : ℂ} (hz : ∀ j : Fin n, ‖β j * z‖ < 1) :
    HasSum (fun m : ℕ ↦ MvPolynomial.aeval β (MvPolynomial.hsymm (Fin n) ℂ m) * z ^ m)
    (((unramifiedSatakeInvPoly β).eval z)⁻¹) := by
  simp_rw [aeval_hsymm_mul_pow_eq, aeval_hsymm_eq_completeSymmPoly]
  have hhs := GodementJacquet.SatakeEuler.hasSum_completeSymmPoly_eq_unramifiedLocalL
    (q := 1) (α := fun j ↦ β j * z) (s := 0) (fun j ↦ by simpa using hz j)
  have hval : GodementJacquet.SatakeEuler.unramifiedLocalL 1 (fun j ↦ β j * z) 0 = ((SatakeInv
    β).eval z)⁻¹ := by
    rw [GodementJacquet.SatakeEuler.unramifiedLocalL_eq_prod, unramifiedSatakeInvPoly_def,
      eval_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  simpa [hval] using hhs
theorem summable_hsymm_mul_pow_iff {n : ℕ} (β : Fin n → ℂ) (z : ℂ) : Summable (fun m : ℕ ↦
    MvPolynomial.aeval β (MvPolynomial.hsymm (Fin n) ℂ m) * z ^ m) ↔ ∀ j : Fin n, ‖β j * z‖ < 1 :=
    by
  refine ⟨fun hs j₀ ↦ ?_, fun hz ↦ (hasSum_hsymm_mul_pow β hz).summable⟩
  simp_rw [aeval_hsymm_mul_pow_eq] at hs
  set γ : Fin n → ℂ := fun j ↦ β j * z
  let Q : ℂ[X] := ∏ j ∈ Finset.univ.erase j₀, (1 - C (γ j) * X)
  have hgeom : (PowerSeries.mk fun m ↦ γ j₀ ^ m) * (((1 - C (γ j₀) * X : ℂ[X]) : PowerSeries ℂ)) =
    1 := mul_comm (PowerSeries.mk fun m ↦ γ j₀ ^ m) _ ▸ one_sub_C_mul_X_mul_mk_pow (γ j₀)
  have hQ_mul : ((Q : PowerSeries ℂ)) * PowerSeries.mk (fun m ↦ mvAeval γ (mvHsymm (Fin n) ℂ m)) =
    PowerSeries.mk (fun m ↦ γ j₀ ^ m) := by
    have h1 := congrArg ((PowerSeries.mk fun m ↦ γ j₀ ^ m) * ·)
      (toPowerSeries_unramifiedSatakeInvPoly_mul_mk_hsymm γ)
    rw [show ((SatakeInv γ : PowerSeries ℂ)) = (((1 - C (γ j₀) * X : ℂ[X]) : PowerSeries ℂ)) *
      (Q : PowerSeries ℂ) by rw [unramifiedSatakeInvPoly_def,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), coe_mul],
      ← mul_assoc, ← mul_assoc, hgeom, one_mul, mul_one] at h1
    exact h1
  set d := Q.natDegree + 1
  have hpow_eq : ∀ m : ℕ, γ j₀ ^ (m + d) = ∑ k ∈ Finset.range d, Q.coeff k * mvAeval γ (mvHsymm
    (Fin n) ℂ (m + (d - k))) := fun m ↦ by
    have hc := (congrArg (PowerSeries.coeff (m + d)) hQ_mul).symm
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    have hvan : ∀ k ∈ Finset.range (m + d + 1), k ∉ Finset.range d → PowerSeries.coeff k (Q :
      PowerSeries ℂ) * PowerSeries.coeff (m + d - k) (PowerSeries.mk fun r ↦ mvAeval γ (mvHsymm
      (Fin n) ℂ r)) = 0 := fun k _ hk ↦ by
      simp only [Finset.mem_range, not_lt] at hk
      rw [coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d ≤ m + d + 1)) hvan] at hc
    exact hc.trans (Finset.sum_congr rfl fun k hk ↦ by
      rw [coeff_coe, PowerSeries.coeff_mk, Nat.add_sub_assoc (Nat.le_of_lt (Finset.mem_range.mp
        hk))])
  have hsum_t : ∀ U : Finset ℕ, Tendsto (fun m : ℕ ↦ ∑ k ∈ U, Q.coeff k * mvAeval γ (mvHsymm (Fin
    n) ℂ (m + (d - k))) ) atTop (𝓝 0) := fun U ↦ by
    refine Finset.induction_on U (by simp) fun k R hk ih ↦ ?_
    simp_rw [Finset.sum_insert hk]
    simpa using ((hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat (d - k))).const_mul (Q.coeff
      k)).add ih
  have hlim : Tendsto (fun m : ℕ ↦ γ j₀ ^ (m + d)) atTop (𝓝 0) := by
    simpa only [← hpow_eq] using hsum_t (Finset.range d)
  refine lt_of_not_ge fun hge ↦ ?_
  obtain ⟨m, hm⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds
    zero_lt_one)).exists
  rw [norm_pow] at hm
  exact not_le_of_gt hm (one_le_pow₀ hge)
lemma det_norm_cpow_mul_half_shift (v : PrimePl F) (n m : ℕ) (s : ℂ) : (((absNormR v) ^
    (-(m : ℤ)) : ℝ) : ℂ) ^ (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2) * (absNormC v) ^ (halfShiftC m n) =
    ((absNormC v) ^ (-s)) ^ m := by
  have hN_pos : (0 : ℝ) < (absNormR v) := by
    exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hz_pos : 0 < (absNormR v) ^ (-(m : ℤ)) := zpow_pos hN_pos _
  have hN_ne : (((absNormR v) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr hN_pos.ne'
  have hlog_z : log (((absNormR v) ^ (-(m : ℤ)) : ℝ) : ℂ) = -(m : ℂ) * log ((absNormR v) : ℂ) := by
    rw [← ofReal_log hz_pos.le, Real.log_zpow, ofReal_mul, ofReal_intCast, Int.cast_neg,
      Int.cast_natCast, ofReal_log hN_pos.le]
  rw [show (absNormC v) = ((absNormR v) : ℂ) by simp [absNormC, absNormR],
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz_pos.ne'), cpow_def_of_ne_zero hN_ne,
    cpow_def_of_ne_zero hN_ne, ← exp_add, ← exp_nat_mul, hlog_z]
  refine congrArg exp ?_
  dsimp only [halfShiftC]
  push_cast
  ring
/-- Local Godement–Jacquet unramified matrix-zeta calculation matching
`partialStandardLIdealCoeff`. -/
theorem exists_localGodementMatrixZeta_hasSum {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (S :
    Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) {v :
    HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (hα : HasUnramifiedSatakeParameter π v (α v)) : ∃ (x₀ :
    H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x₀ = x₀), x₀ ≠
    0 ∧ (∀ (m : ℕ) (s : ℂ), (∑ q ∈ integralDetShellCosets F n v m, ((‖Matrix.det q.out.val‖ : ℂ) ^
    (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2)) • localCosetTerm π (glOfAdicCompletion F n v) x₀ hinv q) =
    idealTerm F (partialStandardLIdealCoeff S α) s (v.primeIdealPow m) • x₀) ∧ ∀ s : ℂ, (∀ j : Fin
    n, ‖(α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1) → HasSum (fun m : ℕ ↦ ∑ q ∈
    integralDetShellCosets F n v m, ((‖Matrix.det q.out.val‖ : ℂ) ^ (s + (((n - 1 : ℕ) : ℝ) : ℂ) /
    2)) • localCosetTerm π (glOfAdicCompletion F n v) x₀ hinv q) (((unramifiedSatakeInvPoly (fun j
    : Fin n ↦ (α v j : ℂ))).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ • x₀) := by
  obtain ⟨x₀, hinv, hx₀, hm_op⟩ := exists_matrixIntegralHeckeOp_eq_hsymm_smul π v (α v) hα
  have hshell : ∀ (m : ℕ) (s : ℂ), (∑ q ∈ shellCosets F n v m, ((‖det q.out.val‖ : ℂ) ^ (s + (((n -
    1 : ℕ) : ℝ) : ℂ) / 2)) • locTerm π (adicGl F n v) x₀ hinv q) = idealTerm F (StdCoeff S α) s
    (v.primeIdealPow m) • x₀ := fun m s ↦ by
    have hconst : ∀ q ∈ shellCosets F n v m, ((‖det q.out.val‖ : ℂ) ^ (s + (((n - 1 : ℕ) : ℝ) : ℂ)
      / 2)) • locTerm π (adicGl F n v) x₀ hinv q = (((absNormR v) ^ (-(m : ℤ)) : ℝ) : ℂ) ^ (s +
      (((n - 1 : ℕ) : ℝ) : ℂ) / 2) • locTerm π (adicGl F n v) x₀ hinv q := fun q hq ↦ by
      rw [((isInIntegralDetShell_def F n v m q.out).mp ((memCosets_iff q).mp hq)).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.smul_sum, ← matrixIntegralHeckeOp_def, hm_op m,
      smul_smul, IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
      partialStandardLIdealCoeff_primeIdealPow_of_notMem α hv m]
    congr 1
    rw [← mul_assoc, det_norm_cpow_mul_half_shift, mul_comm]
  refine ⟨x₀, hinv, hx₀, hshell, fun s hs ↦ ?_⟩
  simp_rw [hshell _ s, IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
    partialStandardLIdealCoeff_primeIdealPow_of_notMem α hv]
  exact (hasSum_hsymm_mul_pow (fun j : Fin n ↦ (α v j : ℂ)) hs).smul_const x₀
end LocalGodementJacquetZeta
theorem eval_one_unramifiedSatakeInvPoly_mul {n : ℕ} (β : Fin n → ℂ) (z : ℂ) :
    (unramifiedSatakeInvPoly (fun j : Fin n ↦ β j * z)).eval 1 = (unramifiedSatakeInvPoly β).eval z
    := by
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, eval_prod, eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp
variable {F : Type*} [Field F] [NumberField F]
/-- Finite product of inverse unramified Satake Euler factors over $T$. -/
def finitePlaceEulerFactorProd {n : ℕ} (T : Finset (HeightOneSpectrum (𝓞 F))) (α :
    HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (s : ℂ) : ℂ := ∏ v ∈ T, (unramifiedSatakeInvPoly (fun j :
    Fin n ↦ (α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).eval 1
local notation "EulerProd" => finitePlaceEulerFactorProd
theorem finitePlaceEulerFactorProd_def {n : ℕ} (T : Finset (HeightOneSpectrum (𝓞 F))) (α :
    HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (s : ℂ) : finitePlaceEulerFactorProd T α s = ∏ v ∈ T,
    (unramifiedSatakeInvPoly
      (fun j : Fin n ↦ (α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).eval 1 := by rfl
@[simp, grind =] theorem finitePlaceEulerFactorProd_empty {n : ℕ} (α : HeightOneSpectrum (𝓞 F) →
    Fin n → ℂˣ) (s : ℂ) :
    finitePlaceEulerFactorProd (F := F) ∅ α s = 1 := by simp [finitePlaceEulerFactorProd]
theorem finitePlaceEulerFactorProd_eq_prod_eval {n : ℕ} (T : Finset (HeightOneSpectrum (𝓞 F))) (α :
    HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (s : ℂ) : finitePlaceEulerFactorProd T α s = ∏ v ∈ T,
    (unramifiedSatakeInvPoly (fun j : Fin n ↦ (α v j : ℂ))).eval ((Ideal.absNorm v.asIdeal : ℂ) ^
    (-s)) := Finset.prod_congr rfl fun v _ ↦ eval_one_unramifiedSatakeInvPoly_mul (fun j ↦ (α v j :
    ℂ)) _
theorem finitePlaceEulerFactorProd_eq_prod_prod {n : ℕ} (T : Finset (HeightOneSpectrum (𝓞 F))) (α :
    HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (s : ℂ) : finitePlaceEulerFactorProd T α s = ∏ v ∈ T, ∏ j
    : Fin n, (1 - (α v j : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  rw [finitePlaceEulerFactorProd_def]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [unramifiedSatakeInvPoly_def, eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp
theorem differentiable_finitePlaceEulerFactorProd {n : ℕ} (T : Finset (HeightOneSpectrum (𝓞 F))) (α
    : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) : Differentiable ℂ (finitePlaceEulerFactorProd T α) :=
    fun s ↦ by
  rw [funext (finitePlaceEulerFactorProd_eq_prod_prod T α)]
  exact DifferentiableAt.fun_finsetProd fun v _ ↦ DifferentiableAt.fun_finsetProd fun j _ ↦
    (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const _).mul
    (differentiableAt_id.neg.const_cpow (Or.inl v.natCast_absNorm_ne_zero)))
theorem analyticOnNhd_finitePlaceEulerFactorProd {n : ℕ} (T : Finset (HeightOneSpectrum (𝓞 F))) (α
    : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) : AnalyticOnNhd ℂ (finitePlaceEulerFactorProd T α)
    Set.univ := fun z _ ↦ (differentiable_finitePlaceEulerFactorProd T α).analyticAt z
theorem finitePlaceEulerFactorProd_ne_zero_of_one_le_re {n : ℕ} (T : Finset (HeightOneSpectrum (𝓞
    F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (hbound : ∀ v ∈ T, ∀ j : Fin n, ‖(α v j : ℂ)‖ <
    (Ideal.absNorm v.asIdeal : ℝ)) {s : ℂ} (hs : 1 ≤ s.re) : finitePlaceEulerFactorProd T α s ≠ 0
    := by
  rw [finitePlaceEulerFactorProd_eq_prod_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v hv ↦ Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
  have hq_gt : (1 : ℝ) < (absNormR v) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_pos : (0 : ℝ) < (absNormR v) := zero_lt_one.trans hq_gt
  have hrpow_le : (absNormR v) ^ (-s.re) ≤ (absNormR v)⁻¹ := Real.rpow_neg_one (absNormR v) ▸
      Real.rpow_le_rpow_of_exponent_le hq_gt.le (by linarith)
  have hlt1 : ‖(α v j : ℂ) * (absNormC v) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos
      (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)), neg_re]
    exact (mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_right
      (hbound v hv j) (inv_pos.mpr hq_pos)).trans_eq (mul_inv_cancel₀ hq_pos.ne'))
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt1
  exact lt_irrefl 1 hlt1
omit [NumberField F] in
private lemma mk_pow_eq_primeIdealPow (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) : (⟨v.asIdeal ^ k,
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k v.ne_bot)⟩ : (Ideal (𝓞 F))⁰) = v.primeIdealPow k
    := Subtype.ext (HeightOneSpectrum.coe_primeIdealPow v k).symm
private lemma eq_of_isMultiplicative_primePow {f g : IdealArithmeticFunction F} (hf :
    f.IsMultiplicative) (hg : g.IsMultiplicative) (h : ∀ (v : PrimePl F) (k : ℕ), f
    (v.primeIdealPow k) = g (v.primeIdealPow k)) : f = g := by
  ext A
  obtain ⟨T, e, hA⟩ := Ideal.exists_eq_prod_pow (I := (A : Ideal (𝓞 F)))
    (nonZeroDivisors.coe_ne_zero A)
  rw [hf.map_prod_pow T e A hA, hg.map_prod_pow T e A hA]
  exact Finset.prod_congr rfl fun v _ ↦ by rw [mk_pow_eq_primeIdealPow, h v (e v)]
theorem isMultiplicative_partialStandardLIdealCoeff {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) : (partialStandardLIdealCoeff S α).IsMultiplicative
    := ⟨by rw [partialStandardLIdealCoeff_apply, Submonoid.coe_one, Ideal.one_eq_top,
    unramifiedRankinCoeff_top], fun {_ _} hIJ ↦ by
      rw [partialStandardLIdealCoeff_apply, partialStandardLIdealCoeff_apply,
        partialStandardLIdealCoeff_apply, Submonoid.coe_mul]
      exact unramifiedRankinCoeff_mul_of_isCoprime _ _
        (AdelicRankinSelberg.QuotientHaar.sup_eq_top_of_isRelPrime_ideal hIJ)⟩
private def partialStandardLEuler {n : ℕ} (S : Finset (PrimePl F)) (α : PrimePl F → Fin n → ℂˣ) :
    EulerProductData F where
  toIdealArithmeticFunction := StdCoeff S α
  isMultiplicative := isMultiplicative_partialStandardLIdealCoeff S α
private lemma restrictAway_partialStandardLEuler [DecidableEq (PrimePl F)] {n : ℕ} {S S' : Finset
    (PrimePl F)} (hSS' : S ⊆ S') (α : PrimePl F → Fin n → ℂˣ) : (partialStandardLEuler S
    α).restrictAway ((S' \ S : Finset (PrimePl F)) : Set (PrimePl F)) = partialStandardLEuler S' α
    := by
  classical
  let D := (partialStandardLEuler S α).restrictAway ((S' \ S : Finset (PrimePl F)) : Set (PrimePl
    F))
  refine EulerProductData.ext (congrFun (eq_of_isMultiplicative_primePow D.isMultiplicative
    (isMultiplicative_partialStandardLIdealCoeff S' α) fun v m ↦ ?_))
  rw [show D.toIdealArithmeticFunction (v.primeIdealPow m) = ((partialStandardLEuler S
    α).restrictAway ((S' \ S : Finset (PrimePl F)) : Set (PrimePl F))) (v.primeIdealPow m) from
    rfl, EulerProductData.restrictAway_apply]
  change (if _ then StdCoeff S α (v.primeIdealPow m) else 0) = StdCoeff S' α (v.primeIdealPow m)
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [HeightOneSpectrum.primeIdealPow_zero, (isMultiplicative_partialStandardLIdealCoeff S
      α).map_one, (isMultiplicative_partialStandardLIdealCoeff S' α).map_one]
    simp [Ideal.one_eq_top, Ideal.isPrimeTo_top]
  · rw [HeightOneSpectrum.coe_primeIdealPow, Ideal.isPrimeTo_pow_iff hm0,
      Ideal.isPrimeTo_asIdeal_iff, Finset.mem_coe, Finset.mem_sdiff]
    refine (Classical.em (v ∈ S)).elim (fun hvS ↦ ?_) fun hvS ↦ (Classical.em (v ∈ S')).elim (fun
      hvS' ↦ ?_) fun hvS' ↦ ?_
    · simp [partialStandardLIdealCoeff_primeIdealPow_of_mem α hvS m,
        partialStandardLIdealCoeff_primeIdealPow_of_mem α (hSS' hvS) m, hvS, hm0]
    · simp [partialStandardLIdealCoeff_primeIdealPow_of_mem α hvS' m, hvS, hvS', hm0]
    · simp [partialStandardLIdealCoeff_primeIdealPow_of_notMem α hvS m,
        partialStandardLIdealCoeff_primeIdealPow_of_notMem α hvS' m, hvS']
/-- Finite-place Euler-factor adjustment multiplying `LSeries` from $S$ to $S' \supseteq S$. -/
theorem LSeries_partialStandardLIdealCoeff_of_subset [DecidableEq (HeightOneSpectrum (𝓞 F))] {n :
    ℕ} {S S' : Finset (HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') (α : HeightOneSpectrum (𝓞 F) → Fin
    n → ℂˣ) {s : ℂ} (hs : Summable (idealTerm F (partialStandardLIdealCoeff S α) s)) : LSeries
    (normCoeff F (partialStandardLIdealCoeff S' α)) s = LSeries (normCoeff F
    (partialStandardLIdealCoeff S α)) s * finitePlaceEulerFactorProd (S' \ S) α s := by
  have key := (partialStandardLEuler S α).LSeries_restrictAway_mul_prod_eulerFactor (S' \ S) hs
  rw [restrictAway_partialStandardLEuler hSS' α] at key
  change LSeries (normCoeff F (StdCoeff S' α)) s * ∏ v ∈ S' \ S, (partialStandardLEuler S
    α).eulerFactor v s = LSeries (normCoeff F (StdCoeff S α)) s at key
  have hcongr : ∀ v ∈ S' \ S, (fun m : ℕ ↦ idealTerm F (StdCoeff S α) s (v.primeIdealPow m)) = fun
    m : ℕ ↦ mvAeval (fun j : Fin n ↦ (α v j : ℂ)) (mvHsymm (Fin n) ℂ m) * ((absNormC v) ^ (-s)) ^ m
    := fun v hv ↦ funext fun m ↦ by
    rw [IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
      partialStandardLIdealCoeff_primeIdealPow_of_notMem α (Finset.mem_sdiff.mp hv).2 m]
  have hlt : ∀ v ∈ S' \ S, ∀ j : Fin n, ‖(α v j : ℂ) * (absNormC v) ^ (-s)‖ < 1 := fun v hv ↦ by
    have hls := (partialStandardLEuler S α).LSeriesSummable_localArithmeticFactor hs v
    rw [(partialStandardLEuler S α).localArithmeticFactor_eq] at hls
    have hloc := open TauCeti.IdealArithmeticFunction in
      (LSeriesSummable_localArithmeticFactor_iff_summable_idealTerm_primeIdealPow
        (StdCoeff S α) v).mp hls
    rw [hcongr v hv] at hloc
    exact (summable_hsymm_mul_pow_iff _ _).mp hloc
  have heul : ∀ v ∈ S' \ S, (partialStandardLEuler S α).eulerFactor v s = ((SatakeInv (fun j : Fin
    n ↦ (α v j : ℂ))).eval ((absNormC v) ^ (-s)))⁻¹ := fun v hv ↦ by
    rw [EulerProductData.eulerFactor_eq_tsum]
    exact (hcongr v hv ▸ (hasSum_hsymm_mul_pow _ (hlt v hv)).tsum_eq)
  have hne : EulerProd (S' \ S) α s ≠ 0 := by
    rw [finitePlaceEulerFactorProd_eq_prod_prod]
    refine Finset.prod_ne_zero_iff.mpr fun v hv ↦ Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
    have hj := hlt v hv j
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hj
    exact lt_irrefl 1 hj
  have hmul_one : (∏ v ∈ S' \ S, (partialStandardLEuler S α).eulerFactor v s) * EulerProd (S' \ S)
    α s = 1 := by
    rw [Finset.prod_congr rfl heul, finitePlaceEulerFactorProd_eq_prod_eval,
      Finset.prod_inv_distrib, inv_mul_cancel₀ (finitePlaceEulerFactorProd_eq_prod_eval (S' \ S) α
      s ▸ hne)]
  calc LSeries (normCoeff F (StdCoeff S' α)) s
      = LSeries (normCoeff F (StdCoeff S' α)) s * ((∏ v ∈ S' \ S, (partialStandardLEuler S
        α).eulerFactor v s) * EulerProd (S' \ S) α s) := by
        rw [hmul_one, mul_one]
    _ = LSeries (normCoeff F (StdCoeff S α)) s * EulerProd (S' \ S) α s := by rw [← mul_assoc, key]
theorem summable_idealTerm_partialStandardLIdealCoeff_of_norm_le {n : ℕ} (S : Finset
    (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ C) {s : ℂ} (hs
    : 1 + C + (n : ℝ) < s.re) : Summable (idealTerm F (partialStandardLIdealCoeff S α) s) := by
  classical
  have hcard_anti : ∀ m : ℕ, (valShell n m).card ≤ (m + 1) ^ n := fun m ↦ by
    have hsub : valShell n m ⊆ ((Finset.univ : Finset (Fin n → Fin (m + 1))).map
        ⟨fun f i ↦ (f i : ℕ), fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩) := fun k hk ↦ by
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun i ↦ ⟨k i, Nat.lt_succ_of_le (GodementJacquet.SatakeEuler.mem_valuationShell_iff.mp
        hk ▸ GodementJacquet.SatakeEuler.le_multiIndexWeight k i)⟩, rfl⟩
    simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_card hsub
  have hpp : ∀ (v : PrimePl F) (m : ℕ), ‖StdCoeff S α (v.primeIdealPow m)‖ ≤ (Ideal.absNorm
    (v.primeIdealPow m : Ideal (𝓞 F)) : ℝ) ^ (C + (n : ℝ)) := fun v m ↦ by
    have hq2 : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have : 0 ≤ C + (n : ℝ) := by positivity
    rw [HeightOneSpectrum.absNorm_primeIdealPow, Nat.cast_pow, ← Real.rpow_natCast]
    by_cases hv : v ∈ S
    · rw [partialStandardLIdealCoeff_primeIdealPow_of_mem α hv m]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp only [hm0, ↓reduceIte, norm_zero]
        positivity
    · rw [partialStandardLIdealCoeff_primeIdealPow_of_notMem α hv m,
        aeval_hsymm_eq_completeSymmPoly, GodementJacquet.SatakeEuler.completeSymmPoly_def]
      have hterm : ∀ γ ∈ valShell n m, ‖∏ i : Fin n, (α v i : ℂ) ^ γ i‖ ≤ ((absNormR v) ^ C) ^ m :=
        fun γ hγ ↦ by
          rw [norm_prod, ← GodementJacquet.SatakeEuler.mem_valuationShell_iff_sum.mp hγ, ←
            Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (norm_pow _
            _).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hbound v hv i) (γ i))
      have hcard_q : ((valShell n m).card : ℝ) ≤ ((absNormR v) ^ (n : ℝ)) ^ m := by
        have hnat : (valShell n m).card ≤ (Ideal.absNorm v.asIdeal ^ n) ^ m := (hcard_anti m).trans
          ((Nat.pow_le_pow_left m.lt_two_pow_self n).trans
            (by rw [← pow_mul, mul_comm, pow_mul]
                exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hq2 n) m))
        simpa [Real.rpow_natCast] using (Nat.cast_le (α := ℝ).mpr hnat)
      have hsum_le : ‖∑ γ ∈ valShell n m, ∏ i : Fin n, (α v i : ℂ) ^ γ i‖ ≤ ((absNormR v) ^ (n :
        ℝ)) ^ m * ((absNormR v) ^ C) ^ m := (norm_sum_le _ _).trans ((Finset.sum_le_sum
        hterm).trans
          (by simpa using mul_le_mul_of_nonneg_right hcard_q (by positivity)))
      refine hsum_le.trans_eq ?_
      have hq_nn : (0 : ℝ) ≤ (absNormR v) := Nat.cast_nonneg _
      rw [← mul_pow, mul_comm ((absNormR v) ^ (n : ℝ)),
        ← Real.rpow_add (by exact_mod_cast Nat.zero_lt_one.trans hq2), ← Real.rpow_natCast _ m,
        ← Real.rpow_mul hq_nn, mul_comm _ (m : ℝ), Real.rpow_mul hq_nn]
  have hideal : ∀ I : (Ideal (𝓞 F))⁰, ‖StdCoeff S α I‖ ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (C
    + (n : ℝ)) := fun I ↦ by
    obtain ⟨T, e, hI⟩ := Ideal.exists_eq_prod_pow (I := (I : Ideal (𝓞 F)))
      (nonZeroDivisors.coe_ne_zero I)
    have hInorm : Ideal.absNorm (I : Ideal (𝓞 F)) = ∏ v ∈ T, Ideal.absNorm (v.primeIdealPow (e v) :
      Ideal (𝓞 F)) := by
      simp [hI, map_prod, HeightOneSpectrum.coe_primeIdealPow]
    have hrpow : ∀ U : Finset (PrimePl F), (∏ v ∈ U, (Ideal.absNorm (v.primeIdealPow (e v) : Ideal
      (𝓞 F)) : ℝ)) ^ (C + (n : ℝ)) = ∏ v ∈ U, (Ideal.absNorm (v.primeIdealPow (e v) : Ideal (𝓞 F))
      : ℝ) ^ (C + (n : ℝ)) :=
      fun U ↦ Finset.induction_on U (by simp) fun v R hv ih ↦ by
        rw [Finset.prod_insert hv, Finset.prod_insert hv, Real.mul_rpow (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _), ih]
    rw [(isMultiplicative_partialStandardLIdealCoeff S α).map_prod_pow T e I hI, norm_prod, hInorm,
      Nat.cast_prod, hrpow T]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ mk_pow_eq_primeIdealPow v (e v) ▸
      hpp v (e v)
  let s' : ℂ := ((s.re - (C + (n : ℝ)) : ℝ) : ℂ)
  have hs' : 1 < s'.re := by simpa [s'] using (by linarith : 1 < s.re - (C + (n : ℝ)))
  refine Summable.of_norm_bounded (summable_idealTerm_one_iff.mpr hs').norm fun I ↦ ?_
  rw [norm_idealTerm, norm_idealTerm]
  simp only [Pi.one_apply, norm_one]
  dsimp only [s']
  rw [ofReal_re, Real.rpow_sub (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I),
    one_div_div]
  exact div_le_div_of_nonneg_right (hideal I) (Real.rpow_nonneg (Nat.cast_nonneg _) s.re)
/-- Upward finite-set adjustment transferring continuation and $\mathrm{Re}(s) \ge 1$ nonvanishing.
-/
theorem exists_analyticOnNhd_ne_zero_of_subset [DecidableEq (HeightOneSpectrum (𝓞 F))] {n : ℕ} {S
    S' : Finset (HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') (α : HeightOneSpectrum (𝓞 F) → Fin n →
    ℂˣ) (hsum : ∀ s : ℂ, 1 < s.re → Summable (idealTerm F (partialStandardLIdealCoeff S α) s))
    (hbound : ∀ v ∈ S' \ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ < (Ideal.absNorm v.asIdeal : ℝ)) {L_fn : ℂ →
    ℂ} (hL_an : AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re}) (hL_eq : Set.EqOn L_fn (LSeries (normCoeff
    F (partialStandardLIdealCoeff S α))) {s : ℂ | 1 < s.re}) (hL_ne : ∀ s : ℂ, 1 ≤ s.re → L_fn s ≠
    0) : ∃ L_fn' : ℂ → ℂ, AnalyticOnNhd ℂ L_fn' {s : ℂ | 0 < s.re} ∧ Set.EqOn L_fn' (LSeries
    (normCoeff F (partialStandardLIdealCoeff S' α))) {s : ℂ | 1 < s.re} ∧ ∀ s : ℂ, 1 ≤ s.re → L_fn'
    s ≠ 0 := by
  refine ⟨fun s ↦ L_fn s * EulerProd (S' \ S) α s, fun z hz ↦ (hL_an z hz).fun_mul
    (analyticOnNhd_finitePlaceEulerFactorProd (S' \ S) α z (Set.mem_univ z)), fun s hs ↦ ?_, fun s
    hs ↦ mul_ne_zero (hL_ne s hs) (finitePlaceEulerFactorProd_ne_zero_of_one_le_re (S' \ S) α
    hbound hs)⟩
  dsimp only
  rw [LSeries_partialStandardLIdealCoeff_of_subset hSS' α (hsum s hs), hL_eq hs]
/-- Downward reduction of $\mathrm{Re}(s) \ge 1$ nonvanishing from $S$ to $S' \supseteq S$. -/
theorem ne_zero_of_one_le_re_of_superset [DecidableEq (HeightOneSpectrum (𝓞 F))] {n : ℕ} {S S' :
    Finset (HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S') (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) {C
    : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ v ∉ S, ∀ j : Fin n, ‖(α v j : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal :
    ℝ) ^ C) {L_fn L_fn' : ℂ → ℂ} (hL_an : AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re}) (hL_eq :
    Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α))) {s : ℂ | 1 < s.re})
    (hL'_an : AnalyticOnNhd ℂ L_fn' {s : ℂ | 0 < s.re}) (hL'_eq : Set.EqOn L_fn' (LSeries
    (normCoeff F (partialStandardLIdealCoeff S' α))) {s : ℂ | 1 < s.re}) (hL'_ne : ∀ s : ℂ, 1 ≤
    s.re → L_fn' s ≠ 0) : (∀ s : ℂ, 0 < s.re → L_fn' s = L_fn s * finitePlaceEulerFactorProd (S' \
    S) α s) ∧ ∀ s : ℂ, 1 ≤ s.re → L_fn s ≠ 0 := by
  have hprod_an : AnalyticOnNhd ℂ (fun s ↦ L_fn s * EulerProd (S' \ S) α s) {s : ℂ | 0 < s.re} :=
    fun z hz ↦ (hL_an z hz).fun_mul (analyticOnNhd_finitePlaceEulerFactorProd (S' \ S) α z
    (Set.mem_univ z))
  let s₀ : ℂ := ((C + (n : ℝ) + 2 : ℝ) : ℂ)
  have hs₀_pos : 0 < s₀.re := by simpa [s₀] using (by positivity : 0 < C + (n : ℝ) + 2)
  have hs₀_in : s₀ ∈ {s : ℂ | 1 + C + (n : ℝ) < s.re} := by
    simpa [s₀] using (by linarith : 1 + C + (n : ℝ) < C + (n : ℝ) + 2)
  have hev : L_fn' =ᶠ[𝓝 s₀] fun s ↦ L_fn s * EulerProd (S' \ S) α s := mem_of_superset ((isOpen_lt
    continuous_const continuous_re).mem_nhds hs₀_in) fun z hz ↦ by
      have hz1 : 1 < z.re := by
        linarith [show 1 + C + (n : ℝ) < z.re from hz, Nat.cast_nonneg (α := ℝ) n]
      change L_fn' z = L_fn z * EulerProd (S' \ S) α z
      rw [hL'_eq hz1, hL_eq hz1, LSeries_partialStandardLIdealCoeff_of_subset hSS' α
        (summable_idealTerm_partialStandardLIdealCoeff_of_norm_le S α hC hgrowth hz)]
  have heqOn := hL'_an.eqOn_of_preconnected_of_eventuallyEq hprod_an (convex_halfSpace_re_gt
    0).isPreconnected hs₀_pos hev
  exact ⟨fun s hs ↦ heqOn hs, fun s hs ↦ left_ne_zero_of_mul (heqOn (zero_lt_one.trans_le hs) ▸
    hL'_ne s hs)⟩
end AutomorphicForm.RankinSelberg.GodementZeta

end PaperLib
