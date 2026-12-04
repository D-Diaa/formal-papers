/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal
public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Cartan and Iwasawa Decompositions, Hyperspecial Transpose Symmetry, and Adelic Embeddings

Building on `PaperLib.NumberTheory.Automorphic.AdelicSatake` and
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal`, this module establishes the
local non-archimedean Cartan and Iwasawa decompositions, hyperspecial compactness and entry
characterization, matrix transpose anti-involution, single-place adelic embedding continuity and
commutativity, and spherical double-coset quotient finiteness for $\mathrm{GL}_n(F_v)$ over an
arbitrary number field $F$:

1. **Residue finiteness, hyperspecial compactness, and valuation bounds**:
   `finite_quotient_asIdeal`, `natCard_quotient_asIdeal`,
   `localHyperspecialSubgroup_eq_glIntSubgroup`, `mem_localHyperspecialSubgroup_iff_entries`,
   `isOpen_localHyperspecialSubgroup`, `isCompact_localHyperspecialSubgroup`, and
   `uniformizer_zpow_mem_integers_iff`.
2. **Adelic single-place embeddings**: `continuous_glOfAdicCompletion`,
   `glOfAdicCompletion_comm_of_ne`, and `adicComponentGL`.
3. **Transpose involution, Cartan decomposition, and spherical double-coset finiteness**:
   `glTranspose`, `coe_glTranspose`, `glTranspose_one`, `continuous_glTranspose`,
   `glTranspose_mul`, `glTranspose_inv`, `glTranspose_glTranspose`,
   `glTranspose_mem_localHyperspecialSubgroup`, `exists_cartan_glIntSubgroup`,
   `exists_hyperspecial_mul_eq_transpose`, and `finite_quotient_sphericalDoubleCosetStab`.
4. **All-rank local non-archimedean Iwasawa decomposition**:
   `upperUnipotent`, `localCoweightDiag`, `coe_localCoweightDiag`, and
   `exists_local_iwasawa_decomposition`.

## Main declarations

- `PaperLib.NumberTheory.Automorphic.SphericalSatake.finite_quotient_asIdeal`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.natCard_quotient_asIdeal`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.mem_localHyperspecialSubgroup_iff_entries`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.isCompact_localHyperspecialSubgroup`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.uniformizer_zpow_mem_integers_iff`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.continuous_glOfAdicCompletion`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.glOfAdicCompletion_comm_of_ne`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.adicComponentGL`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.glTranspose`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.exists_cartan_glIntSubgroup`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.exists_hyperspecial_mul_eq_transpose`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.finite_quotient_sphericalDoubleCosetStab`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.upperUnipotent`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.localCoweightDiag`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.exists_local_iwasawa_decomposition`
-/

public noncomputable section

open PaperLib.AutomorphicForm Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField Polynomial ValuativeRel TauCeti
open scoped BigOperators MatrixGroups NNReal NumberField nonZeroDivisors Topology WithZero

namespace PaperLib.NumberTheory.Automorphic.SphericalSatake

/-! ### 1. Hyperspecial Subgroups, Residue Quotients, and Adelic Single-Place Embeddings -/

section HyperspecialAndAdelic

/-- Every finite place `v` of a number field `F` has a finite residue quotient `𝓞 F ⧸ v.asIdeal`. -/
theorem finite_quotient_asIdeal {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- Exact cardinality of the residue quotient `𝓞 F ⧸ v.asIdeal`. -/
theorem natCard_quotient_asIdeal {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    Nat.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]

/-- `AutomorphicForm.localHyperspecialSubgroup F n v` coincides with
`Dynamics.glIntSubgroup (v.adicCompletion F) n`. -/
theorem localHyperspecialSubgroup_eq_glIntSubgroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    localHyperspecialSubgroup F n v = Dynamics.glIntSubgroup (v.adicCompletion F) n := by
  ext g
  rw [localHyperspecialSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨k_int, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
      exact (k_int.val i j).2
    · rw [← map_inv, v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
      exact ((k_int⁻¹ : GL (Fin n) (v.adicCompletionIntegers F)).val i j).2
  · rintro ⟨hg, hginv⟩
    have hg' : ∀ i j, g.val i j ∈ v.adicCompletionIntegers F := by
      intro i j
      have h := hg i j
      rwa [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring] at h
    have hginv' : ∀ i j, (g⁻¹ : GL (Fin n) (v.adicCompletion F)).val i j ∈
        v.adicCompletionIntegers F := by
      intro i j
      have h := hginv i j
      rwa [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring] at h
    let M_int : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
      Matrix.of fun i j ↦ ⟨g.val i j, hg' i j⟩
    let N_int : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
      Matrix.of fun i j ↦ ⟨(g⁻¹ : GL (Fin n) (v.adicCompletion F)).val i j, hginv' i j⟩
    have hMN : M_int * N_int = 1 := by
      refine Matrix.ext fun i j ↦ Subtype.ext ?_
      have hij := congrArg (fun M ↦ M i j) (Units.mul_inv g)
      rw [Matrix.mul_apply, Matrix.one_apply] at hij
      rw [Matrix.mul_apply, Matrix.one_apply]
      change (v.adicCompletionIntegers F).subtype _ = (v.adicCompletionIntegers F).subtype _
      simp only [M_int, N_int, Matrix.of_apply, map_sum, map_mul,
        apply_ite (v.adicCompletionIntegers F).subtype, map_one, map_zero]
      exact hij
    have hNM : N_int * M_int = 1 := by
      refine Matrix.ext fun i j ↦ Subtype.ext ?_
      have hij := congrArg (fun M ↦ M i j) (Units.inv_mul g)
      rw [Matrix.mul_apply, Matrix.one_apply] at hij
      rw [Matrix.mul_apply, Matrix.one_apply]
      change (v.adicCompletionIntegers F).subtype _ = (v.adicCompletionIntegers F).subtype _
      simp only [M_int, N_int, Matrix.of_apply, map_sum, map_mul,
        apply_ite (v.adicCompletionIntegers F).subtype, map_one, map_zero]
      exact hij
    refine ⟨⟨M_int, N_int, hMN, hNM⟩, ?_⟩
    apply Units.ext
    refine Matrix.ext fun _ _ ↦ rfl

private lemma mem_localHyperspecialSubgroup_iff_glInt {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (g : GL (Fin n) (v.adicCompletion F)) :
    g ∈ localHyperspecialSubgroup F n v ↔ g ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n :=
  SetLike.ext_iff.mp (localHyperspecialSubgroup_eq_glIntSubgroup F n v) g

/-- Membership in `localHyperspecialSubgroup F n v` characterized by integral matrix and inverse
entries in `v.adicCompletionIntegers F`. -/
theorem mem_localHyperspecialSubgroup_iff_entries {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {g : GL (Fin n) (v.adicCompletion F)} :
    g ∈ localHyperspecialSubgroup F n v ↔
      (∀ i j, g.val i j ∈ v.adicCompletionIntegers F) ∧
        (∀ i j, (g⁻¹).val i j ∈ v.adicCompletionIntegers F) := by
  rw [mem_localHyperspecialSubgroup_iff_glInt]
  change ((∀ i j, g.val i j ∈ 𝒪[v.adicCompletion F]) ∧
      (∀ i j, (g⁻¹).val i j ∈ 𝒪[v.adicCompletion F])) ↔ _
  simp only [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]

/-- `localHyperspecialSubgroup F n v` is an open subgroup of $\mathrm{GL}_n(F_v)$. -/
theorem isOpen_localHyperspecialSubgroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    IsOpen (localHyperspecialSubgroup F n v : Set (GL (Fin n) (v.adicCompletion F))) := by
  rw [localHyperspecialSubgroup_eq_glIntSubgroup]
  exact Dynamics.isOpen_glIntSubgroup (v.adicCompletion F) n

/-- `localHyperspecialSubgroup F n v` is a compact subgroup of $\mathrm{GL}_n(F_v)$. -/
theorem isCompact_localHyperspecialSubgroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact (localHyperspecialSubgroup F n v : Set (GL (Fin n) (v.adicCompletion F))) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_asIdeal v
  have : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    v.isNonarchimedeanLocalField_adicCompletion
  rw [localHyperspecialSubgroup_eq_glIntSubgroup]
  exact Dynamics.isCompact_glIntSubgroup (v.adicCompletion F) n

variable {F : Type*} [Field F] [NumberField F]

private lemma valued_uniformizer_zpow {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (m : ℤ) :
    Valued.v ((ϖ : v.adicCompletion F) ^ m) = WithZero.exp (-m) := by
  have hv1 : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  rw [map_zpow₀, hv1, ← WithZero.exp_zsmul]
  congr 1
  ring

/-- Uniformizer powers `(ϖ : v.adicCompletion F) ^ m` belong to `v.adicCompletionIntegers F` iff
`0 ≤ m`. -/
theorem uniformizer_zpow_mem_integers_iff {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (m : ℤ) :
    (ϖ : v.adicCompletion F) ^ m ∈ v.adicCompletionIntegers F ↔ 0 ≤ m := by
  rw [mem_adicCompletionIntegers, valued_uniformizer_zpow hϖ m, ← WithZero.exp_zero,
    WithZero.exp_le_exp]
  omega

private lemma continuous_gl_of_entry_hom {K R : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}
    (φ : GL (Fin n) K →* GL (Fin n) R) (e : K → R) (he : Continuous e)
    (hval : ∀ g i j, (φ g).val i j = (1 : Matrix (Fin n) (Fin n) R) i j + e ((g.val - 1) i j)) :
    Continuous φ := by
  have hmat : Continuous (fun M : Matrix (Fin n) (Fin n) K ↦ Matrix.of fun i j : Fin n ↦
      (1 : Matrix (Fin n) (Fin n) R) i j + e (M i j - (1 : Matrix (Fin n) (Fin n) K) i j)) :=
    continuous_matrix fun i j ↦ continuous_const.add (he.comp
      ((((continuous_apply j).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → K) i))).sub
        continuous_const))
  rw [Units.continuous_iff]
  have hf1 : (Units.val ∘ φ) = fun g ↦ Matrix.of fun i j ↦
      (1 : Matrix (Fin n) (Fin n) R) i j + e (g.val i j - (1 : Matrix (Fin n) (Fin n) K) i j) :=
    funext fun g ↦ Matrix.ext fun i j ↦ hval g i j
  have hf2 : (fun g ↦ ((φ g)⁻¹ : GL (Fin n) R).val) = fun g ↦ Matrix.of fun i j ↦
      (1 : Matrix (Fin n) (Fin n) R) i j +
        e ((g⁻¹ : GL (Fin n) K).val i j - (1 : Matrix (Fin n) (Fin n) K) i j) :=
    funext fun g ↦
      (congrArg Units.val (map_inv φ g).symm).trans (Matrix.ext fun i j ↦ hval g⁻¹ i j)
  rw [hf1, hf2]
  exact ⟨hmat.comp Units.continuous_val, hmat.comp (Units.continuous_val.comp continuous_inv)⟩

/-- Continuity of the single-place finite adelic embedding `AutomorphicForm.glOfAdicCompletion`. -/
theorem continuous_glOfAdicCompletion (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (glOfAdicCompletion F n v) :=
  continuous_gl_of_entry_hom (glOfAdicCompletion F n v)
    (fun x ↦ AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1)
    (((AdeleRing.continuous_ofAdicCompletion (𝓞 F) F v).comp
      (continuous_id.add continuous_const)).sub continuous_const)
    fun g i j ↦ glOfAdicCompletion_val_apply F n v g i j

/-- Finite-place embeddings `glOfAdicCompletion` at distinct primes $v_1 \neq v_2$ commute. -/
theorem glOfAdicCompletion_comm_of_ne {n : ℕ} {v₁ v₂ : HeightOneSpectrum (𝓞 F)} (hne : v₁ ≠ v₂)
    (g₁ : GL (Fin n) (v₁.adicCompletion F)) (g₂ : GL (Fin n) (v₂.adicCompletion F)) :
    glOfAdicCompletion F n v₁ g₁ * glOfAdicCompletion F n v₂ g₂ =
      glOfAdicCompletion F n v₂ g₂ * glOfAdicCompletion F n v₁ g₁ := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun u ↦ ?_)
  · let proj_inf : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    have hmap (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
        ((A * B) i j).1 = (A.map Prod.fst * B.map Prod.fst) i j := by
      change proj_inf ((A * B) i j) = (A.map proj_inf * B.map proj_inf) i j
      simp [Matrix.mul_apply]
    rw [Units.val_mul, Units.val_mul, hmap, hmap,
      (glOfAdicCompletion_def F n v₁ g₁).1, (glOfAdicCompletion_def F n v₂ g₂).1]
  · let proj_u : AdeleRing (𝓞 F) F →+* u.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ u).comp (RingHom.snd _ _)
    have hmap (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
        ((A * B) i j).2 u = (A.map (fun a ↦ a.2 u) * B.map (fun a ↦ a.2 u)) i j := by
      change proj_u ((A * B) i j) = (A.map proj_u * B.map proj_u) i j
      simp [Matrix.mul_apply]
    rw [Units.val_mul, Units.val_mul, hmap, hmap]
    by_cases hu1 : u = v₁
    · subst hu1
      rw [glOfAdicCompletion_val_snd_of_ne F n hne g₂, Matrix.mul_one, Matrix.one_mul]
    · rw [glOfAdicCompletion_val_snd_of_ne F n hu1 g₁, Matrix.one_mul, Matrix.mul_one]

/-- Extraction of the $v$-component of an adelic matrix $g \in \mathrm{GL}_n(\mathbb{A}_F)$. -/
@[expose]
def adicComponentGL (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) (v.adicCompletion F) :=
  Matrix.GeneralLinearGroup.map
    ((RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _))

end HyperspecialAndAdelic

/-! ### 2. Transpose Anti-Involution, Cartan Decomposition, and Spherical Coset Finiteness -/

section CartanAndTranspose

/-- Matrix transpose anti-involution on $\mathrm{GL}_n(K)$. -/
@[expose]
def glTranspose {K : Type*} [CommRing K] {n : ℕ} (g : GL (Fin n) K) : GL (Fin n) K where
  val := g.val.transpose
  inv := (g⁻¹ : GL (Fin n) K).val.transpose
  val_inv := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]

/-- Underlying matrix of `glTranspose g`. -/
@[simp, grind =]
theorem coe_glTranspose {K : Type*} [CommRing K] {n : ℕ} (g : GL (Fin n) K) :
    (glTranspose g).val = g.val.transpose := by
  rfl

/-- Transpose of `1` in $\mathrm{GL}_n(K)$ is `1`. -/
@[simp, grind =]
theorem glTranspose_one {K : Type*} [CommRing K] {n : ℕ} :
    glTranspose (1 : GL (Fin n) K) = 1 := by
  apply Units.ext
  exact Matrix.transpose_one

/-- Continuity of `glTranspose` on $\mathrm{GL}_n(K)$ over any topological commutative ring $K$. -/
theorem continuous_glTranspose {K : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    {n : ℕ} :
    Continuous (glTranspose (K := K) (n := n)) := by
  rw [Units.continuous_iff]
  have hmat_tr :
      Continuous (Matrix.transpose : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K) :=
    continuous_matrix fun i j ↦
      (continuous_apply i).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → K) j)
  have hval : (Units.val ∘ glTranspose (K := K) (n := n)) = Matrix.transpose ∘ Units.val := rfl
  have hinv : (fun g : GL (Fin n) K ↦ ((glTranspose g)⁻¹ : GL (Fin n) K).val) =
      Matrix.transpose ∘ Units.val ∘ Inv.inv := rfl
  rw [hval, hinv]
  exact ⟨hmat_tr.comp Units.continuous_val,
    hmat_tr.comp (Units.continuous_val.comp continuous_inv)⟩

private lemma glTranspose_mem_glIntSubgroup {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {g : GL (Fin n) K} (hg : g ∈ Dynamics.glIntSubgroup K n) :
    glTranspose g ∈ Dynamics.glIntSubgroup K n :=
  ⟨fun i j ↦ hg.1 j i, fun i j ↦ hg.2 j i⟩

/-- Transpose of a product in $\mathrm{GL}_n(K)$ reverses multiplication order. -/
theorem glTranspose_mul {K : Type*} [CommRing K] {n : ℕ} (a b : GL (Fin n) K) :
    glTranspose (a * b) = glTranspose b * glTranspose a := by
  apply Units.ext
  exact Matrix.transpose_mul a.val b.val

/-- Transpose commutes with inversion in $\mathrm{GL}_n(K)$. -/
theorem glTranspose_inv {K : Type*} [CommRing K] {n : ℕ} (a : GL (Fin n) K) :
    glTranspose a⁻¹ = (glTranspose a)⁻¹ := by
  apply Units.ext
  rfl

/-- Transpose on $\mathrm{GL}_n(K)$ is involutive. -/
@[simp, grind =]
theorem glTranspose_glTranspose {K : Type*} [CommRing K] {n : ℕ} (a : GL (Fin n) K) :
    glTranspose (glTranspose a) = a := by
  apply Units.ext
  exact Matrix.transpose_transpose a.val

/-- `localHyperspecialSubgroup F n v` is stable under `glTranspose`. -/
theorem glTranspose_mem_localHyperspecialSubgroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {g : GL (Fin n) (v.adicCompletion F)}
    (hg : g ∈ localHyperspecialSubgroup F n v) :
    glTranspose g ∈ localHyperspecialSubgroup F n v :=
  (mem_localHyperspecialSubgroup_iff_glInt _).mpr
    (glTranspose_mem_glIntSubgroup ((mem_localHyperspecialSubgroup_iff_glInt g).mp hg))

private lemma permMatrix_glInt {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    ∃ P : GL (Fin n) K, P ∈ Dynamics.glIntSubgroup K n ∧
      (P : Matrix (Fin n) (Fin n) K) = σ.permMatrix K := by
  let P : GL (Fin n) K :=
    { val := σ.permMatrix K
      inv := σ⁻¹.permMatrix K
      val_inv := by
        rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
      inv_val := by
        rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one] }
  have hmem (τ : Equiv.Perm (Fin n)) (i j : Fin n) : τ.permMatrix K i j ∈ 𝒪[K] := by
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  exact ⟨P, ⟨hmem σ, hmem σ⁻¹⟩, rfl⟩

private lemma mul_permMatrix_transpose_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (A * (σ.permMatrix K).transpose) i j = A i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    simp
  · intro m _ hm
    rw [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    simp [hm.symm]
  · intro hj
    exact (hj (Finset.mem_univ (σ j))).elim

private lemma colZeroElim_glInt {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (c : Fin n → K) (hc : ∀ i, c i ∈ 𝒪[K]) :
    ∃ L : GL (Fin (n + 1)) K, L ∈ Dynamics.glIntSubgroup K (n + 1) ∧
      (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then
          Fin.cases 0 (fun i' ↦ -c i') i else 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then Fin.cases 0 (fun i' ↦ -c i') i else 0
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then Fin.cases 0 c i else 0
  have h0s : ∀ k : Fin n, (0 : Fin (n + 1)) ≠ k.succ := fun k ↦ (Fin.succ_ne_zero k).symm
  have hMN : M * N = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, N, h0s]
      · simp [M, N, h0s, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, N, Fin.succ_ne_zero]
      · simp only [M, N, Matrix.of_apply, Matrix.one_apply, Fin.succ_ne_zero, h0s,
          ↓reduceIte, Fin.cases_succ, Fin.succ_inj, mul_zero, zero_add]
        rw [Finset.sum_eq_single i']
        · simp
        · intro k _ hki
          have hne : i' ≠ k := hki.symm
          simp [hne]
        · intro hi'
          exact (hi' (Finset.mem_univ i')).elim
  have hNM : N * M = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, N, h0s]
      · simp [M, N, h0s, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, N, Fin.succ_ne_zero]
      · simp only [M, N, Matrix.of_apply, Matrix.one_apply, Fin.succ_ne_zero, h0s,
          ↓reduceIte, Fin.cases_succ, Fin.succ_inj, mul_zero, zero_add]
        rw [Finset.sum_eq_single i']
        · simp
        · intro k _ hki
          have hne : i' ≠ k := hki.symm
          simp [hne]
        · intro hi'
          exact (hi' (Finset.mem_univ i')).elim
  let L : GL (Fin (n + 1)) K := ⟨M, N, hMN, hNM⟩
  refine ⟨L, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, rfl⟩
  · simp only [L, M, Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · exact Fin.cases (zero_mem _) (fun i' ↦ neg_mem (hc i')) i
    · exact zero_mem _
  · change N i j ∈ 𝒪[K]
    simp only [N, Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · exact Fin.cases (zero_mem _) hc i
    · exact zero_mem _

private lemma blockEmbed_glInt {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (k : GL (Fin n) K) (hk : k ∈ Dynamics.glIntSubgroup K n) :
    ∃ K' : GL (Fin (n + 1)) K, K' ∈ Dynamics.glIntSubgroup K (n + 1) ∧
      (K' : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        Matrix.of fun i j ↦ Fin.cases (if j = 0 then 1 else 0)
          (fun i' ↦ Fin.cases 0 (fun j' ↦ (k : Matrix (Fin n) (Fin n) K) i' j') j) i := by
  let emb (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ Fin.cases (if j = 0 then 1 else 0)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i
  have h0s : ∀ m : Fin n, (0 : Fin (n + 1)) ≠ m.succ := fun m ↦ (Fin.succ_ne_zero m).symm
  have hemb_mul (A B : Matrix (Fin n) (Fin n) K) : emb A * emb B = emb (A * B) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [emb]
      · simp [emb, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [emb]
      · simp [emb, Matrix.mul_apply]
  have hemb_one : emb 1 = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [emb, Matrix.one_apply]
      · simp [emb, Matrix.one_apply, h0s]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [emb, Matrix.one_apply, Fin.succ_ne_zero]
      · simp [emb, Matrix.one_apply, Fin.succ_inj]
  let K' : GL (Fin (n + 1)) K :=
    { val := emb k
      inv := emb (k⁻¹ : GL (Fin n) K)
      val_inv := by
        rw [hemb_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, hemb_one]
      inv_val := by
        rw [hemb_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, hemb_one] }
  refine ⟨K', ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, rfl⟩
  · change emb k i j ∈ 𝒪[K]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [emb, Matrix.of_apply, Fin.cases_zero]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact Fin.cases (by simp [emb]) (fun j' ↦ by simpa [emb] using hk.1 i' j') j
  · change emb (k⁻¹ : GL (Fin n) K) i j ∈ 𝒪[K]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [emb, Matrix.of_apply, Fin.cases_zero]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact Fin.cases (by simp [emb]) (fun j' ↦ by simpa [emb] using hk.2 i' j') j

/-- **Valuative Cartan Decomposition**: every $h \in \mathrm{GL}_n(K)$ over a valuative field $K$
factors as $h = k_1 \cdot \mathrm{diagonalGL}(d) \cdot k_2$ with
$k_1, k_2 \in \mathrm{GL}_n(\mathcal{O}_K)$ and $d : \mathrm{Fin}\,n \to K^\times$. -/
theorem exists_cartan_glIntSubgroup {K : Type*} [Field K] [ValuativeRel K] :
    ∀ {n : ℕ} (h : GL (Fin n) K),
      ∃ (k₁ k₂ : GL (Fin n) K) (d : Fin n → Kˣ),
        k₁ ∈ Dynamics.glIntSubgroup K n ∧
        k₂ ∈ Dynamics.glIntSubgroup K n ∧
        h = k₁ * diagonalGL d * k₂
  | 0, h => by
    refine ⟨1, 1, Fin.elim0, one_mem _, one_mem _, ?_⟩
    apply Units.ext
    refine Matrix.ext fun i ↦ Fin.elim0 i
  | n + 1, h => by
    classical
    have h0s : ∀ m : Fin n, (0 : Fin (n + 1)) ≠ m.succ := fun m ↦ (Fin.succ_ne_zero m).symm
    obtain ⟨p₀, -, hp₀_max⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
      (fun p ↦ ValuativeRel.valuation K
        ((h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p.1 p.2))
      Finset.univ_nonempty
    have hp₀_ne : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p₀.1 p₀.2 ≠ 0 := by
      intro h0
      have hall : ∀ i j, (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j = 0 := by
        intro i j
        have hle := hp₀_max (i, j) (Finset.mem_univ _)
        rw [h0, map_zero, nonpos_iff_eq_zero] at hle
        exact (ValuativeRel.valuation K).zero_iff.mp hle
      have hmul0 : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K).mulVec (Pi.single 0 1) = 0 := by
        rw [Matrix.mulVec_single]
        funext i
        simp [hall i 0]
      have hsing := Matrix.mulVec_injective_of_isUnit h.isUnit
        (hmul0.trans (Matrix.mulVec_zero _).symm)
      simpa using congrFun hsing 0
    obtain ⟨PL, hPL_mem, hPL_eq⟩ := permMatrix_glInt (K := K) (Equiv.swap (0 : Fin (n + 1)) p₀.1)
    obtain ⟨PR, hPR_mem, hPR_eq⟩ := permMatrix_glInt (K := K) (Equiv.swap (0 : Fin (n + 1)) p₀.2)
    let h₁ : GL (Fin (n + 1)) K := PL * h * glTranspose PR
    have hh₁_apply (i j : Fin (n + 1)) :
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j =
          (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
            ((Equiv.swap (0 : Fin (n + 1)) p₀.1) i)
            ((Equiv.swap (0 : Fin (n + 1)) p₀.2) j) := by
      change (PL.val * h.val * PR.val.transpose) i j = _
      rw [hPR_eq, mul_permMatrix_transpose_apply, hPL_eq, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_toPEquiv_mul]
      rfl
    have hh₁_00 : (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 =
        (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p₀.1 p₀.2 := by
      rw [hh₁_apply 0 0]
      simp
    have hh₁_00_ne : (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 ≠ 0 := by
      rwa [hh₁_00]
    have hpos : 0 < ValuativeRel.valuation K
        ((h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0) :=
      zero_lt_iff.mpr ((ValuativeRel.valuation K).ne_zero_iff.mpr hh₁_00_ne)
    let cCol : Fin n → K := fun i' ↦
      (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 /
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0
    have hcCol_int : ∀ i', cCol i' ∈ 𝒪[K] := by
      intro i'
      rw [Valuation.mem_integer_iff, map_div₀]
      refine (div_le_one₀ hpos).mpr ?_
      rw [hh₁_00, hh₁_apply i'.succ 0]
      exact hp₀_max (_, _) (Finset.mem_univ _)
    let cRow : Fin n → K := fun j' ↦
      (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j'.succ /
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0
    have hcRow_int : ∀ j', cRow j' ∈ 𝒪[K] := by
      intro j'
      rw [Valuation.mem_integer_iff, map_div₀]
      refine (div_le_one₀ hpos).mpr ?_
      rw [hh₁_00, hh₁_apply 0 j'.succ]
      exact hp₀_max (_, _) (Finset.mem_univ _)
    obtain ⟨L, hL_mem, hL_eq⟩ := colZeroElim_glInt cCol hcCol_int
    obtain ⟨R, hR_mem, hR_eq⟩ := colZeroElim_glInt cRow hcRow_int
    let h₂ : GL (Fin (n + 1)) K := L * h₁
    have hh₂_row0 (j : Fin (n + 1)) :
        (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j =
          (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j := by
      rw [Units.val_mul, hL_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [h0s, Fin.succ_ne_zero]
    have hh₂_col0 (i' : Fin n) :
        (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 = 0 := by
      rw [Units.val_mul, hL_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.cases_succ, Fin.succ_inj]
      rw [Finset.sum_eq_single i']
      · simp [cCol, div_mul_cancel₀ _ hh₁_00_ne]
      · intro k _ hki
        have hne : i' ≠ k := hki.symm
        simp [hne]
      · intro hi'
        exact (hi' (Finset.mem_univ i')).elim
    let h₃ : GL (Fin (n + 1)) K := h₂ * glTranspose R
    have hh₃_00 : (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 =
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 := by
      change (h₂.val * R.val.transpose) 0 0 = _
      rw [hR_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [hh₂_row0, h0s]
    have hh₃_row0 (j' : Fin n) :
        (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j'.succ = 0 := by
      change (h₂.val * R.val.transpose) 0 j'.succ = 0
      rw [hR_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte,
        Fin.cases_succ, Fin.succ_inj, hh₂_row0]
      rw [Finset.sum_eq_single j']
      · simp [cRow, mul_div_cancel₀ _ hh₁_00_ne]
      · intro k _ hkj
        have hne : j' ≠ k := hkj.symm
        simp [hne]
      · intro hj'
        exact (hj' (Finset.mem_univ j')).elim
    have hh₃_col0 (i' : Fin n) :
        (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 = 0 := by
      change (h₂.val * R.val.transpose) i'.succ 0 = 0
      rw [hR_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [hh₂_col0 i', h0s]
    let B : Matrix (Fin n) (Fin n) K :=
      (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.succ Fin.succ
    have hdet_h₃ : (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det =
        (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 * B.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hzero : ∑ i' : Fin n,
          (-1 : K) ^ (i'.succ : ℕ) *
            (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 *
            ((h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix i'.succ.succAbove Fin.succ).det
          = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by
          rw [hh₃_col0 i', mul_zero, zero_mul]
      rw [hzero, add_zero]
      simp [B]
    have hB_det_unit : IsUnit B.det := by
      rw [isUnit_iff_ne_zero]
      intro hB0
      have hdet0 : (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det = 0 := by
        rw [hdet_h₃, hB0, mul_zero]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp h₃.isUnit).ne_zero hdet0
    let B_gl : GL (Fin n) K :=
      { val := B
        inv := B⁻¹
        val_inv := Matrix.mul_nonsing_inv B hB_det_unit
        inv_val := Matrix.nonsing_inv_mul B hB_det_unit }
    obtain ⟨u₁', u₂', d', hu₁', hu₂', hB_eq⟩ := exists_cartan_glIntSubgroup B_gl
    obtain ⟨U₁, hU₁_mem, hU₁_eq⟩ := blockEmbed_glInt u₁' hu₁'
    obtain ⟨U₂, hU₂_mem, hU₂_eq⟩ := blockEmbed_glInt u₂' hu₂'
    let d₀ : Kˣ := Units.mk0 ((h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0) hh₁_00_ne
    let d : Fin (n + 1) → Kˣ := Fin.cons d₀ d'
    have hh₃_eq : h₃ = U₁ * diagonalGL d * U₂ := by
      apply Units.ext
      have hrhs : (U₁ * diagonalGL d * U₂).val = U₁.val * ((diagonalGL d).val * U₂.val) := by
        rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc]
      rw [hrhs]
      refine Matrix.ext fun i j ↦ ?_
      rw [coe_diagonalGL, Matrix.mul_apply, Fin.sum_univ_succ]
      simp_rw [Matrix.diagonal_mul, hU₁_eq, hU₂_eq]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [hh₃_00]
          simp [d, d₀]
        · rw [hh₃_row0 j']
          simp [Fin.succ_ne_zero]
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [hh₃_col0 i']
          simp [Fin.succ_ne_zero]
        · simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero,
            ↓reduceIte, mul_zero, zero_add, Fin.cons_succ, d]
          have hB_ij : B i' j' = (u₁'.val * ((diagonalGL d').val * u₂'.val)) i' j' := by
            have h1 := congrArg (fun M ↦ M i' j') (congrArg Units.val hB_eq)
            simpa [B_gl, Units.val_mul, Matrix.mul_assoc] using h1
          rw [coe_diagonalGL, Matrix.mul_apply] at hB_ij
          simp_rw [Matrix.diagonal_mul] at hB_ij
          exact hB_ij
    let k₁ : GL (Fin (n + 1)) K := PL⁻¹ * L⁻¹ * U₁
    let k₂ : GL (Fin (n + 1)) K := U₂ * (glTranspose R)⁻¹ * (glTranspose PR)⁻¹
    have hk₁_mem : k₁ ∈ Dynamics.glIntSubgroup K (n + 1) :=
      mul_mem (mul_mem (inv_mem hPL_mem) (inv_mem hL_mem)) hU₁_mem
    have hk₂_mem : k₂ ∈ Dynamics.glIntSubgroup K (n + 1) :=
      mul_mem (mul_mem hU₂_mem (inv_mem (glTranspose_mem_glIntSubgroup hR_mem)))
        (inv_mem (glTranspose_mem_glIntSubgroup hPR_mem))
    refine ⟨k₁, k₂, d, hk₁_mem, hk₂_mem, ?_⟩
    have hh_from_h₃ : h = PL⁻¹ * L⁻¹ * h₃ * (glTranspose R)⁻¹ * (glTranspose PR)⁻¹ := by
      dsimp only [h₃, h₂, h₁]
      group
    rw [hh_from_h₃, hh₃_eq]
    dsimp only [k₁, k₂]
    group

/-- **Double-Coset Transpose Symmetry (`mᵀ ∈ K_v m K_v`)**: for every finite place $v$ of $F$ and
every $m \in \mathrm{GL}_n(F_v)$, there exist $u_1, u_2 \in K_v$ such that
$m^{\mathsf{T}} = u_1 m u_2$. -/
theorem exists_hyperspecial_mul_eq_transpose {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (m : GL (Fin n) (v.adicCompletion F)) :
    ∃ u₁ u₂ : localHyperspecialSubgroup F n v,
      glTranspose m = u₁.1 * m * u₂.1 := by
  obtain ⟨k₁, k₂, d, hk₁, hk₂, hm⟩ := exists_cartan_glIntSubgroup m
  have hdiag : glTranspose (diagonalGL d) = diagonalGL d := by
    apply Units.ext
    change (diagonalGL d).val.transpose = (diagonalGL d).val
    rw [coe_diagonalGL, Matrix.diagonal_transpose]
  have hk₁' : k₁ ∈ localHyperspecialSubgroup F n v :=
    (mem_localHyperspecialSubgroup_iff_glInt k₁).mpr hk₁
  have hk₂' : k₂ ∈ localHyperspecialSubgroup F n v :=
    (mem_localHyperspecialSubgroup_iff_glInt k₂).mpr hk₂
  have hk₁T : glTranspose k₁ ∈ localHyperspecialSubgroup F n v :=
    glTranspose_mem_localHyperspecialSubgroup hk₁'
  have hk₂T : glTranspose k₂ ∈ localHyperspecialSubgroup F n v :=
    glTranspose_mem_localHyperspecialSubgroup hk₂'
  refine ⟨⟨glTranspose k₂ * k₁⁻¹, mul_mem hk₂T (inv_mem hk₁')⟩,
    ⟨k₂⁻¹ * glTranspose k₁, mul_mem (inv_mem hk₂') hk₁T⟩, ?_⟩
  have hmT : glTranspose m = glTranspose k₂ * diagonalGL d * glTranspose k₁ := by
    rw [hm, glTranspose_mul, glTranspose_mul, hdiag, mul_assoc]
  change glTranspose m = (glTranspose k₂ * k₁⁻¹) * m * (k₂⁻¹ * glTranspose k₁)
  rw [hmT, hm]
  group

section SphericalDoubleCosetFiniteness

variable {F : Type*} [Field F] [NumberField F]

private def cosetResidueEntry (n : ℕ) {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (r : ℕ)
    (q : localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) :
    Fin n × Fin n → 𝓀[v.adicCompletion F] :=
  fun p ↦
    IsLocalRing.residue 𝒪[v.adicCompletion F]
      ⟨((Quotient.out q).1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) p.1 p.2,
        ((mem_localHyperspecialSubgroup_iff_glInt (Quotient.out q).1).mp
          (Quotient.out q).2).1 p.1 p.2⟩

private lemma coe_inv_diagonalGL {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → Rˣ) :
    ((diagonalGL d)⁻¹ : GL (Fin n) R).val =
      Matrix.diagonal (fun m : Fin n ↦ (((d m)⁻¹ : Rˣ) : R)) := by
  have heq : (diagonalGL d)⁻¹ = diagonalGL (fun m ↦ (d m)⁻¹) :=
    inv_eq_of_mul_eq_one_right (Units.ext (by
      rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal,
        Units.val_one]
      simp))
  rw [heq, coe_diagonalGL]

private lemma valued_finset_sum_le {v : HeightOneSpectrum (𝓞 F)} {ι : Type*} (s : Finset ι)
    (f : ι → v.adicCompletion F) {c : ℤᵐ⁰} (hc : 0 ≤ c)
    (hf : ∀ m ∈ s, Valued.v (f m) ≤ c) :
    Valued.v (∑ m ∈ s, f m) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hc]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (Valuation.map_add Valued.v _ _).trans
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)))

private lemma conj_fundamentalCoweight_mem_of_residue_eq {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (r : ℕ)
    {a b : localHyperspecialSubgroup F n v}
    (hres : ∀ i j : Fin n,
      Valued.v ((b.1.val i j - a.1.val i j : v.adicCompletion F)) ≤ WithZero.exp (-1)) :
    (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (a.1⁻¹ * b.1) *
      fundamentalCoweightDiag (n := n) ϖ r ∈ localHyperspecialSubgroup F n v := by
  have hϖ_val : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hϖ_inv_val : Valued.v ((ϖ⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      WithZero.exp 1 := by
    have hmul : Valued.v (ϖ : v.adicCompletion F) *
        Valued.v ((ϖ⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hϖ_val] at hmul
    have hexp : (WithZero.exp (-1) : ℤᵐ⁰) * WithZero.exp 1 = 1 := by
      rw [← WithZero.exp_add]
      simp
    exact mul_left_cancel₀ WithZero.exp_ne_zero (hmul.trans hexp.symm)
  have ha_int : a.1 ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n :=
    (mem_localHyperspecialSubgroup_iff_glInt a.1).mp a.2
  have hb_int : b.1 ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n :=
    (mem_localHyperspecialSubgroup_iff_glInt b.1).mp b.2
  have hmem_int_iff (x : v.adicCompletion F) : x ∈ 𝒪[v.adicCompletion F] ↔ Valued.v x ≤ 1 := by
    rw [Valuation.mem_integer_iff]
    exact (Valuation.vle_one_iff (ValuativeRel.valuation (v.adicCompletion F))).symm.trans
      (Valuation.vle_one_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰))
  have hconj_int : ∀ (u w : GL (Fin n) (v.adicCompletion F)),
      u ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n →
      w ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n →
      (∀ i j, Valued.v (w.val i j - u.val i j) ≤ WithZero.exp (-1)) →
      ∀ i j, (((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (u⁻¹ * w) *
        fundamentalCoweightDiag (n := n) ϖ r).val i j) ∈ 𝒪[v.adicCompletion F] := by
    intro u w hu hw hdiff i j
    rw [hmem_int_iff]
    let d : Fin n → (v.adicCompletion F)ˣ := fun m ↦ if m.1 < r then ϖ else 1
    have hentry : (((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (u⁻¹ * w) *
          fundamentalCoweightDiag (n := n) ϖ r).val i j) =
        (((d i)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          (u⁻¹ * w).val i j * (d j : v.adicCompletion F) := by
      have hfd : fundamentalCoweightDiag (n := n) ϖ r = diagonalGL d := by
        apply Units.ext
        rw [coe_fundamentalCoweightDiag, coe_diagonalGL]
      rw [hfd, Units.val_mul, Units.val_mul, coe_inv_diagonalGL, coe_diagonalGL,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hentry]
    by_cases hij : i = j
    · subst hij
      have hcancel : (((d i)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          (u⁻¹ * w).val i i * (d i : v.adicCompletion F) = (u⁻¹ * w).val i i := by
        have h1 : (((d i)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            (d i : v.adicCompletion F) = 1 := by
          exact_mod_cast Units.inv_mul (d i)
        linear_combination (u⁻¹ * w).val i i * h1
      rw [hcancel, ← hmem_int_iff]
      exact (mul_mem (inv_mem hu) hw).1 i i
    · have hoff : (u⁻¹ * w).val i j =
          ∑ m : Fin n, (u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m *
            (w.val m j - u.val m j) := by
        have h1 : ∑ m : Fin n, (u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m * u.val m j = 0 := by
          have h := congrArg (fun M ↦ M i j) (Units.inv_mul u)
          rwa [Matrix.mul_apply, Matrix.one_apply_ne hij] at h
        calc
          (u⁻¹ * w).val i j =
              ∑ m : Fin n, (u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m * w.val m j := by
            rw [Units.val_mul, Matrix.mul_apply]
          _ = ∑ m : Fin n, (u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m * w.val m j -
                ∑ m : Fin n, (u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m * u.val m j := by
            rw [h1, sub_zero]
          _ = ∑ m : Fin n, (u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m *
                (w.val m j - u.val m j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            ring
      have hval_off : Valued.v ((u⁻¹ * w).val i j) ≤ WithZero.exp (-1) := by
        rw [hoff]
        refine valued_finset_sum_le Finset.univ _ zero_le fun m _ ↦ ?_
        rw [map_mul]
        have hu_m : Valued.v ((u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m) ≤ 1 :=
          (hmem_int_iff _).mp (hu.2 i m)
        exact (mul_le_mul' hu_m (hdiff m j)).trans (one_mul _).le
      have hd_inv : Valued.v (((d i)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤
          WithZero.exp 1 := by
        dsimp only [d]
        split_ifs
        · exact hϖ_inv_val.le
        · rw [inv_one, Units.val_one, map_one, ← WithZero.exp_zero]
          exact WithZero.exp_le_exp.mpr (by omega)
      have hd_j : Valued.v (d j : v.adicCompletion F) ≤ 1 := by
        dsimp only [d]
        split_ifs
        · rw [hϖ_val, ← WithZero.exp_zero]
          exact WithZero.exp_le_exp.mpr (by omega)
        · rw [Units.val_one, map_one]
      rw [map_mul, map_mul]
      calc
        Valued.v (((d i)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            Valued.v ((u⁻¹ * w).val i j) * Valued.v (d j : v.adicCompletion F)
          ≤ WithZero.exp 1 * WithZero.exp (-1) * 1 :=
            mul_le_mul' (mul_le_mul' hd_inv hval_off) hd_j
        _ = 1 := by
            rw [mul_one, ← WithZero.exp_add]
            simp
  rw [mem_localHyperspecialSubgroup_iff_glInt]
  refine ⟨hconj_int a.1 b.1 ha_int hb_int hres, ?_⟩
  intro i j
  have hinv_eq : (((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (a.1⁻¹ * b.1) *
      fundamentalCoweightDiag (n := n) ϖ r)⁻¹) =
      (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (b.1⁻¹ * a.1) *
        fundamentalCoweightDiag (n := n) ϖ r := by
    group
  rw [hinv_eq]
  refine hconj_int b.1 a.1 hb_int ha_int (fun m l ↦ ?_) i j
  have hneg : a.1.val m l - b.1.val m l = -(b.1.val m l - a.1.val m l) := by
    ring
  rw [hneg, Valuation.map_neg]
  exact hres m l

private lemma cosetResidueEntry_injective (n : ℕ) {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (r : ℕ) :
    Function.Injective (cosetResidueEntry n ϖ r) := by
  intro q₁ q₂ heq
  have hres : ∀ i j : Fin n,
      Valued.v (((Quotient.out q₂).1.val i j - (Quotient.out q₁).1.val i j :
        v.adicCompletion F)) ≤ WithZero.exp (-1) := by
    intro i j
    have hij := congrFun heq (i, j)
    let x₂ : 𝒪[v.adicCompletion F] :=
      ⟨(Quotient.out q₂).1.val i j,
        ((mem_localHyperspecialSubgroup_iff_glInt (Quotient.out q₂).1).mp
          (Quotient.out q₂).2).1 i j⟩
    let x₁ : 𝒪[v.adicCompletion F] :=
      ⟨(Quotient.out q₁).1.val i j,
        ((mem_localHyperspecialSubgroup_iff_glInt (Quotient.out q₁).1).mp
          (Quotient.out q₁).2).1 i j⟩
    have hsub_mem : x₂ - x₁ ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion F] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
      exact sub_eq_zero.mpr hij.symm
    have hpow1 : x₂ - x₁ ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion F] ^ 1 := by
      rwa [pow_one]
    exact (v.mem_maximalIdeal_integer_pow_iff (n := 1)).mp hpow1
  have hmem : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ sphericalDoubleCosetStab F n v ϖ r :=
    (mem_sphericalDoubleCosetStab_iff ϖ r _).mpr
      (conj_fundamentalCoweight_mem_of_residue_eq hϖ r hres)
  have hmk : QuotientGroup.mk (s := sphericalDoubleCosetStab F n v ϖ r) (Quotient.out q₁) =
      QuotientGroup.mk (s := sphericalDoubleCosetStab F n v ϖ r) (Quotient.out q₂) :=
    QuotientGroup.eq.mpr hmem
  exact (Quotient.out_eq q₁).symm.trans (hmk.trans (Quotient.out_eq q₂))

/-- Every spherical double-coset quotient $K_v / H_r(\varpi_v)$ is finite. -/
theorem finite_quotient_sphericalDoubleCosetStab {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (r : ℕ) :
    Finite (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_asIdeal v
  have : Finite 𝓀[v.adicCompletion F] :=
    Finite.of_equiv (𝓞 F ⧸ v.asIdeal) (v.residueFieldEquivAdicCompletion (K := F)).toEquiv
  exact Finite.of_injective (cosetResidueEntry n ϖ r) (cosetResidueEntry_injective n hϖ r)

end SphericalDoubleCosetFiniteness

end CartanAndTranspose

/-! ### 3. All-Rank Local Non-Archimedean Iwasawa Decomposition -/

section LocalIwasawa

/-- The identity matrix is upper-unipotent. -/
theorem isUpperUnipotent_one {n : ℕ} {R : Type*} [Semiring R] :
    (∀ i : Fin n, (1 : Matrix (Fin n) (Fin n) R) i i = 1) ∧
      (∀ i j : Fin n, j < i → (1 : Matrix (Fin n) (Fin n) R) i j = 0) :=
  ⟨fun i ↦ Matrix.one_apply_eq i, fun _ _ hij ↦ Matrix.one_apply_ne (ne_of_gt hij)⟩

/-- Product of two upper-unipotent matrices is upper-unipotent. -/
theorem isUpperUnipotent_mul {n : ℕ} {R : Type*} [Semiring R]
    {M N : Matrix (Fin n) (Fin n) R}
    (hM : (∀ i : Fin n, M i i = 1) ∧ (∀ i j : Fin n, j < i → M i j = 0))
    (hN : (∀ i : Fin n, N i i = 1) ∧ (∀ i j : Fin n, j < i → N i j = 0)) :
    (∀ i : Fin n, (M * N) i i = 1) ∧ (∀ i j : Fin n, j < i → (M * N) i j = 0) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦
    (Matrix.BlockTriangular.mul (fun a b hab ↦ hM.2 a b hab) (fun a b hab ↦ hN.2 a b hab)) hij⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hM.1 i, hN.1 i, one_mul]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hM.2 i k hlt, zero_mul]
    · rw [hN.2 k i hgt, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Right inverse of an upper-unipotent matrix is upper-unipotent. -/
theorem isUpperUnipotent_of_mul_eq_one {n : ℕ} {R : Type*} [Semiring R]
    {M B : Matrix (Fin n) (Fin n) R}
    (hM : (∀ i : Fin n, M i i = 1) ∧ (∀ i j : Fin n, j < i → M i j = 0))
    (hMB : M * B = 1) :
    (∀ i : Fin n, B i i = 1) ∧ (∀ i j : Fin n, j < i → B i j = 0) := by
  have hsub : ∀ (d : ℕ) (i j : Fin n), n - i.1 = d → j < i → B i j = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hd hij
      have hzero : (M * B) i j = 0 := hMB ▸ Matrix.one_apply_ne (ne_of_gt hij)
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at hzero
      · rwa [hM.1 i, one_mul] at hzero
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hM.2 i k hlt, zero_mul]
        · have hk_lt : n - k.1 < d := by
            have : k.1 < n := k.2
            have : i.1 < k.1 := hgt
            omega
          rw [ih (n - k.1) hk_lt k j rfl (lt_trans hij hgt), mul_zero]
      · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  refine ⟨fun i ↦ ?_, fun i j hij ↦ hsub (n - i.1) i j rfl hij⟩
  have hone : (M * B) i i = 1 := by rw [hMB, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hone
  · rwa [hM.1 i, one_mul] at hone
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hM.2 i k hlt, zero_mul]
    · rw [hsub (n - k.1) k i rfl hgt, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Maximal upper-triangular unipotent subgroup $U_n(K) \le \mathrm{GL}_n(K)$. -/
@[expose]
def upperUnipotent (n : ℕ) (K : Type*) [Field K] : Subgroup (GL (Fin n) K) where
  carrier := {g : GL (Fin n) K | (∀ i : Fin n, g.1 i i = 1) ∧ (∀ i j : Fin n, j < i → g.1 i j = 0)}
  one_mem' := isUpperUnipotent_one
  mul_mem' := fun {_ _} ha hb ↦ isUpperUnipotent_mul ha hb
  inv_mem' := fun {a} ha ↦ isUpperUnipotent_of_mul_eq_one ha (Units.mul_inv a)

/-- Every matrix in `upperUnipotent n K` has determinant `1`. -/
@[simp]
theorem det_of_mem_upperUnipotent {n : ℕ} {K : Type*} [Field K] {g : GL (Fin n) K}
    (hg : g ∈ upperUnipotent n K) : g.1.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ hg.2 i j hij)]
  exact Finset.prod_eq_one fun i _ ↦ hg.1 i

/-- Construct an element of $\mathrm{GL}_n(K)$ from an upper-unipotent matrix. -/
@[expose]
def mkUpperUnipotent {n : ℕ} {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K)
    (hdiag : ∀ i : Fin n, M i i = 1) (hsub : ∀ i j : Fin n, j < i → M i j = 0) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero M (by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ hsub i j hij),
      Finset.prod_eq_one fun i _ ↦ hdiag i]
    exact one_ne_zero)

/-- `mkUpperUnipotent` belongs to `upperUnipotent n K`. -/
theorem mkUpperUnipotent_mem {n : ℕ} {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K)
    (hdiag : ∀ i : Fin n, M i i = 1) (hsub : ∀ i j : Fin n, j < i → M i j = 0) :
    mkUpperUnipotent M hdiag hsub ∈ upperUnipotent n K :=
  ⟨hdiag, hsub⟩

variable {F : Type*} [Field F] [NumberField F]

/-- Diagonal coweight matrix in `GL (Fin n) (v.adicCompletion F)` attached to a local unit
`ϖ : (v.adicCompletion F)ˣ` and `lam : Fin n → ℤ`. -/
@[expose]
def localCoweightDiag {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (lam : Fin n → ℤ) : GL (Fin n) (v.adicCompletion F) :=
  diagonalGL (fun i : Fin n ↦ ϖ ^ lam i)

/-- Underlying diagonal matrix of `localCoweightDiag`. -/
@[simp, grind =]
theorem coe_localCoweightDiag {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (lam : Fin n → ℤ) :
    (localCoweightDiag ϖ lam : Matrix (Fin n) (Fin n) (v.adicCompletion F)) =
      Matrix.diagonal (fun i : Fin n ↦ (ϖ : v.adicCompletion F) ^ lam i) := by
  rw [localCoweightDiag, coe_diagonalGL]
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.diagonal_apply]

/-- Inverse of `localCoweightDiag ϖ lam` is `localCoweightDiag ϖ (-lam)`. -/
@[simp, grind =]
theorem localCoweightDiag_inv {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (lam : Fin n → ℤ) :
    (localCoweightDiag ϖ lam)⁻¹ = localCoweightDiag ϖ (-lam) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, coe_localCoweightDiag, coe_localCoweightDiag, Matrix.diagonal_mul_diagonal,
    Units.val_one]
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.neg_apply, _root_.zpow_neg,
      mul_inv_cancel₀ (zpow_ne_zero _ ϖ.ne_zero)]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Determinant of `localCoweightDiag ϖ lam` equals `ϖ ^ (∑ i, lam i)`. -/
theorem det_localCoweightDiag {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (lam : Fin n → ℤ) :
    (localCoweightDiag ϖ lam).val.det = (ϖ : v.adicCompletion F) ^ (∑ i : Fin n, lam i) := by
  rw [coe_localCoweightDiag, Matrix.det_diagonal]
  have hprod : ∀ s : Finset (Fin n),
      ∏ i ∈ s, (ϖ : v.adicCompletion F) ^ lam i = (ϖ : v.adicCompletion F) ^ ∑ i ∈ s, lam i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, ← zpow_add₀ ϖ.ne_zero]
  exact hprod Finset.univ

/-- Every unit of $F_v$ factors as $\varpi^m \cdot u$ with $m \in \mathbb{Z}$ and
$u \in \mathcal{O}_{F_v}^\times$. -/
theorem exists_zpow_mul_unit_of_uniformizer {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (d : (v.adicCompletion F)ˣ) :
    ∃ (m : ℤ) (u : ((v.adicCompletionIntegers F).toSubring)ˣ),
      (d : v.adicCompletion F) = (ϖ : v.adicCompletion F) ^ m * (u.1 : v.adicCompletion F) := by
  let m : ℤ := Multiplicative.toAdd (TauCeti.normalizedValuation (v.adicCompletion F) d)
  let w : (v.adicCompletion F)ˣ := ϖ ^ (-m) * d
  have hw_val : Valued.v (w : v.adicCompletion F) = 1 := by
    have hd_inv : (Valued.v (d : v.adicCompletion F))⁻¹ = WithZero.exp m := by
      rw [← v.normalizedValuationWithZero_adicCompletion, TauCeti.normalizedValuationWithZero_coe]
      rfl
    have hd_val : Valued.v (d : v.adicCompletion F) = WithZero.exp (-m) := by
      have h1 := congrArg Inv.inv hd_inv
      rwa [inv_inv, ← WithZero.exp_neg] at h1
    dsimp only [w]
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, valued_uniformizer_zpow hϖ (-m),
      neg_neg, hd_val, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hw_int : (w : v.adicCompletion F) ∈ (v.adicCompletionIntegers F).toSubring := by
    change (w : v.adicCompletion F) ∈ v.adicCompletionIntegers F
    rw [mem_adicCompletionIntegers]
    exact hw_val.le
  have hwinv_int : ((w⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
      (v.adicCompletionIntegers F).toSubring := by
    change ((w⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F
    rw [mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hw_val, inv_one]
  let u : ((v.adicCompletionIntegers F).toSubring)ˣ :=
    ⟨⟨(w : v.adicCompletion F), hw_int⟩, ⟨((w⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F),
      hwinv_int⟩, Subtype.ext (Units.mul_inv w), Subtype.ext (Units.inv_mul w)⟩
  refine ⟨m, u, ?_⟩
  have hw_eq : ϖ ^ m * w = d := by
    dsimp only [w]
    rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
  simpa [Units.val_mul, Units.val_zpow_eq_zpow_val, u] using congrArg Units.val hw_eq.symm

private lemma subringUnit_mul_inv {v : HeightOneSpectrum (𝓞 F)}
    (u : ((v.adicCompletionIntegers F).toSubring)ˣ) :
    (u.1 : v.adicCompletion F) * ((u⁻¹).1 : v.adicCompletion F) = 1 :=
  congrArg Subtype.val (Units.mul_inv u)

/-- Membership in `IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)` characterized by
divisibility by any uniformizer `ϖ`. -/
theorem mem_maximalIdeal_adicCompletionIntegers_iff {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (x : v.adicCompletionIntegers F) :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ↔
      (ϖ : v.adicCompletion F)⁻¹ * (x : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv]
  constructor
  · intro hnu
    by_cases hx0 : (x : v.adicCompletion F) = 0
    · simp [hx0, zero_mem]
    · obtain ⟨m, u, hfac⟩ := exists_zpow_mul_unit_of_uniformizer hϖ (Units.mk0 x.1 hx0)
      dsimp only [Units.val_mk0] at hfac
      have hu_inv := subringUnit_mul_inv u
      have hm_ge0 : 0 ≤ m := by
        have h1 : (ϖ : v.adicCompletion F) ^ m =
            (x : v.adicCompletion F) * ((u⁻¹).1 : v.adicCompletion F) := by
          linear_combination -hfac * ((u⁻¹).1 : v.adicCompletion F) -
            ((ϖ : v.adicCompletion F) ^ m) * hu_inv
        exact (uniformizer_zpow_mem_integers_iff hϖ m).mp (h1 ▸ mul_mem x.2 (u⁻¹).1.2)
      have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
        rw [hm0, zpow_zero, one_mul] at hfac
        refine hnu ⟨⟨(u⁻¹).1.1, (u⁻¹).1.2⟩, Subtype.ext ?_⟩
        change (x : v.adicCompletion F) * ((u⁻¹).1 : v.adicCompletion F) = 1
        rw [hfac]
        exact hu_inv
      have hrew : (ϖ : v.adicCompletion F)⁻¹ * (x : v.adicCompletion F) =
          (ϖ : v.adicCompletion F) ^ (m - 1) * (u.1 : v.adicCompletion F) := by
        rw [hfac, ← mul_assoc, ← _root_.zpow_neg_one, ← zpow_add₀ ϖ.ne_zero]
        congr 2
        omega
      exact hrew ▸ mul_mem ((uniformizer_zpow_mem_integers_iff hϖ (m - 1)).mpr (by omega)) u.1.2
  · rintro hmem ⟨b, hxb⟩
    have hxb_val : (x : v.adicCompletion F) * (b : v.adicCompletion F) = 1 :=
      congrArg (fun z : v.adicCompletionIntegers F ↦ (z : v.adicCompletion F)) hxb
    have hpinv : (ϖ : v.adicCompletion F) ^ (-1 : ℤ) ∈ v.adicCompletionIntegers F := by
      have hrew : (ϖ : v.adicCompletion F) ^ (-1 : ℤ) =
          ((ϖ : v.adicCompletion F)⁻¹ * (x : v.adicCompletion F)) * (b : v.adicCompletion F) := by
        rw [_root_.zpow_neg_one, mul_assoc, hxb_val, mul_one]
      exact hrew ▸ mul_mem hmem b.2
    have hge := (uniformizer_zpow_mem_integers_iff hϖ (-1)).mp hpinv
    omega

/-- Determinant characterization of `localHyperspecialSubgroup F n v`: integral entries and
unit determinant in `v.adicCompletionIntegers F`. -/
theorem mem_localHyperspecial_iff_entries_and_det {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {g : GL (Fin n) (v.adicCompletion F)} :
    g ∈ localHyperspecialSubgroup F n v ↔
      (∀ i j, g.val i j ∈ v.adicCompletionIntegers F) ∧
        ∃ u : (v.adicCompletionIntegers F)ˣ, (u.1 : v.adicCompletion F) = g.val.det := by
  rw [localHyperspecialSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨k₀, rfl⟩
    refine ⟨fun i j ↦ (k₀.val i j).2, Matrix.GeneralLinearGroup.det k₀, ?_⟩
    change (k₀.val.det : v.adicCompletion F) =
      (RingHom.mapMatrix (v.adicCompletionIntegers F).subtype k₀.val).det
    rw [← RingHom.map_det]
    rfl
  · rintro ⟨hent, u, hu⟩
    let A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) := fun i j ↦ ⟨g.val i j, hent i j⟩
    have hmap : RingHom.mapMatrix (v.adicCompletionIntegers F).subtype A = g.val :=
      Matrix.ext fun _ _ ↦ rfl
    have hdet_eq : A.det = u.1 := Subtype.ext (by
      change (v.adicCompletionIntegers F).subtype A.det = (u.1 : v.adicCompletion F)
      rw [RingHom.map_det, hmap, hu])
    have hisunit : IsUnit A.det := hdet_eq ▸ u.isUnit
    refine ⟨Matrix.GeneralLinearGroup.mk'' A hisunit, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
    change ((Matrix.GeneralLinearGroup.mk'' A hisunit).1 i j : v.adicCompletion F) = g.val i j
    rw [Matrix.GeneralLinearGroup.val_mk'' A hisunit]

/-- An upper-unipotent matrix belongs to `localHyperspecialSubgroup F n v` iff all its entries lie
in `v.adicCompletionIntegers F`. -/
theorem upperUnipotent_mem_localHyperspecial_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (u : upperUnipotent n (v.adicCompletion F)) :
    u.1 ∈ localHyperspecialSubgroup F n v ↔
      ∀ i j : Fin n, u.1.val i j ∈ v.adicCompletionIntegers F := by
  rw [mem_localHyperspecial_iff_entries_and_det]
  exact ⟨fun h ↦ h.1, fun hent ↦ ⟨hent, 1, (det_of_mem_upperUnipotent u.2).symm⟩⟩

private lemma one_add_single_mul_one_add_single {n : ℕ} {R : Type*} [Semiring R]
    {i j : Fin n} (hij : i ≠ j) (x y : R) :
    (1 + Matrix.single i j x) * (1 + Matrix.single i j y) = 1 + Matrix.single i j (x + y) := by
  rw [mul_add, add_mul, add_mul, mul_one, one_mul, mul_one,
    Matrix.single_mul_single_of_ne x i j i hij.symm y, add_zero, add_assoc, ← Matrix.single_add]

private def localTransvection {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {p q : Fin n}
    (hpq : p ≠ q) {x : v.adicCompletion F} (hx : x ∈ v.adicCompletionIntegers F) :
    localHyperspecialSubgroup F n v := by
  let g : GL (Fin n) (v.adicCompletion F) :=
    { val := 1 + Matrix.single p q x
      inv := 1 + Matrix.single p q (-x)
      val_inv := by
        rw [one_add_single_mul_one_add_single hpq, add_neg_cancel, Matrix.single_zero, add_zero]
      inv_val := by
        rw [one_add_single_mul_one_add_single hpq, neg_add_cancel, Matrix.single_zero, add_zero] }
  have hent : ∀ (y : v.adicCompletion F), y ∈ v.adicCompletionIntegers F →
      ∀ i j : Fin n, (1 + Matrix.single p q y) i j ∈ v.adicCompletionIntegers F := by
    intro y hy i j
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    refine add_mem ?_ ?_
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact hy
      · exact zero_mem _
  exact ⟨g, mem_localHyperspecialSubgroup_iff_entries.mpr ⟨hent x hx, hent (-x) (neg_mem hx)⟩⟩

private lemma mul_localTransvection_apply {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {p q : Fin n}
    (hpq : p ≠ q) {x : v.adicCompletion F} (hx : x ∈ v.adicCompletionIntegers F)
    (M : GL (Fin n) (v.adicCompletion F)) (i j : Fin n) :
    (M * (localTransvection hpq hx).1).1 i j = M.1 i j + if j = q then M.1 i p * x else 0 := by
  let A : Matrix (Fin n) (Fin n) (v.adicCompletion F) := M.1
  change (A * (1 + Matrix.single p q x)) i j = A i j + if j = q then A i p * x else 0
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single p]
  · by_cases hjq : j = q
    · subst hjq
      simp
    · rw [ite_eq_right hjq, add_zero, Matrix.single_apply,
        ite_eq_right (fun h ↦ hjq h.2.symm), mul_zero, add_zero]
  · intro b _ hbp
    rw [Matrix.single_apply, ite_eq_right (fun h ↦ hbp h.1.symm), mul_zero]
  · exact fun hp ↦ False.elim (hp (Finset.mem_univ p))

private lemma exists_transvection_kill_entry {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (M : GL (Fin n) (v.adicCompletion F)) {c r : Fin n} (hcr : c < r) :
    ∃ k : localHyperspecialSubgroup F n v, (M * k.1).1 r c = 0 ∧
      (∀ i j : Fin n, r < i → M.1 i c = 0 → M.1 i r = 0 → M.1 i j = 0 → (M * k.1).1 i j = 0) ∧
      (∀ j : Fin n, j.1 < c.1 → M.1 r j = 0 → (M * k.1).1 r j = 0) := by
  have hne : c ≠ r := ne_of_lt hcr
  have h1mem : (1 : v.adicCompletion F) ∈ v.adicCompletionIntegers F := one_mem _
  have hpres_one : ∀ {p q : Fin n} (hpq : p ≠ q) {z : v.adicCompletion F}
      (hz : z ∈ v.adicCompletionIntegers F),
      (p = c ∨ p = r) → c ≤ q → ∀ (N : GL (Fin n) (v.adicCompletion F)),
      (∀ i j : Fin n, r < i → N.1 i c = 0 → N.1 i r = 0 → N.1 i j = 0 →
        (N * (localTransvection hpq hz).1).1 i j = 0) ∧
      (∀ j : Fin n, j.1 < c.1 → N.1 r j = 0 →
        (N * (localTransvection hpq hz).1).1 r j = 0) := by
    intro p q hpq z hz hp hq N
    refine ⟨fun i j _ hNic hNir hNij ↦ ?_, fun j hjc hNrj ↦ ?_⟩
    · rw [mul_localTransvection_apply, hNij, zero_add]
      rcases hp with rfl | rfl
      · simp [hNic]
      · simp [hNir]
    · rw [mul_localTransvection_apply, hNrj, zero_add]
      exact ite_eq_right (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le hjc hq)))
  have hpres_two : ∀ {z : v.adicCompletion F} (hz : z ∈ v.adicCompletionIntegers F),
      let t₁ := localTransvection hne hz
      let t₂ := localTransvection hne.symm (neg_mem h1mem)
      (∀ i j : Fin n, r < i → M.1 i c = 0 → M.1 i r = 0 → M.1 i j = 0 →
        (M * (t₁ * t₂).1).1 i j = 0) ∧
      (∀ j : Fin n, j.1 < c.1 → M.1 r j = 0 → (M * (t₁ * t₂).1).1 r j = 0) := by
    intro z hz
    dsimp only
    let t₁ := localTransvection hne hz
    have hp₁ := hpres_one hne hz (Or.inl rfl) (le_of_lt hcr) M
    have hp₂ := hpres_one hne.symm (neg_mem h1mem) (Or.inr rfl) le_rfl (M * t₁.1)
    refine ⟨fun i j hri hMic hMir hMij ↦ ?_, fun j hjc hMrj ↦ ?_⟩
    · rw [Subgroup.coe_mul, ← mul_assoc]
      exact hp₂.1 i j hri (hp₁.1 i c hri hMic hMir hMic) (hp₁.1 i r hri hMic hMir hMir)
        (hp₁.1 i j hri hMic hMir hMij)
    · rw [Subgroup.coe_mul, ← mul_assoc]
      exact hp₂.2 j hjc (hp₁.2 j hjc hMrj)
  by_cases hx : M.1 r c = 0
  · exact ⟨1, by simpa using hx, fun _ _ _ _ _ h ↦ by simpa using h, fun _ _ h ↦ by simpa using h⟩
  · by_cases hy : M.1 r r = 0
    · refine ⟨localTransvection hne h1mem * localTransvection hne.symm (neg_mem h1mem), ?_,
        (hpres_two h1mem).1, (hpres_two h1mem).2⟩
      rw [Subgroup.coe_mul, ← mul_assoc, mul_localTransvection_apply, ite_eq_left rfl,
        mul_localTransvection_apply, ite_eq_right hne, mul_localTransvection_apply,
        ite_eq_left rfl, hy]
      ring
    · rcases le_total (Valued.v (M.1 r c)) (Valued.v (M.1 r r)) with hle | hle
      · have hq : -(M.1 r c / M.1 r r) ∈ v.adicCompletionIntegers F := by
          refine neg_mem ?_
          rw [mem_adicCompletionIntegers, map_div₀]
          exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))).mpr hle
        refine ⟨localTransvection hne.symm hq, ?_,
          (hpres_one hne.symm hq (Or.inr rfl) le_rfl M).1,
          (hpres_one hne.symm hq (Or.inr rfl) le_rfl M).2⟩
        rw [mul_localTransvection_apply, ite_eq_left rfl]
        linear_combination -(mul_div_cancel₀ (M.1 r c) hy)
      · have hq : 1 - M.1 r r / M.1 r c ∈ v.adicCompletionIntegers F := by
          refine sub_mem h1mem ?_
          rw [mem_adicCompletionIntegers, map_div₀]
          exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))).mpr hle
        refine ⟨localTransvection hne hq * localTransvection hne.symm (neg_mem h1mem), ?_,
          (hpres_two hq).1, (hpres_two hq).2⟩
        rw [Subgroup.coe_mul, ← mul_assoc, mul_localTransvection_apply, ite_eq_left rfl,
          mul_localTransvection_apply, ite_eq_right hne, mul_localTransvection_apply,
          ite_eq_left rfl]
        linear_combination mul_div_cancel₀ (M.1 r r) hx

private lemma clear_row_prefix {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} (r : Fin n) :
    ∀ s : ℕ, s ≤ r.1 → ∀ M : GL (Fin n) (v.adicCompletion F),
      (∀ i j : Fin n, r < i → j < i → M.1 i j = 0) →
      ∃ k : localHyperspecialSubgroup F n v,
        (∀ i j : Fin n, r < i → j < i → (M * k.1).1 i j = 0) ∧
        (∀ j : Fin n, j.1 < s → (M * k.1).1 r j = 0) := by
  intro s
  induction s with
  | zero =>
    exact fun _ _ hlow ↦ ⟨1, by simpa using hlow, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ s ih =>
    intro hsr M hlow
    obtain ⟨k₀, hlow₀, hpre₀⟩ := ih (Nat.le_of_succ_le hsr) M hlow
    let c : Fin n := ⟨s, lt_of_lt_of_le hsr (le_of_lt r.isLt)⟩
    have hcr : c < r := hsr
    obtain ⟨k₁, hrc, hp_low, hp_pre⟩ := exists_transvection_kill_entry (M * k₀.1) hcr
    refine ⟨k₀ * k₁, fun i j hri hji ↦ ?_, fun j hjs ↦ ?_⟩
    · rw [Subgroup.coe_mul, ← mul_assoc]
      exact hp_low i j hri (hlow₀ i c hri (lt_trans hcr hri))
        (hlow₀ i r hri hri) (hlow₀ i j hri hji)
    · rw [Subgroup.coe_mul, ← mul_assoc]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjs with hlt | heq
      · exact hp_pre j hlt (hpre₀ j hlt)
      · rwa [show j = c from Fin.ext heq]

private lemma exists_mul_hyperspecial_upperTriangular {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (g : GL (Fin n) (v.adicCompletion F)) :
    ∃ k : localHyperspecialSubgroup F n v, ∀ i j : Fin n, j < i → (g * k.1).1 i j = 0 := by
  suffices hstep : ∀ m : ℕ, m ≤ n → ∀ M : GL (Fin n) (v.adicCompletion F),
      ∃ k : localHyperspecialSubgroup F n v,
        ∀ i j : Fin n, n - m ≤ i.1 → j < i → (M * k.1).1 i j = 0 by
    obtain ⟨k, hk⟩ := hstep n le_rfl g
    exact ⟨k, fun i j hji ↦ hk i j (by omega) hji⟩
  intro m
  induction m with
  | zero => exact fun _ _ ↦ ⟨1, fun i _ hi _ ↦ absurd hi (not_le_of_gt i.isLt)⟩
  | succ m ih =>
    intro hmn M
    obtain ⟨k₀, hk₀⟩ := ih (Nat.le_of_succ_le hmn) M
    let r : Fin n := ⟨n - (m + 1), by omega⟩
    have hlow : ∀ i j : Fin n, r < i → j < i → (M * k₀.1).1 i j = 0 := by
      intro i j hri hji
      change n - (m + 1) < i.1 at hri
      exact hk₀ i j (by omega) hji
    obtain ⟨k₁, hlow₁, hrow₁⟩ := clear_row_prefix r r.1 le_rfl (M * k₀.1) hlow
    refine ⟨k₀ * k₁, fun i j hi hji ↦ ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc]
    rcases lt_or_eq_of_le (show r.1 ≤ i.1 from hi) with hgt | heq
    · exact hlow₁ i j hgt hji
    · have hir : i = r := Fin.ext heq.symm
      subst hir
      exact hrow₁ j hji

/-- **All-Rank Local Non-Archimedean Iwasawa Decomposition on $\mathrm{GL}_n(F_v)$**: every
$g \in \mathrm{GL}_n(F_v)$ factors as $g = u \cdot \mathrm{diag}(\varpi^\lambda) \cdot k$ with
$u \in U_n(F_v)$, $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$, and $k \in K_v$. -/
theorem exists_local_iwasawa_decomposition {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (g : GL (Fin n) (v.adicCompletion F)) :
    ∃ (u : upperUnipotent n (v.adicCompletion F)) (lam : Fin n → ℤ)
        (k : localHyperspecialSubgroup F n v),
      g = u.1 * localCoweightDiag ϖ lam * k.1 := by
  classical
  obtain ⟨k₁, hk₁⟩ := exists_mul_hyperspecial_upperTriangular g
  let B : GL (Fin n) (v.adicCompletion F) := g * k₁.1
  have hprod_ne : (∏ i : Fin n, B.1 i i) ≠ 0 := by
    rw [← Matrix.det_of_isUpperTriangular (fun i j hij ↦ hk₁ i j hij)]
    exact Matrix.GeneralLinearGroup.det_ne_zero B
  have hdiag_ne : ∀ i : Fin n, B.1 i i ≠ 0 :=
    fun i ↦ (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  let hfac := fun i : Fin n ↦
    exists_zpow_mul_unit_of_uniformizer hϖ (Units.mk0 (B.1 i i) (hdiag_ne i))
  let lam : Fin n → ℤ := fun i ↦ (hfac i).choose
  let d : Fin n → ((v.adicCompletionIntegers F).toSubring)ˣ := fun i ↦ (hfac i).choose_spec.choose
  have hd_spec : ∀ i : Fin n,
      B.1 i i = (ϖ : v.adicCompletion F) ^ lam i * ((d i).1 : v.adicCompletion F) :=
    fun i ↦ (hfac i).choose_spec.choose_spec
  let d_gl : GL (Fin n) (v.adicCompletion F) :=
    { val := Matrix.diagonal fun i ↦ ((d i).1 : v.adicCompletion F)
      inv := Matrix.diagonal fun i ↦ (((d i)⁻¹).1 : v.adicCompletion F)
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        have h1 : (fun i ↦ ((d i).1 : v.adicCompletion F) * (((d i)⁻¹).1 : v.adicCompletion F)) =
            fun _ ↦ 1 := funext fun i ↦ subringUnit_mul_inv (d i)
        rw [h1, Matrix.diagonal_one]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        have h1 : (fun i ↦ (((d i)⁻¹).1 : v.adicCompletion F) * ((d i).1 : v.adicCompletion F)) =
            fun _ ↦ 1 := funext fun i ↦ by rw [mul_comm]; exact subringUnit_mul_inv (d i)
        rw [h1, Matrix.diagonal_one] }
  have hd_mem : d_gl ∈ localHyperspecialSubgroup F n v := by
    refine mem_localHyperspecialSubgroup_iff_entries.mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change Matrix.diagonal (fun m ↦ ((d m).1 : v.adicCompletion F)) i j ∈ _
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq]; exact (d i).1.2
      · rw [Matrix.diagonal_apply_ne _ hij]; exact zero_mem _
    · change Matrix.diagonal (fun m ↦ (((d m)⁻¹).1 : v.adicCompletion F)) i j ∈ _
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq]; exact ((d i)⁻¹).1.2
      · rw [Matrix.diagonal_apply_ne _ hij]; exact zero_mem _
  let k₂ : localHyperspecialSubgroup F n v := ⟨d_gl, hd_mem⟩
  let a : GL (Fin n) (v.adicCompletion F) := localCoweightDiag ϖ lam
  let u_gl : GL (Fin n) (v.adicCompletion F) := B * k₂.1⁻¹ * a⁻¹
  have hu_mem : u_gl ∈ upperUnipotent n (v.adicCompletion F) := by
    have hu_val : u_gl.1 = B.1 * Matrix.diagonal (fun i ↦ (((d i)⁻¹).1 : v.adicCompletion F)) *
        Matrix.diagonal (fun i ↦ (ϖ : v.adicCompletion F) ^ (-lam i)) := by
      dsimp only [u_gl, k₂, d_gl, a]
      rw [Units.val_mul, Units.val_mul, localCoweightDiag_inv, coe_localCoweightDiag]
      rfl
    refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
    · rw [hu_val, Matrix.mul_diagonal, Matrix.mul_diagonal, hd_spec i]
      have hd_inv : ((d i).1 : v.adicCompletion F) * (((d i)⁻¹).1 : v.adicCompletion F) = 1 :=
        subringUnit_mul_inv (d i)
      have hϖ_inv : (ϖ : v.adicCompletion F) ^ lam i * (ϖ : v.adicCompletion F) ^ (-lam i) = 1 := by
        rw [← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero]
      linear_combination ((ϖ : v.adicCompletion F) ^ lam i *
        (ϖ : v.adicCompletion F) ^ (-lam i)) * hd_inv + hϖ_inv
    · rw [hu_val, Matrix.mul_diagonal, Matrix.mul_diagonal, hk₁ i j hji, zero_mul, zero_mul]
  refine ⟨⟨u_gl, hu_mem⟩, lam, k₂ * k₁⁻¹, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  dsimp only [u_gl, B, a]
  group

/-- Conjugating an upper-unitriangular matrix by `localCoweightDiag ϖ μ` preserves
`upperUnipotent`. -/
theorem localCoweightDiag_conj_mem_upperUnipotent {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (μ : Fin n → ℤ) (w : upperUnipotent n (v.adicCompletion F)) :
    localCoweightDiag ϖ (-μ) * w.1 * localCoweightDiag ϖ μ ∈
      upperUnipotent n (v.adicCompletion F) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Units.val_mul, Units.val_mul, coe_localCoweightDiag, coe_localCoweightDiag,
      Matrix.mul_diagonal, Matrix.diagonal_mul, w.2.1 i, mul_one, ← zpow_add₀ ϖ.ne_zero]
    simp only [Pi.neg_apply, neg_add_cancel, zpow_zero]
  · rw [Units.val_mul, Units.val_mul, coe_localCoweightDiag, coe_localCoweightDiag,
      Matrix.mul_diagonal, Matrix.diagonal_mul, w.2.2 i j hij, mul_zero, zero_mul]

end LocalIwasawa

end PaperLib.NumberTheory.Automorphic.SphericalSatake
