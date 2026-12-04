module

public import PaperLib.FieldTheory.FunctionField.BasepointFreePencil
public import Mathlib.FieldTheory.Perfect

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Differential.LocalNonvanishing
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Zeros

/-!
# Mumford's Surjectivity Theorem for Linear Series on Algebraic Curves

We prove **Mumford's surjectivity theorem** for complete linear systems on algebraic function
fields `F / k`: whenever `k` is a perfect field with `IsIntegrallyClosedIn k F` and
`A, B : Divisor k F` satisfy `2 * (genus k F : ℤ) ≤ A.degree` and
`2 * (genus k F : ℤ) + 1 ≤ B.degree`, the $k$-linear multiplication map
`TauCeti.Divisor.riemannRochMulLinearMap A B : L(A) ⊗[k] L(B) →ₗ[k] L(A + B)` is surjective.

## Main declarations

* `TauCeti.Divisor.surjective_riemannRochMulLinearMap_of_isAlgClosed`: Mumford's surjectivity
  theorem over an algebraically closed base field.
* `TauCeti.Divisor.surjective_riemannRochMulLinearMap`: Mumford's surjectivity theorem over any
  perfect exact constant field, proved by constant-field extension to `AlgebraicClosure`.
* `TauCeti.Divisor.nontrivial_surjective_riemannRochMulLinearMap_ratFunc`: concrete `[Nontrivial]`
  witness on `RatFunc ℚ`.
-/

public section

noncomputable section

open scoped IntermediateField TensorProduct

open TauCeti.AlgebraicGeometry

namespace TauCeti.Divisor

private lemma coeff_finset_sum_ofPoint
    {k F : Type*} [Field k] [Field F] [Algebra k F] [DecidableEq (Place k F)]
    (S : Finset (Place k F)) (P : Place k F) :
    (∑ Q ∈ S, WeilDivisor.ofPoint Q).coeff P = if P ∈ S then 1 else 0 := by
  have hsum : (∑ Q ∈ S, WeilDivisor.ofPoint Q).coeff P =
      ∑ Q ∈ S, (WeilDivisor.ofPoint Q).coeff P := by
    rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
    rfl
  rw [hsum]
  split_ifs with hP
  · rw [Finset.sum_eq_single P (fun Q _ hQP ↦ WeilDivisor.coeff_ofPoint_of_ne hQP.symm)
      (fun h ↦ absurd hP h), WeilDivisor.coeff_ofPoint_self]
  · exact Finset.sum_eq_zero fun Q hQ ↦
      WeilDivisor.coeff_ofPoint_of_ne (fun (h : P = Q) ↦ hP (h ▸ hQ))

section PeelingReduction

private lemma peelLeft_surjective
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {A B : Divisor k F} (P : Place k F) (hPdeg : P.degree = 1)
    (hA : 2 * (genus k F : ℤ) ≤ A.degree) (hB : 2 * (genus k F : ℤ) ≤ B.degree)
    (hsurj : Function.Surjective (riemannRochMulLinearMap (A - WeilDivisor.ofPoint P) B)) :
    Function.Surjective (riemannRochMulLinearMap A B) := by
  let _ := finiteDimensional_riemannRochSpace hF (A + B)
  rw [← LinearMap.range_eq_top]
  have hsub_le : (riemannRochSpace (A + B - WeilDivisor.ofPoint P)).submoduleOf
      (riemannRochSpace (A + B)) ≤ LinearMap.range (riemannRochMulLinearMap A B) := by
    rintro ⟨h, hh⟩ hh_sub
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hh_sub
    have hh' : h ∈ riemannRochSpace ((A - WeilDivisor.ofPoint P) + B) := by
      rwa [sub_add_eq_add_sub]
    obtain ⟨z, hz⟩ := hsurj ⟨h, hh'⟩
    let inclA : riemannRochSpace (A - WeilDivisor.ofPoint P) →ₗ[k] riemannRochSpace A :=
      Submodule.inclusion (riemannRochSpace_mono (sub_le_self A (WeilDivisor.ofPoint_nonneg P)))
    have hsub_eq :
        ∀ w : riemannRochSpace (A - WeilDivisor.ofPoint P) ⊗[k] riemannRochSpace B,
          (riemannRochMulLinearMap (A - WeilDivisor.ofPoint P) B w : F) =
          (riemannRochMulLinearMap A B (LinearMap.rTensor (riemannRochSpace B) inclA w) : F) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul f g => simp [inclA]
      | add x y hx hy =>
        simp only [map_add, Submodule.coe_add] at hx hy ⊢
        rw [hx, hy]
    refine ⟨LinearMap.rTensor (riemannRochSpace B) inclA z, ?_⟩
    ext
    calc
      (riemannRochMulLinearMap A B (LinearMap.rTensor (riemannRochSpace B) inclA z) : F)
          = (riemannRochMulLinearMap (A - WeilDivisor.ofPoint P) B z : F) := (hsub_eq z).symm
      _ = h := congrArg Subtype.val hz
  have hA_bpf : ¬ A.IsBasepoint P :=
    isBasepointFree_iff.mp (isBasepointFree_of_two_mul_genus_le_degree hF hex hA) P
  have hB_bpf : ¬ B.IsBasepoint P :=
    isBasepointFree_iff.mp (isBasepointFree_of_two_mul_genus_le_degree hF hex hB) P
  obtain ⟨f, hfA, hf0, hford⟩ := not_isBasepoint_iff_exists_ord_eq_neg_coeff.mp hA_bpf
  obtain ⟨g, hgB, hg0, hgord⟩ := not_isBasepoint_iff_exists_ord_eq_neg_coeff.mp hB_bpf
  let fg := riemannRochMulLinearMap A B ((⟨f, hfA⟩ : riemannRochSpace A) ⊗ₜ[k]
    (⟨g, hgB⟩ : riemannRochSpace B))
  have hfg_not : fg ∉ (riemannRochSpace (A + B - WeilDivisor.ofPoint P)).submoduleOf
      (riemannRochSpace (A + B)) := by
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
    intro hmem
    have hord := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hf0 hg0)).mp hmem P
    have hmul : P.ord (fg : F) = -(A + B).coeff P := by
      change P.ord (f * g) = -(A + B).coeff P
      rw [P.ord_mul hf0 hg0, hford, hgord, WeilDivisor.coeff_add]
      omega
    change -(A + B - WeilDivisor.ofPoint P).coeff P ≤ P.ord (fg : F) at hord
    rw [hmul, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hord
    omega
  have hlt : (riemannRochSpace (A + B - WeilDivisor.ofPoint P)).submoduleOf
      (riemannRochSpace (A + B)) < LinearMap.range (riemannRochMulLinearMap A B) :=
    lt_of_le_of_ne hsub_le fun heq ↦
      hfg_not (heq ▸ LinearMap.mem_range_self _
        ((⟨f, hfA⟩ : riemannRochSpace A) ⊗ₜ[k] (⟨g, hgB⟩ : riemannRochSpace B)))
  have hdim_sub : ((A + B - WeilDivisor.ofPoint P).dim : ℤ) = (A + B).dim - 1 := by
    have h1 := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := A + B) (by rw [degree_add]; omega)
    have h2 := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := A + B - WeilDivisor.ofPoint P)
      (by rw [degree_sub, degree_add, degree_ofPoint, hPdeg]; omega)
    rw [degree_sub, degree_ofPoint, hPdeg] at h2
    omega
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_sub : Module.finrank k ((riemannRochSpace (A + B - WeilDivisor.ofPoint P)).submoduleOf
      (riemannRochSpace (A + B))) = (A + B - WeilDivisor.ofPoint P).dim :=
    (Submodule.submoduleOfEquivOfLe (riemannRochSpace_mono
      (sub_le_self _ (WeilDivisor.ofPoint_nonneg P)))).finrank_eq.trans (Divisor.dim_def _).symm
  have hfin_top : Module.finrank k (riemannRochSpace (A + B)) = (A + B).dim :=
    (Divisor.dim_def _).symm
  have hle_top : Module.finrank k (LinearMap.range (riemannRochMulLinearMap A B)) ≤
      Module.finrank k (riemannRochSpace (A + B)) := Submodule.finrank_le _
  exact Submodule.eq_top_of_finrank_eq (by omega)

private lemma peelRight_surjective
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {A B : Divisor k F} (P : Place k F) (hPdeg : P.degree = 1)
    (hA : 2 * (genus k F : ℤ) ≤ A.degree) (hB : 2 * (genus k F : ℤ) ≤ B.degree)
    (hsurj : Function.Surjective (riemannRochMulLinearMap A (B - WeilDivisor.ofPoint P))) :
    Function.Surjective (riemannRochMulLinearMap A B) := by
  have hsymm : Function.Surjective (riemannRochMulLinearMap (B - WeilDivisor.ofPoint P) A) := by
    intro x
    have hx' : (x : F) ∈ riemannRochSpace (A + (B - WeilDivisor.ofPoint P)) := by
      rw [add_comm]
      exact x.2
    obtain ⟨z, hz⟩ := hsurj ⟨x, hx'⟩
    refine ⟨TensorProduct.comm k _ _ z, ?_⟩
    ext
    have hcomm : ∀ w : riemannRochSpace A ⊗[k] riemannRochSpace (B - WeilDivisor.ofPoint P),
        (riemannRochMulLinearMap (B - WeilDivisor.ofPoint P) A
          (TensorProduct.comm k _ _ w) : F) = (riemannRochMulLinearMap A _ w : F) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul f g => simp [mul_comm]
      | add u v hu hv =>
        simp only [map_add, Submodule.coe_add] at hu hv ⊢
        rw [hu, hv]
    rw [hcomm, congrArg Subtype.val hz]
  have hBA := peelLeft_surjective hF hex P hPdeg hB hA hsymm
  intro x
  have hx' : (x : F) ∈ riemannRochSpace (B + A) := by rw [add_comm]; exact x.2
  obtain ⟨z, hz⟩ := hBA ⟨x, hx'⟩
  refine ⟨TensorProduct.comm k _ _ z, ?_⟩
  ext
  have hcomm : ∀ w : riemannRochSpace B ⊗[k] riemannRochSpace A,
      (riemannRochMulLinearMap A B (TensorProduct.comm k _ _ w) : F) =
        (riemannRochMulLinearMap B A w : F) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul g f => simp [mul_comm]
    | add u v hu hv =>
      simp only [map_add, Submodule.coe_add] at hu hv ⊢
      rw [hu, hv]
  rw [hcomm, congrArg Subtype.val hz]

private lemma surjective_riemannRochMulLinearMap_of_base
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hBase : ∀ A B : Divisor k F,
      A.degree = 2 * (genus k F : ℤ) → B.degree = 2 * (genus k F : ℤ) + 1 →
        Function.Surjective (riemannRochMulLinearMap A B)) :
    ∀ A B : Divisor k F,
      2 * (genus k F : ℤ) ≤ A.degree → 2 * (genus k F : ℤ) + 1 ≤ B.degree →
        Function.Surjective (riemannRochMulLinearMap A B) := by
  intro A B hA hB
  obtain ⟨P⟩ := Place.nonempty hF
  have hPdeg : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hind : ∀ n : ℕ, ∀ A B : Divisor k F,
      2 * (genus k F : ℤ) ≤ A.degree → 2 * (genus k F : ℤ) + 1 ≤ B.degree →
      (A.degree - 2 * (genus k F : ℤ)).toNat +
        (B.degree - (2 * (genus k F : ℤ) + 1)).toNat = n →
      Function.Surjective (riemannRochMulLinearMap A B) := by
    intro n
    induction n with
    | zero =>
      intro A B hA hB hn
      exact hBase A B (by omega) (by omega)
    | succ n ih =>
      intro A B hA hB hn
      by_cases hAeq : A.degree = 2 * (genus k F : ℤ)
      · have hBlt : 2 * (genus k F : ℤ) + 1 < B.degree := by omega
        refine peelRight_surjective hF hex P hPdeg hA (by omega)
          (ih A (B - WeilDivisor.ofPoint P) hA ?_ ?_)
        · rw [degree_sub, degree_ofPoint, hPdeg]; omega
        · rw [degree_sub, degree_ofPoint, hPdeg, hAeq]; omega
      · have hAlt : 2 * (genus k F : ℤ) < A.degree := by omega
        refine peelLeft_surjective hF hex P hPdeg hA (by omega)
          (ih (A - WeilDivisor.ofPoint P) B ?_ hB ?_)
        · rw [degree_sub, degree_ofPoint, hPdeg]; omega
        · rw [degree_sub, degree_ofPoint, hPdeg]; omega
  exact hind _ A B hA hB rfl

private lemma surjective_riemannRochMulLinearMap_genus_zero
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : genus k F = 0) {A B : Divisor k F} (hA : A.degree = 0) :
    Function.Surjective (riemannRochMulLinearMap A B) := by
  have hAdim := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := A) (by omega)
  rw [hA, hg] at hAdim
  have hAne : riemannRochSpace A ≠ ⊥ := (one_le_dim_iff_riemannRochSpace_ne_bot hF A).mp (by omega)
  obtain ⟨s₀, hs₀A, hs₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAne
  have hE0 : 0 ≤ principal hF (Units.mk0 s₀ hs₀0) + A := by
    rw [WeilDivisor.le_iff]
    intro P
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
    have := (mem_riemannRochSpace_iff_neg_le_ord hs₀0).mp hs₀A P
    omega
  have hEdeg : (principal hF (Units.mk0 s₀ hs₀0) + A).degree = 0 := by
    rw [degree_add, degree_principal, hA, zero_add]
  have hEzero : principal hF (Units.mk0 s₀ hs₀0) + A = 0 :=
    (degree_eq_zero_iff hF hE0).mp hEdeg
  intro ⟨h, hh⟩
  have hinv_mem : s₀⁻¹ * h ∈ riemannRochSpace B := by
    by_cases hh0 : h = 0
    · simp [hh0]
    · rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero (inv_ne_zero hs₀0) hh0)]
      intro P
      have hP := congrArg (fun D : Divisor k F ↦ D.coeff P) hEzero
      rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0, WeilDivisor.coeff_zero] at hP
      have hordh := (mem_riemannRochSpace_iff_neg_le_ord hh0).mp hh P
      rw [WeilDivisor.coeff_add] at hordh
      rw [P.ord_mul (inv_ne_zero hs₀0) hh0, P.ord_inv]
      omega
  refine ⟨⟨s₀, hs₀A⟩ ⊗ₜ[k] ⟨s₀⁻¹ * h, hinv_mem⟩, ?_⟩
  ext
  simp [mul_inv_cancel_left₀ hs₀0]

end PeelingReduction

section AlgClosedProof

private lemma surjective_riemannRochMulLinearMap_genus_one
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg1 : genus k F = 1) {A B : Divisor k F}
    (hAdeg : A.degree = 2 * (genus k F : ℤ))
    (hBdeg : B.degree = 2 * (genus k F : ℤ) + 1) :
    Function.Surjective (riemannRochMulLinearMap A B) := by
  obtain ⟨s₀, s₁, hs₀, hs₁, S₀, hdisj, _, _⟩ :=
    exists_squarefree_pencil_of_isAlgClosed hF hex (by omega) hAdeg
  let _ := finiteDimensional_riemannRochSpace hF (A + B)
  rw [← LinearMap.range_eq_top]
  have hfin_pencil := finrank_range_pencilPairMulMap hF (B := B) hs₀ hs₁ hdisj
  have hdimBA := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := B - A) (by rw [degree_sub, hAdeg, hBdeg, hg1]; omega)
  have hdimB := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := B) (by rw [hBdeg, hg1]; omega)
  have hdimAB := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := A + B) (by rw [degree_add, hAdeg, hBdeg, hg1]; omega)
  rw [degree_sub, hAdeg, hBdeg, hg1] at hdimBA
  rw [hBdeg, hg1] at hdimB
  rw [degree_add, hAdeg, hBdeg, hg1] at hdimAB
  have hle := Submodule.finrank_mono (range_pencilPairMulMap_le_range_riemannRochMulLinearMap
    A B s₀ s₁)
  have hfinAB : Module.finrank k (riemannRochSpace (A + B)) = (A + B).dim :=
    (Divisor.dim_def _).symm
  have htop : Module.finrank k (LinearMap.range (riemannRochMulLinearMap A B)) =
      Module.finrank k (riemannRochSpace (A + B)) := by
    have hle' : Module.finrank k (LinearMap.range (riemannRochMulLinearMap A B)) ≤
        Module.finrank k (riemannRochSpace (A + B)) := Submodule.finrank_le _
    omega
  exact Submodule.eq_top_of_finrank_eq htop

private lemma ord_facts_of_squarefree_pencil
    {k F : Type*} [Field k] [Field F] [Algebra k F] [DecidableEq (Place k F)]
    (hF : IsFunctionField k F) {A : Divisor k F}
    {s₀ s₁ : riemannRochSpace A} {hs₀ : (s₀ : F) ≠ 0} {hs₁ : (s₁ : F) ≠ 0}
    {S₀ : Finset (Place k F)}
    (hdisj : (principal hF (Units.mk0 _ hs₀) + A) ⊓
      (principal hF (Units.mk0 _ hs₁) + A) = 0)
    (hD₀_eq : principal hF (Units.mk0 _ hs₀) + A = ∑ P ∈ S₀, WeilDivisor.ofPoint P) :
    (∀ P : Place k F,
      (principal hF (Units.mk0 _ hs₀) + A).coeff P = if P ∈ S₀ then 1 else 0) ∧
    (∀ {P : Place k F}, P ∈ S₀ → P.ord (s₀ : F) = 1 - A.coeff P) ∧
    (∀ {P : Place k F}, P ∉ S₀ → P.ord (s₀ : F) = -A.coeff P) ∧
    (∀ {P : Place k F}, P ∈ S₀ → P.ord (s₁ : F) = -A.coeff P) := by
  have hD₀_mem : ∀ P : Place k F,
      (principal hF (Units.mk0 _ hs₀) + A).coeff P = if P ∈ S₀ then 1 else 0 := fun P ↦ by
    rw [hD₀_eq]
    exact coeff_finset_sum_ofPoint S₀ P
  have hs₀_in : ∀ {P : Place k F}, P ∈ S₀ → P.ord (s₀ : F) = 1 - A.coeff P := fun {P} hP ↦ by
    have h := hD₀_mem P
    simp only [hP, ↓reduceIte] at h
    rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at h
    omega
  have hs₀_out : ∀ {P : Place k F}, P ∉ S₀ → P.ord (s₀ : F) = -A.coeff P := fun {P} hP ↦ by
    have h := hD₀_mem P
    simp only [hP, ↓reduceIte] at h
    rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at h
    omega
  have hs₁_in : ∀ {P : Place k F}, P ∈ S₀ → P.ord (s₁ : F) = -A.coeff P := fun {P} hP ↦ by
    have hD₁_nonneg : 0 ≤ (principal hF (Units.mk0 _ hs₁) + A).coeff P := by
      rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
      have := (mem_riemannRochSpace_iff_neg_le_ord hs₁).mp s₁.2 P
      omega
    have hD₀_pos : (principal hF (Units.mk0 _ hs₀) + A).coeff P = 1 := by
      rw [hD₀_mem P]
      simp only [hP, ↓reduceIte]
    have hinf := congrArg (fun D : Divisor k F ↦ D.coeff P) hdisj
    rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_zero, hD₀_pos, min_eq_iff] at hinf
    have hD₁_zero : (principal hF (Units.mk0 _ hs₁) + A).coeff P = 0 := by
      rcases hinf with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at hD₁_zero
    omega
  exact ⟨hD₀_mem, hs₀_in, hs₀_out, hs₁_in⟩

private def pencilRepLinearMap
    {k F : Type*} [Field k] [Field F] [Algebra k F] [DecidableEq (Place k F)]
    (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A) (S₀ : Finset (Place k F)) :
    riemannRochSpace (A + B) →ₗ[k] ↥(repartitionSpace k F) :=
  let repFun : F → Place k F → F := fun h P ↦ if P ∈ S₀ then h / ((s₀ : F) * (s₁ : F)) else 0
  have hrep_mem : ∀ h : F, repFun h ∈ repartitionSpace k F := fun h ↦
    mem_repartitionSpace_iff_finite.mpr (S₀.finite_toSet.subset fun P hP ↦ by
      by_contra hnot
      simp only [Finset.mem_coe] at hnot
      exact hP (by simp [repFun, hnot]))
  { toFun h := ⟨repFun h.1, hrep_mem h.1⟩
    map_add' h₁ h₂ := Subtype.ext <| funext fun P ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, repFun]
      split_ifs <;> simp [add_div]
    map_smul' c h := Subtype.ext <| funext fun P ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, repFun]
      split_ifs <;> simp [Algebra.smul_def, mul_div_assoc] }

private lemma ker_pencilPhi_le_range_pencilPairMulMap
    {k F : Type*} [Field k] [Field F] [Algebra k F] [DecidableEq (Place k F)]
    {A B : Divisor k F} {s₀ s₁ : riemannRochSpace A}
    (hs₀ : (s₀ : F) ≠ 0) (hs₁ : (s₁ : F) ≠ 0) (S₀ : Finset (Place k F))
    (hs₀_in : ∀ {P : Place k F}, P ∈ S₀ → P.ord (s₀ : F) = 1 - A.coeff P)
    (hs₀_out : ∀ {P : Place k F}, P ∉ S₀ → P.ord (s₀ : F) = -A.coeff P)
    (hs₁_in : ∀ {P : Place k F}, P ∈ S₀ → P.ord (s₁ : F) = -A.coeff P) :
    let M := submoduleOfAdeleFiltrationSupDiagonalRepartitions (B - A : Divisor k F)
    let Φ := M.mkQ.comp (pencilRepLinearMap A B s₀ s₁ S₀)
    LinearMap.ker Φ ≤ LinearMap.range (pencilPairMulMap A B s₀ s₁) := by
  intro M Φ h hh
  rw [LinearMap.mem_ker] at hh
  change M.mkQ (pencilRepLinearMap A B s₀ s₁ S₀ h) = 0 at hh
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh
  obtain ⟨a, ha, y, hy, hay⟩ :=
    Submodule.mem_sup.mp (mem_submoduleOfAdeleFiltrationSupDiagonalRepartitions_iff.mp hh)
  obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp hy
  have hfa : ∀ P : Place k F,
      (if P ∈ S₀ then (h : F) / ((s₀ : F) * (s₁ : F)) else 0) = a P + f := fun P ↦
    (congrFun hay P).symm
  have hg₁_mem : f * (s₀ : F) ∈ riemannRochSpace B := by
    rw [mem_riemannRochSpace_iff]
    intro P
    by_cases hP : P ∈ S₀
    · have hs₀1 : P.valuation (s₀ : F) = WithZero.exp (A.coeff P - 1) := by
        rw [P.valuation_eq_exp_neg_ord hs₀, hs₀_in hP]
        congr 1; omega
      have hs₁0v : P.valuation (s₁ : F) = WithZero.exp (A.coeff P) := by
        rw [P.valuation_eq_exp_neg_ord hs₁, hs₁_in hP, neg_neg]
      have hhP := mem_riemannRochSpace_iff.mp h.2 P
      rw [WeilDivisor.coeff_add] at hhP
      have hrep_val : P.valuation ((h : F) / ((s₀ : F) * (s₁ : F))) ≤
          WithZero.exp ((B - A).coeff P + 1) := by
        rw [map_div₀, map_mul, hs₀1, hs₁0v]
        have hden : WithZero.exp (A.coeff P - 1) * WithZero.exp (A.coeff P) =
            WithZero.exp (2 * A.coeff P - 1) := by
          rw [← WithZero.exp_add]; congr 1; omega
        rw [hden, WeilDivisor.coeff_sub]
        refine div_le_of_le_mul₀ zero_le zero_le ?_
        refine hhP.trans (le_of_eq ?_)
        rw [← WithZero.exp_add]; congr 1; omega
      have haP : P.valuation (a P) ≤ WithZero.exp ((B - A).coeff P + 1) :=
        (mem_adeleFiltration_iff.mp ha P).trans (WithZero.exp_le_exp.mpr (by omega))
      have hf_val : P.valuation f ≤ WithZero.exp ((B - A).coeff P + 1) := by
        have hfeq : f = (h : F) / ((s₀ : F) * (s₁ : F)) - a P := by
          have := hfa P
          simp only [hP, ↓reduceIte] at this
          exact eq_sub_of_add_eq' this.symm
        rw [hfeq]
        exact (P.valuation.map_sub _ _).trans (max_le hrep_val haP)
      rw [map_mul, hs₀1]
      refine (mul_le_mul' hf_val le_rfl).trans (le_of_eq ?_)
      rw [← WithZero.exp_add, WeilDivisor.coeff_sub]
      congr 1; omega
    · have haP := mem_adeleFiltration_iff.mp ha P
      have hfaP := hfa P
      simp only [hP, ↓reduceIte] at hfaP
      have hf_eq : f = -a P := eq_neg_of_add_eq_zero_right hfaP.symm
      have hf_val : P.valuation f ≤ WithZero.exp ((B - A).coeff P) := by
        rw [hf_eq, P.valuation.map_neg]; exact haP
      have hs₀0v : P.valuation (s₀ : F) = WithZero.exp (A.coeff P) := by
        rw [P.valuation_eq_exp_neg_ord hs₀, hs₀_out hP, neg_neg]
      rw [map_mul, hs₀0v]
      refine (mul_le_mul' hf_val le_rfl).trans (le_of_eq ?_)
      rw [← WithZero.exp_add, WeilDivisor.coeff_sub]
      congr 1; omega
  have hg₀_mem : (h : F) / (s₀ : F) - f * (s₁ : F) ∈ riemannRochSpace B := by
    rw [mem_riemannRochSpace_iff]
    intro P
    by_cases hP : P ∈ S₀
    · have heq : (h : F) / (s₀ : F) - f * (s₁ : F) = (s₁ : F) * a P := by
        have hfaP := hfa P
        simp only [hP, ↓reduceIte] at hfaP
        have h2 : a P = (h : F) / ((s₀ : F) * (s₁ : F)) - f := eq_sub_of_add_eq hfaP.symm
        rw [h2, mul_sub]
        field_simp [hs₀, hs₁]
      rw [heq, map_mul]
      have hs₁_val := mem_riemannRochSpace_iff.mp s₁.2 P
      have haP := mem_adeleFiltration_iff.mp ha P
      refine (mul_le_mul' hs₁_val haP).trans (le_of_eq ?_)
      rw [← WithZero.exp_add, WeilDivisor.coeff_sub]
      congr 1; omega
    · have hs₀0v : P.valuation (s₀ : F) = WithZero.exp (A.coeff P) := by
        rw [P.valuation_eq_exp_neg_ord hs₀, hs₀_out hP, neg_neg]
      have hhP := mem_riemannRochSpace_iff.mp h.2 P
      rw [WeilDivisor.coeff_add] at hhP
      have h1 : P.valuation ((h : F) / (s₀ : F)) ≤ WithZero.exp (B.coeff P) := by
        rw [map_div₀, hs₀0v]
        refine div_le_of_le_mul₀ zero_le zero_le ?_
        refine hhP.trans (le_of_eq ?_)
        rw [← WithZero.exp_add]; congr 1; omega
      have hfaP := hfa P
      simp only [hP, ↓reduceIte] at hfaP
      have hf_val : P.valuation f ≤ WithZero.exp ((B - A).coeff P) := by
        rw [show f = -a P from eq_neg_of_add_eq_zero_right hfaP.symm, P.valuation.map_neg]
        exact mem_adeleFiltration_iff.mp ha P
      have hs₁_val := mem_riemannRochSpace_iff.mp s₁.2 P
      have h2 : P.valuation (f * (s₁ : F)) ≤ WithZero.exp (B.coeff P) := by
        rw [map_mul]
        refine (mul_le_mul' hf_val hs₁_val).trans (le_of_eq ?_)
        rw [← WithZero.exp_add, WeilDivisor.coeff_sub]
        congr 1; omega
      exact (P.valuation.map_sub _ _).trans (max_le h1 h2)
  refine ⟨(1, 0) ⊗ₜ[k] ⟨_, hg₀_mem⟩ + (0, 1) ⊗ₜ[k] ⟨_, hg₁_mem⟩, Subtype.ext ?_⟩
  simp only [map_add, Submodule.coe_add, pencilPairMulMap_tmul, map_one, one_mul, map_zero,
    zero_mul, add_zero, zero_add]
  field_simp [hs₀]
  ring

private lemma psiA_div_mem_integers
    {k F : Type*} [Field k] [Field F] [Algebra k F] {A : Divisor k F}
    {s₁ : riemannRochSpace A} (hs₁ : (s₁ : F) ≠ 0) {Z : Finset (Place k F)}
    (hs₁_in : ∀ {P : Place k F}, P ∈ Z → P.ord (s₁ : F) = -A.coeff P)
    (f : riemannRochSpace A) (P : ↥Z) :
    (f : F) / (s₁ : F) ∈ P.1.integers := by
  rw [Place.mem_integers_iff, map_div₀, P.1.valuation_eq_exp_neg_ord hs₁,
    hs₁_in P.2, neg_neg]
  exact div_le_one_of_le₀ (mem_riemannRochSpace_iff.mp f.2 P.1) zero_le

private def psiA
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {A : Divisor k F} {s₁ : riemannRochSpace A} (hs₁ : (s₁ : F) ≠ 0)
    (Z : Finset (Place k F))
    (hs₁_in : ∀ {P : Place k F}, P ∈ Z → P.ord (s₁ : F) = -A.coeff P) :
    riemannRochSpace A →ₗ[k] (↥Z → k) where
  toFun f P :=
    P.1.evalAtRational (P.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
      ⟨(f : F) / (s₁ : F), psiA_div_mem_integers hs₁ hs₁_in f P⟩
  map_add' f₁ f₂ := funext fun P ↦ by
    have heq : (⟨((f₁ + f₂ : riemannRochSpace A) : F) / (s₁ : F),
        psiA_div_mem_integers hs₁ hs₁_in (f₁ + f₂) P⟩ : P.1.integers) =
        ⟨(f₁ : F) / (s₁ : F), psiA_div_mem_integers hs₁ hs₁_in f₁ P⟩ +
          ⟨(f₂ : F) / (s₁ : F), psiA_div_mem_integers hs₁ hs₁_in f₂ P⟩ :=
      Subtype.ext (by simp [add_div])
    rw [Pi.add_apply, heq, map_add]
  map_smul' c f := funext fun P ↦ by
    have heq : (⟨((c • f : riemannRochSpace A) : F) / (s₁ : F),
        psiA_div_mem_integers hs₁ hs₁_in (c • f) P⟩ : P.1.integers) =
        c • ⟨(f : F) / (s₁ : F), psiA_div_mem_integers hs₁ hs₁_in f P⟩ :=
      Subtype.ext (by simp [Algebra.smul_def, mul_div_assoc])
    rw [Pi.smul_apply, RingHom.id_apply, heq, AlgHom.map_smul_of_tower]

private def psiB
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    {A B : Divisor k F} (s₀ : riemannRochSpace A)
    (ω : Module.Dual k ↥(repartitionSpace k F)) (Z : Finset (Place k F)) :
    riemannRochSpace B →ₗ[k] (↥Z → k) where
  toFun g P := repartitionDualComponent ω P.1 ((g : F) / (s₀ : F))
  map_add' g₁ g₂ := funext fun P ↦ by simp [add_div]
  map_smul' c g := funext fun P ↦ by
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
    rw [Algebra.smul_def, mul_div_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]

private lemma ker_psiA_eq_sub
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {A : Divisor k F} {s₁ : riemannRochSpace A} (hs₁ : (s₁ : F) ≠ 0)
    (Z : Finset (Place k F))
    (hs₁_in : ∀ {P : Place k F}, P ∈ Z → P.ord (s₁ : F) = -A.coeff P) :
    LinearMap.ker (psiA hF hs₁ Z hs₁_in) =
      (riemannRochSpace (A - ∑ P ∈ Z, WeilDivisor.ofPoint P)).submoduleOf (riemannRochSpace A) := by
  classical
  let hP1 : ∀ P : Place k F, P.degree = 1 :=
    fun P ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  let D_Z : Divisor k F := ∑ P ∈ Z, WeilDivisor.ofPoint P
  have hDZ_coeff : ∀ P : Place k F, D_Z.coeff P = if P ∈ Z then 1 else 0 :=
    coeff_finset_sum_ofPoint Z
  ext f
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    funext_iff, mem_riemannRochSpace_iff]
  constructor
  · intro hf P
    by_cases hPZ : P ∈ Z
    · have h0 : P.evalAtRational (hP1 P)
          ⟨(f : F) / (s₁ : F), psiA_div_mem_integers hs₁ hs₁_in f ⟨P, hPZ⟩⟩ = 0 :=
        hf ⟨P, hPZ⟩
      have hlt := (P.evalAtRational_eq_zero_iff_valuation_lt_one (hP1 P) _).mp h0
      rw [map_div₀, P.valuation_eq_exp_neg_ord hs₁, hs₁_in hPZ, neg_neg] at hlt
      have hle_exp : P.valuation (f : F) < WithZero.exp (A.coeff P) :=
        (div_lt_one₀ WithZero.exp_pos).mp hlt
      rcases eq_or_ne (f : F) 0 with hf0 | hf0
      · simp [hf0]
      · have hord := (P.valuation_eq_exp_neg_ord hf0) ▸ hle_exp
        rw [WithZero.exp_lt_exp] at hord
        rw [P.valuation_eq_exp_neg_ord hf0, WithZero.exp_le_exp, WeilDivisor.coeff_sub,
          hDZ_coeff P]
        simp only [hPZ, ↓reduceIte]
        omega
    · rw [WeilDivisor.coeff_sub, hDZ_coeff P]
      simp only [hPZ, ↓reduceIte, sub_zero]
      exact mem_riemannRochSpace_iff.mp f.2 P
  · intro hf ⟨P, hPZ⟩
    change P.evalAtRational (hP1 P)
      ⟨(f : F) / (s₁ : F), psiA_div_mem_integers hs₁ hs₁_in f ⟨P, hPZ⟩⟩ = 0
    rw [P.evalAtRational_eq_zero_iff_valuation_lt_one (hP1 P) _]
    have hP := hf P
    rw [WeilDivisor.coeff_sub, hDZ_coeff P] at hP
    simp only [hPZ, ↓reduceIte] at hP
    rw [map_div₀, P.valuation_eq_exp_neg_ord hs₁, hs₁_in hPZ, neg_neg]
    refine (div_lt_one₀ WithZero.exp_pos).mpr ?_
    exact hP.trans_lt (WithZero.exp_lt_exp.mpr (by omega))

private lemma ker_psiB_eq_sub
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {A B : Divisor k F} {s₀ : riemannRochSpace A} (hs₀ : (s₀ : F) ≠ 0)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω_mem : ω ∈ weilDifferentialFiltration (B - A))
    (hω0 : ω ≠ 0) (Z : Finset (Place k F))
    (hZ_diff : ∀ P ∈ Z, (weilDifferentialDivisor hF hex
      (weilDifferentialFiltration_le_weilDifferentialSpace _ hω_mem) hω0 - (B - A)).coeff P = 0)
    (hs₀_in : ∀ {P : Place k F}, P ∈ Z → P.ord (s₀ : F) = 1 - A.coeff P) :
    LinearMap.ker (psiB (B := B) s₀ ω Z) =
      (riemannRochSpace (B - ∑ P ∈ Z, WeilDivisor.ofPoint P)).submoduleOf (riemannRochSpace B) := by
  classical
  have hP1 : ∀ P : Place k F, P.degree = 1 :=
    fun P ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ hω_mem
  let W_ω := weilDifferentialDivisor hF hex hωS hω0
  let D_Z : Divisor k F := ∑ P ∈ Z, WeilDivisor.ofPoint P
  have hDZ_coeff : ∀ P : Place k F, D_Z.coeff P = if P ∈ Z then 1 else 0 :=
    coeff_finset_sum_ofPoint Z
  ext g
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    funext_iff, mem_riemannRochSpace_iff]
  constructor
  · intro hg P
    by_cases hPZ : P ∈ Z
    · by_contra hnot
      have hgt : WithZero.exp (B.coeff P - 1) < P.valuation (g : F) := by
        rw [WeilDivisor.coeff_sub, hDZ_coeff P] at hnot
        simp only [hPZ, ↓reduceIte] at hnot
        exact lt_of_not_ge hnot
      have hle := mem_riemannRochSpace_iff.mp g.2 P
      rcases eq_or_ne (g : F) 0 with hg0 | hg0
      · exact absurd (by rw [hg0, map_zero]; exact zero_le) hnot
      have hord_g : P.ord (g : F) = -B.coeff P := by
        rw [P.valuation_eq_exp_neg_ord hg0, WithZero.exp_lt_exp] at hgt
        rw [P.valuation_eq_exp_neg_ord hg0, WithZero.exp_le_exp] at hle
        omega
      have hval_gs₀ : P.valuation ((g : F) / (s₀ : F)) =
          WithZero.exp ((B - A).coeff P + 1) := by
        rw [P.valuation_eq_exp_neg_ord (div_ne_zero hg0 hs₀),
          P.ord_div hg0 hs₀, hord_g, hs₀_in hPZ, WeilDivisor.coeff_sub]
        congr 1; omega
      have hPE0 := hZ_diff P hPZ
      have hW_coeff : W_ω.coeff P = (B - A).coeff P := by
        change (W_ω - (B - A)).coeff P = 0 at hPE0
        rw [WeilDivisor.coeff_sub] at hPE0
        omega
      have hω_ext : ω ∈ weilDifferentialFiltration (W_ω + WeilDivisor.ofPoint P) := by
        refine (mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hωS).mpr
          fun Q x hx ↦ ?_
        by_cases hQP : Q = P
        · subst Q
          have hxq_int : x / ((g : F) / (s₀ : F)) ∈ P.integers := by
            rw [Place.mem_integers_iff, map_div₀, hval_gs₀]
            refine div_le_one_of_le₀ ?_ zero_le
            simpa [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self, hW_coeff] using hx
          let c := P.evalAtRational (hP1 P) ⟨x / ((g : F) / (s₀ : F)), hxq_int⟩
          have hdiff_val : P.valuation (x - c • ((g : F) / (s₀ : F))) ≤
              WithZero.exp (W_ω.coeff P) := by
            have hdiff_eq : x - c • ((g : F) / (s₀ : F)) =
                (x / ((g : F) / (s₀ : F)) - algebraMap k F c) * ((g : F) / (s₀ : F)) := by
              rw [sub_mul, div_mul_cancel₀ _ (div_ne_zero hg0 hs₀), Algebra.smul_def, mul_comm]
            rw [hdiff_eq, map_mul, hval_gs₀, hW_coeff]
            have hlt1 := P.valuation_sub_evalAtRational_lt_one (hP1 P)
              ⟨x / ((g : F) / (s₀ : F)), hxq_int⟩
            have hle_m1 : P.valuation (x / ((g : F) / (s₀ : F)) - algebraMap k F c) ≤
                WithZero.exp (-1 : ℤ) := by
              rcases eq_or_ne (x / ((g : F) / (s₀ : F)) - algebraMap k F c) 0 with h0 | hne
              · simp [h0]
              · have hpos := (P.valuation_lt_one_iff_ord_pos hne).mp hlt1
                rw [P.valuation_eq_exp_neg_ord hne, WithZero.exp_le_exp]; omega
            refine (mul_le_mul' hle_m1 le_rfl).trans (le_of_eq ?_)
            rw [← WithZero.exp_add]; congr 1; omega
          have hzero := repartitionDualComponent_apply_eq_zero_of_le
            ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hωS hω0 _).mpr
              le_rfl) P hdiff_val
          rw [map_sub, map_smul, smul_eq_mul,
            show repartitionDualComponent ω P ((g : F) / s₀) = 0 from hg ⟨P, hPZ⟩,
            mul_zero, sub_zero] at hzero
          exact hzero
        · have hcoeff : (W_ω + WeilDivisor.ofPoint P).coeff Q = W_ω.coeff Q := by
            rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hQP, add_zero]
          exact repartitionDualComponent_apply_eq_zero_of_le
            ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hωS hω0 _).mpr
              le_rfl) Q (hcoeff ▸ hx)
      have hle_abs := (isGreatest_weilDifferentialDivisor hF hex hωS hω0).2 hω_ext P
      change (W_ω + WeilDivisor.ofPoint P).coeff P ≤ W_ω.coeff P at hle_abs
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self] at hle_abs
      omega
    · rw [WeilDivisor.coeff_sub, hDZ_coeff P]
      simp only [hPZ, ↓reduceIte, sub_zero]
      exact mem_riemannRochSpace_iff.mp g.2 P
  · intro hg ⟨P, hPZ⟩
    have hP := hg P
    rw [WeilDivisor.coeff_sub, hDZ_coeff P] at hP
    simp only [hPZ, ↓reduceIte] at hP
    have hval_gs₀ : P.valuation ((g : F) / (s₀ : F)) ≤ WithZero.exp ((B - A).coeff P) := by
      have hs₀1 : P.valuation (s₀ : F) = WithZero.exp (A.coeff P - 1) := by
        rw [P.valuation_eq_exp_neg_ord hs₀, hs₀_in hPZ]
        congr 1; omega
      rw [map_div₀, hs₀1, WeilDivisor.coeff_sub]
      refine div_le_of_le_mul₀ zero_le zero_le ?_
      refine hP.trans (le_of_eq ?_)
      rw [← WithZero.exp_add]; congr 1; omega
    exact repartitionDualComponent_apply_eq_zero_of_le hω_mem P hval_gs₀

private lemma range_psiB_le_dual_range_psiA
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [DecidableEq (Place k F)]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {A B : Divisor k F} {s₀ s₁ : riemannRochSpace A}
    (hs₀ : (s₀ : F) ≠ 0) (hs₁ : (s₁ : F) ≠ 0)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω_mem : ω ∈ weilDifferentialFiltration (B - A))
    (hω0 : ω ≠ 0)
    {S₀ : Finset (Place k F)}
    (hs₀_in : ∀ {P : Place k F}, P ∈ S₀ → P.ord (s₀ : F) = 1 - A.coeff P)
    (hs₁_in : ∀ {P : Place k F}, P ∈ S₀ → P.ord (s₁ : F) = -A.coeff P)
    (hω_kill : ∀ (f : riemannRochSpace A) (g : riemannRochSpace B),
      ω (pencilRepLinearMap A B s₀ s₁ S₀ (riemannRochMulLinearMap A B (f ⊗ₜ[k] g))) = 0) :
    let hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ hω_mem
    let E := weilDifferentialDivisor hF hex hωS hω0 - (B - A)
    let Z := S₀ \ E.support
    LinearMap.range (psiB (B := B) s₀ ω Z) ≤
      (LinearMap.range
        (psiA hF hs₁ Z (fun hP ↦ hs₁_in (Finset.sdiff_subset hP)))).euclideanDual := by
  intro hωS E Z
  let hP1 : ∀ P : Place k F, P.degree = 1 :=
    fun P ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  let hs₁_Z : ∀ {P : Place k F}, P ∈ Z → P.ord (s₁ : F) = -A.coeff P :=
    fun hP ↦ hs₁_in (Finset.sdiff_subset hP)
  let Ψ_A := psiA hF hs₁ Z hs₁_Z
  let Ψ_B := psiB (B := B) s₀ ω Z
  let W_ω := weilDifferentialDivisor hF hex hωS hω0
  have hE0 : 0 ≤ E :=
    sub_nonneg.mpr ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor
      hF hex hωS hω0 _).mp hω_mem)
  rintro _ ⟨g, rfl⟩
  rw [Submodule.mem_euclideanDual]
  rintro _ ⟨f, rfl⟩
  have h0 := hω_kill f g
  rw [apply_eq_finsum_repartitionDualComponent hωS] at h0
  have hsupp : Function.support (fun P ↦ repartitionDualComponent ω P
      ((pencilRepLinearMap A B s₀ s₁ S₀
        (riemannRochMulLinearMap A B (f ⊗ₜ[k] g)) : Place k F → F) P)) ⊆ S₀ := fun P hP ↦ by
    by_contra hnot
    simp only [Finset.mem_coe] at hnot
    exact hP (by dsimp [pencilRepLinearMap]; simp only [hnot, ↓reduceIte, map_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp] at h0
  have hterm_eq : ∀ P ∈ S₀,
      repartitionDualComponent ω P
        ((pencilRepLinearMap A B s₀ s₁ S₀
          (riemannRochMulLinearMap A B (f ⊗ₜ[k] g)) : Place k F → F) P) =
      if hPZ : P ∈ Z then Ψ_A f ⟨P, hPZ⟩ * Ψ_B g ⟨P, hPZ⟩ else 0 := by
    intro P hPS
    have hrep_eq :
        ((pencilRepLinearMap A B s₀ s₁ S₀
          (riemannRochMulLinearMap A B (f ⊗ₜ[k] g)) : Place k F → F) P) =
          ((f : F) / (s₁ : F)) * ((g : F) / (s₀ : F)) := by
      have hite : ((pencilRepLinearMap A B s₀ s₁ S₀
          (riemannRochMulLinearMap A B (f ⊗ₜ[k] g)) : Place k F → F) P) =
          if P ∈ S₀ then ((f : F) * (g : F)) / ((s₀ : F) * (s₁ : F)) else 0 := rfl
      rw [hite]
      simp only [hPS, ↓reduceIte]
      ring
    rw [hrep_eq]
    have hgs₀_val : P.valuation ((g : F) / (s₀ : F)) ≤
        WithZero.exp ((B - A).coeff P + 1) := by
      have hs₀1 : P.valuation (s₀ : F) = WithZero.exp (A.coeff P - 1) := by
        rw [P.valuation_eq_exp_neg_ord hs₀, hs₀_in hPS]
        congr 1; omega
      rw [map_div₀, hs₀1, WeilDivisor.coeff_sub]
      refine div_le_of_le_mul₀ zero_le zero_le ?_
      refine (mem_riemannRochSpace_iff.mp g.2 P).trans (le_of_eq ?_)
      rw [← WithZero.exp_add]; congr 1; omega
    split_ifs with hPZ
    · let c := Ψ_A f ⟨P, hPZ⟩
      have hsub_val : P.valuation ((f : F) / (s₁ : F) - algebraMap k F c) ≤
          WithZero.exp (-1 : ℤ) := by
        have hlt1 := P.valuation_sub_evalAtRational_lt_one (hP1 P)
          ⟨(f : F) / (s₁ : F), psiA_div_mem_integers hs₁ hs₁_Z f ⟨P, hPZ⟩⟩
        rcases eq_or_ne ((f : F) / (s₁ : F) - algebraMap k F c) 0 with h0' | hne
        · simp [h0']
        · have hpos := (P.valuation_lt_one_iff_ord_pos hne).mp hlt1
          rw [P.valuation_eq_exp_neg_ord hne, WithZero.exp_le_exp]; omega
      have hprod_val : P.valuation
          (((f : F) / (s₁ : F) - algebraMap k F c) * ((g : F) / (s₀ : F))) ≤
          WithZero.exp ((B - A).coeff P) := by
        rw [map_mul]
        refine (mul_le_mul' hsub_val hgs₀_val).trans (le_of_eq ?_)
        rw [← WithZero.exp_add]; congr 1; omega
      have hkill := repartitionDualComponent_apply_eq_zero_of_le hω_mem P hprod_val
      have hsmul_eq :
          ((f : F) / (s₁ : F) - algebraMap k F c) * ((g : F) / (s₀ : F)) =
            ((f : F) / (s₁ : F)) * ((g : F) / (s₀ : F)) - c • ((g : F) / (s₀ : F)) := by
        rw [sub_mul, Algebra.smul_def, mul_comm]
      rw [hsmul_eq, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hkill
      exact hkill
    · have hPE : P ∈ E.support := by
        by_contra hnot
        exact hPZ (Finset.mem_sdiff.mpr ⟨hPS, hnot⟩)
      have hPEpos : 1 ≤ E.coeff P := by
        have := WeilDivisor.mem_support_iff.mp hPE
        have := WeilDivisor.coeff_nonneg hE0 P
        omega
      have hf_val : P.valuation ((f : F) / (s₁ : F)) ≤ 1 := by
        rw [map_div₀, P.valuation_eq_exp_neg_ord hs₁, hs₁_in hPS, neg_neg]
        exact div_le_one_of_le₀ (mem_riemannRochSpace_iff.mp f.2 P) zero_le
      have hW_val : P.valuation (((f : F) / (s₁ : F)) * ((g : F) / (s₀ : F))) ≤
          WithZero.exp (W_ω.coeff P) := by
        rw [map_mul]
        refine (mul_le_mul' hf_val hgs₀_val).trans ?_
        rw [one_mul, WithZero.exp_le_exp]
        change 1 ≤ (W_ω - (B - A)).coeff P at hPEpos
        rw [WeilDivisor.coeff_sub] at hPEpos
        omega
      exact repartitionDualComponent_apply_eq_zero_of_le
        ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hωS hω0 _).mpr
          le_rfl) P hW_val
  have hsum_Z : (∑ P ∈ S₀, repartitionDualComponent ω P
      ((pencilRepLinearMap A B s₀ s₁ S₀
        (riemannRochMulLinearMap A B (f ⊗ₜ[k] g)) : Place k F → F) P)) =
      ∑ P : ↥Z, Ψ_A f P * Ψ_B g P := by
    rw [Finset.sum_congr rfl hterm_eq]
    have hpart := Finset.sum_filter_add_sum_filter_not S₀ (· ∈ Z)
      (fun P ↦ if hPZ : P ∈ Z then Ψ_A f ⟨P, hPZ⟩ * Ψ_B g ⟨P, hPZ⟩ else 0)
    have hfilt1 : S₀.filter (· ∈ Z) = Z :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr Finset.sdiff_subset)
    have hfilt0 : ∑ P ∈ S₀.filter (fun P ↦ ¬ P ∈ Z),
        (if hPZ : P ∈ Z then Ψ_A f ⟨P, hPZ⟩ * Ψ_B g ⟨P, hPZ⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by rw [Finset.mem_filter] at hP; simp [hP.2]
    rw [hfilt1, hfilt0, add_zero] at hpart
    rw [← hpart]
    symm
    rw [← Finset.sum_coe_sort Z]
    exact Finset.sum_congr rfl fun P _ ↦ by simp
  rw [dotProduct, ← hsum_Z, h0]

private lemma surjective_riemannRochMulLinearMap_two_le_genus
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg2 : 2 ≤ genus k F) {A B : Divisor k F}
    (hAdeg : A.degree = 2 * (genus k F : ℤ))
    (hBdeg : B.degree = 2 * (genus k F : ℤ) + 1) :
    Function.Surjective (riemannRochMulLinearMap A B) := by
  classical
  have hP1 : ∀ P : Place k F, P.degree = 1 :=
    fun P ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  obtain ⟨s₀, s₁, hs₀, hs₁, S₀, hdisj, hD₀_eq, hS₀_card⟩ :=
    exists_squarefree_pencil_of_isAlgClosed hF hex (by omega) hAdeg
  obtain ⟨hD₀_mem, hs₀_in, hs₀_out, hs₁_in⟩ :=
    ord_facts_of_squarefree_pencil hF hdisj hD₀_eq
  let M := submoduleOfAdeleFiltrationSupDiagonalRepartitions (B - A : Divisor k F)
  let Φ := M.mkQ.comp (pencilRepLinearMap A B s₀ s₁ S₀)
  have hker_le : LinearMap.ker Φ ≤ LinearMap.range (pencilPairMulMap A B s₀ s₁) :=
    ker_pencilPhi_le_range_pencilPairMulMap hs₀ hs₁ S₀ hs₀_in hs₀_out hs₁_in
  let M_sub := Submodule.map Φ (LinearMap.range (riemannRochMulLinearMap A B))
  have hM_sub : M_sub = ⊤ := by
    by_contra hne_top
    have _ : Nontrivial ((↥(repartitionSpace k F) ⧸ M) ⧸ M_sub) :=
      Submodule.Quotient.nontrivial_iff.mpr hne_top
    let bq := Module.Basis.ofVectorSpace k ((↥(repartitionSpace k F) ⧸ M) ⧸ M_sub)
    obtain ⟨idx⟩ : Nonempty _ := bq.index_nonempty
    let ℓ : (↥(repartitionSpace k F) ⧸ M) →ₗ[k] k := (bq.coord idx).comp M_sub.mkQ
    let ω : Module.Dual k ↥(repartitionSpace k F) := ℓ.comp M.mkQ
    have hω_mem : ω ∈ weilDifferentialFiltration (B - A) := by
      rw [weilDifferentialFiltration_eq_dualAnnihilator, Submodule.mem_dualAnnihilator]
      intro a ha
      change ℓ (M.mkQ a) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr ha, map_zero]
    have hω0 : ω ≠ 0 := by
      intro hzero
      obtain ⟨q, hq⟩ := M_sub.mkQ_surjective (bq idx)
      obtain ⟨a, ha⟩ := M.mkQ_surjective q
      have h1 : ω a = 1 := by
        change bq.coord idx (M_sub.mkQ (M.mkQ a)) = 1
        rw [ha, hq, bq.coord_apply, bq.repr_self, Finsupp.single_eq_same]
      rw [hzero, LinearMap.zero_apply] at h1
      exact one_ne_zero h1.symm
    have hω_kill : ∀ (f : riemannRochSpace A) (g : riemannRochSpace B),
        ω (pencilRepLinearMap A B s₀ s₁ S₀ (riemannRochMulLinearMap A B (f ⊗ₜ[k] g))) = 0 := by
      intro f g
      have hmem : Φ (riemannRochMulLinearMap A B (f ⊗ₜ[k] g)) ∈ M_sub :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
      change bq.coord idx (M_sub.mkQ (Φ (riemannRochMulLinearMap A B (f ⊗ₜ[k] g)))) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M_sub).mpr hmem, map_zero]
    have hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ hω_mem
    let W_ω := weilDifferentialDivisor hF hex hωS hω0
    have hle_W : B - A ≤ W_ω :=
      (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hωS hω0 _).mp hω_mem
    let E : Divisor k F := W_ω - (B - A)
    have hE0 : 0 ≤ E := sub_nonneg.mpr hle_W
    have hEdeg : E.degree = 2 * (genus k F : ℤ) - 3 := by
      rw [degree_sub, degree_weilDifferentialDivisor hF hex hωS hω0, degree_sub, hAdeg, hBdeg]
      ring
    let Z : Finset (Place k F) := S₀ \ E.support
    have hZ_card_low : 3 ≤ Z.card := by
      have hEsupp_le : (E.support.card : ℤ) ≤ E.degree :=
        Divisor.card_support_le_degree hF hE0
      have hsub : S₀ \ Z ⊆ E.support := fun P hP ↦ by
        rw [Finset.mem_sdiff] at hP
        by_contra hnot
        exact hP.2 (Finset.mem_sdiff.mpr ⟨hP.1, hnot⟩)
      have hcard_part := Finset.card_sdiff_add_card_eq_card (s := Z) (t := S₀) Finset.sdiff_subset
      have hle_supp := Finset.card_le_card hsub
      omega
    have hZ_card_high : Z.card ≤ 2 * genus k F :=
      hS₀_card ▸ Finset.card_le_card Finset.sdiff_subset
    let D_Z : Divisor k F := ∑ P ∈ Z, WeilDivisor.ofPoint P
    have hDZ_deg : D_Z.degree = Z.card := by rw [map_sum]; simp [hP1]
    have hDZ_coeff : ∀ P : Place k F, D_Z.coeff P = if P ∈ Z then 1 else 0 :=
      coeff_finset_sum_ofPoint Z
    let F_res : Divisor k F := E - (principal hF (Units.mk0 _ hs₀) + A - D_Z)
    have hF_nonneg : 0 ≤ F_res := by
      rw [sub_nonneg, WeilDivisor.le_iff]
      intro P
      rw [WeilDivisor.coeff_sub, hD₀_mem P, hDZ_coeff P]
      by_cases hPS : P ∈ S₀
      · by_cases hPZ : P ∈ Z
        · simp only [hPS, hPZ, ↓reduceIte, sub_self]
          exact WeilDivisor.coeff_nonneg hE0 P
        · have hPE : P ∈ E.support := by
            by_contra hnot
            exact hPZ (Finset.mem_sdiff.mpr ⟨hPS, hnot⟩)
          have := WeilDivisor.mem_support_iff.mp hPE
          have := WeilDivisor.coeff_nonneg hE0 P
          simp only [hPS, hPZ, ↓reduceIte, sub_zero]
          omega
      · have hPZ : P ∉ Z := fun h ↦ hPS (Finset.sdiff_subset h)
        simp only [hPS, hPZ, ↓reduceIte, sub_self]
        exact WeilDivisor.coeff_nonneg hE0 P
    have hF_deg : F_res.degree = (Z.card : ℤ) - 3 := by
      rw [degree_sub, hEdeg, degree_sub, degree_add, degree_principal, hAdeg, zero_add, hDZ_deg]
      ring
    have hF_dim : (W_ω - (B - D_Z)).dim = F_res.dim :=
      dim_eq_of_linearlyEquivalent hF ((linearlyEquivalent_iff hF).mpr ⟨Units.mk0 _ hs₀, by
        change principal hF (Units.mk0 _ hs₀) =
          W_ω - (B - D_Z) - (E - (principal hF (Units.mk0 _ hs₀) + A - D_Z))
        dsimp only [E]; abel⟩)
    let Ψ_A := psiA hF hs₁ Z (fun hP ↦ hs₁_in (Finset.sdiff_subset hP))
    let Ψ_B := psiB (B := B) s₀ ω Z
    have hkerA := ker_psiA_eq_sub hF hs₁ Z (fun hP ↦ hs₁_in (Finset.sdiff_subset hP))
    have hkerB := ker_psiB_eq_sub hF hex hs₀ hω_mem hω0 Z
      (fun P hPZ ↦ Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hPZ).2)
      (fun hP ↦ hs₀_in (Finset.sdiff_subset hP))
    have horth := range_psiB_le_dual_range_psiA hF hex hs₀ hs₁ hω_mem hω0 hs₀_in hs₁_in hω_kill
    dsimp only at horth
    have hA_fin := finiteDimensional_riemannRochSpace hF A
    have hB_fin := finiteDimensional_riemannRochSpace hF B
    have hrkA := LinearMap.finrank_range_add_finrank_ker Ψ_A
    have hrkB := LinearMap.finrank_range_add_finrank_ker Ψ_B
    have hkerA_fin : Module.finrank k (LinearMap.ker Ψ_A) = (A - D_Z).dim := by
      rw [hkerA]
      exact (Submodule.submoduleOfEquivOfLe
        (riemannRochSpace_mono (sub_le_self A (Finset.sum_nonneg fun P _ ↦
          WeilDivisor.ofPoint_nonneg P)))).finrank_eq.trans (Divisor.dim_def _).symm
    have hkerB_fin : Module.finrank k (LinearMap.ker Ψ_B) = (B - D_Z).dim := by
      rw [hkerB]
      exact (Submodule.submoduleOfEquivOfLe
        (riemannRochSpace_mono (sub_le_self B (Finset.sum_nonneg fun P _ ↦
          WeilDivisor.ofPoint_nonneg P)))).finrank_eq.trans (Divisor.dim_def _).symm
    have hAdim : A.dim = genus k F + 1 := by
      have h := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
        (D := A) (by omega)
      omega
    have hBdim : B.dim = genus k F + 2 := by
      have h := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
        (D := B) (by omega)
      omega
    rw [hkerA_fin, ← Divisor.dim_def, hAdim] at hrkA
    rw [hkerB_fin, ← Divisor.dim_def, hBdim] at hrkB
    have hdual := Submodule.finrank_add_finrank_euclideanDual (LinearMap.range Ψ_A)
    rw [Fintype.card_coe] at hdual
    have hrange_le : Module.finrank k (LinearMap.range Ψ_B) ≤
        Module.finrank k (LinearMap.range Ψ_A).euclideanDual :=
      Submodule.finrank_mono horth
    have hRR := Divisor.isRiemannRochDivisor_iff.mp
      (isRiemannRochDivisor_weilDifferentialDivisor hF hex hωS hω0) (B - D_Z)
    rw [degree_sub, hBdeg, hDZ_deg, hF_dim] at hRR
    have hcliff_A := two_mul_dim_le_degree_add_two hF hex (D := A - D_Z)
      (by rw [degree_sub, hAdeg, hDZ_deg]; omega)
      (by rw [degree_sub, hAdeg, hDZ_deg]; omega)
    have hcliff_F := two_mul_dim_le_degree_add_two hF hex (D := F_res)
      (by rw [hF_deg]; omega)
      (by rw [hF_deg]; omega)
    rw [degree_sub, hAdeg, hDZ_deg] at hcliff_A
    rw [hF_deg] at hcliff_F
    set rA := Module.finrank k (LinearMap.range Ψ_A)
    set rB := Module.finrank k (LinearMap.range Ψ_B)
    set rAd := Module.finrank k (LinearMap.range Ψ_A).euclideanDual
    omega
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro h _
  have hΦh : Φ h ∈ M_sub := by rw [hM_sub]; trivial
  obtain ⟨y, hy, hyΦ⟩ := Submodule.mem_map.mp hΦh
  have hdiff_ker : h - y ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker, map_sub, hyΦ, sub_self]
  have hdiff_range : h - y ∈ LinearMap.range (riemannRochMulLinearMap A B) :=
    range_pencilPairMulMap_le_range_riemannRochMulLinearMap A B s₀ s₁ (hker_le hdiff_ker)
  simpa using Submodule.add_mem _ hy hdiff_range

/-- **Mumford's surjectivity theorem over an algebraically closed base field**:
if `2 * g ≤ deg A` and `2 * g + 1 ≤ deg B`, then
`riemannRochMulLinearMap A B : L(A) ⊗[k] L(B) →ₗ[k] L(A + B)` is surjective. -/
theorem surjective_riemannRochMulLinearMap_of_isAlgClosed
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {A B : Divisor k F} (hA : 2 * (genus k F : ℤ) ≤ A.degree)
    (hB : 2 * (genus k F : ℤ) + 1 ≤ B.degree) :
    Function.Surjective (riemannRochMulLinearMap A B) := by
  refine surjective_riemannRochMulLinearMap_of_base hF hex (fun A B hAdeg hBdeg ↦ ?_) A B hA hB
  rcases eq_or_ne (genus k F) 0 with hg0 | hg_ne0
  · exact surjective_riemannRochMulLinearMap_genus_zero hF hex hg0 (by rw [hAdeg, hg0]; simp)
  · by_cases hg1 : genus k F = 1
    · exact surjective_riemannRochMulLinearMap_genus_one hF hex hg1 hAdeg hBdeg
    · exact surjective_riemannRochMulLinearMap_two_le_genus hF hex (by omega) hAdeg hBdeg

end AlgClosedProof

section GeneralBase

private lemma mem_span_image_of_conorm_surjective
    {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k F F'] [IsScalarTower k k' F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hF' : IsFunctionField k' F') [Algebra.IsSeparable k k'] [Algebra.IsIntegral F F']
    [∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]
    (htop : constantCompositum F k' F' = ⊤)
    {A B : Divisor k F}
    (hsurj' : Function.Surjective (riemannRochMulLinearMap (Divisor.conorm k' F' A)
      (Divisor.conorm k' F' B)))
    {W : Submodule k (riemannRochSpace (A + B))}
    (hW : LinearMap.range (riemannRochMulLinearMap A B) = W)
    {S_W : Submodule k' F'}
    (hW_mem : ∀ w ∈ W, algebraMap F F' (w : F) ∈ S_W)
    (x₀ : riemannRochSpace (A + B)) :
    algebraMap F F' (x₀ : F) ∈ S_W := by
  have hx₀' : algebraMap F F' (x₀ : F) ∈
      riemannRochSpace (Divisor.conorm k' F' A + Divisor.conorm k' F' B) := by
    rw [← map_add]
    exact (mem_riemannRochSpace_conorm_iff hF' (A + B) (x₀ : F)).mpr x₀.2
  obtain ⟨z', hz'⟩ := hsurj' ⟨algebraMap F F' (x₀ : F), hx₀'⟩
  have hmul_span :
      ∀ x ∈ Submodule.span k' (algebraMap F F' '' riemannRochSpace A),
        ∀ y ∈ Submodule.span k' (algebraMap F F' '' riemannRochSpace B),
          x * y ∈ S_W := fun x hx y hy ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, hg, rfl⟩ := hy
        rw [← map_mul]
        have hfg : riemannRochMulLinearMap A B (⟨f, hf⟩ ⊗ₜ[k] ⟨g, hg⟩) ∈ W := by
          rw [← hW]
          exact LinearMap.mem_range_self _ _
        simpa using hW_mem _ hfg
      | zero => simp
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact S_W.add_mem hy₁ hy₂
      | smul c y _ hy => rw [mul_smul_comm]; exact S_W.smul_mem c hy
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact S_W.add_mem hx₁ hx₂
    | smul c x _ hx => rw [smul_mul_assoc]; exact S_W.smul_mem c hx
  have hmul_mem : ∀ (f' : riemannRochSpace (Divisor.conorm k' F' A))
      (g' : riemannRochSpace (Divisor.conorm k' F' B)),
      (f' : F') * (g' : F') ∈ S_W := fun f' g' ↦ by
    have hf'_sp : (f' : F') ∈ Submodule.span k' (algebraMap F F' '' riemannRochSpace A) := by
      rw [← riemannRochSpace_conorm_eq_span hex htop hF A]
      exact f'.2
    have hg'_sp : (g' : F') ∈ Submodule.span k' (algebraMap F F' '' riemannRochSpace B) := by
      rw [← riemannRochSpace_conorm_eq_span hex htop hF B]
      exact g'.2
    exact hmul_span _ hf'_sp _ hg'_sp
  have hrange_mem : ∀ z : riemannRochSpace (Divisor.conorm k' F' A) ⊗[k']
      riemannRochSpace (Divisor.conorm k' F' B),
      ((riemannRochMulLinearMap (Divisor.conorm k' F' A)
        (Divisor.conorm k' F' B) z : riemannRochSpace _) : F') ∈ S_W := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul f' g' => simpa using hmul_mem f' g'
    | add u v hu hv =>
      simp only [map_add, Submodule.coe_add] at hu hv ⊢
      exact S_W.add_mem hu hv
  simpa [congrArg Subtype.val hz'] using hrange_mem z'

/-- **Mumford's surjectivity theorem over any perfect exact constant field**:
if `k` is a perfect field with `IsIntegrallyClosedIn k F`, `F / k` is an algebraic function field
of genus `g`, and `A, B : Divisor k F` satisfy `2 * g ≤ deg A` and `2 * g + 1 ≤ deg B`, then
`riemannRochMulLinearMap A B : L(A) ⊗[k] L(B) →ₗ[k] L(A + B)` is surjective. -/
theorem surjective_riemannRochMulLinearMap
    {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {A B : Divisor k F} (hA : 2 * (genus k F : ℤ) ≤ A.degree)
    (hB : 2 * (genus k F : ℤ) + 1 ≤ B.degree) :
    Function.Surjective (riemannRochMulLinearMap A B) := by
  classical
  let Ω := AlgebraicClosure F
  let k' := algebraicClosure k Ω
  let F' := constantCompositum F k' Ω
  let _ : Algebra k' F' := constantCompositumAlgebra F k' Ω
  have _ : IsScalarTower k' F' Ω := isScalarTower_constantCompositum F k' Ω
  have _ : IsScalarTower k k' F' := isScalarTower_base_constantCompositum k F k' Ω
  have _ : IsAlgClosed k' := IsAlgClosure.isAlgClosed k
  have _ : Algebra.IsAlgebraic k k' := inferInstance
  have _ : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have htop : constantCompositum F k' F' = ⊤ :=
    (constantCompositum_eq_top_iff F k' Ω F').mpr rfl
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top htop
  have hex' : IsIntegrallyClosedIn k' F' := hex.of_constantCompositum_eq_top htop
  have _ : Algebra.IsIntegral F F' :=
    (isAlgebraic_of_constantCompositum_eq_top (k := k) htop).isIntegral
  have _ : ∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P} := fun P ↦
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF htop P).to_subtype
  have hg' : genus k' F' = genus k F :=
    genus_eq_genus_of_constantCompositum_eq_top hF hex htop
  have hA' : 2 * (genus k' F' : ℤ) ≤ (Divisor.conorm k' F' A).degree := by
    rw [hg', Divisor.degree_conorm_of_constantCompositum_eq_top hF hex htop]
    exact hA
  have hB' : 2 * (genus k' F' : ℤ) + 1 ≤ (Divisor.conorm k' F' B).degree := by
    rw [hg', Divisor.degree_conorm_of_constantCompositum_eq_top hF hex htop]
    exact hB
  have hsurj' := surjective_riemannRochMulLinearMap_of_isAlgClosed hF' hex' hA' hB'
  rw [← LinearMap.range_eq_top]
  by_contra hne_top
  let W := LinearMap.range (riemannRochMulLinearMap A B)
  obtain ⟨V, hWV⟩ := W.exists_isCompl
  have hV_ne_bot : V ≠ ⊥ := fun hV ↦ by
    have htopW := hWV.sup_eq_top
    rw [hV, sup_bot_eq] at htopW
    exact hne_top htopW
  have _ : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV_ne_bot
  let bW := Module.Basis.ofVectorSpace k W
  let bV := Module.Basis.ofVectorSpace k V
  let b := (bW.prod bV).map (Submodule.prodEquivOfIsCompl W V hWV)
  have hli : LinearIndependent k' fun i ↦ algebraMap F F' (b i : F) :=
    linearIndependent_algebraMap_riemannRochSpace hex b
  obtain ⟨j₀⟩ : Nonempty _ := bV.index_nonempty
  let x₀ : riemannRochSpace (A + B) := b (Sum.inr j₀)
  let S_W : Submodule k' F' :=
    Submodule.span k'
      (Set.range fun i ↦ algebraMap F F' ((b (Sum.inl i) : riemannRochSpace (A + B)) : F))
  have hspan_mem : ∀ x ∈ Submodule.span k (Set.range bW),
      algebraMap F F' ((x : W) : F) ∈ S_W := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hbi : (b (Sum.inl i) : riemannRochSpace (A + B)) =
          (bW i : riemannRochSpace (A + B)) := by
        dsimp only [b]
        rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
          Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero,
          add_zero]
      exact Submodule.subset_span
        ⟨i, congrArg (fun u : riemannRochSpace (A + B) ↦ algebraMap F F' (u : F)) hbi⟩
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Submodule.coe_add, map_add] at hx hy ⊢
      exact S_W.add_mem hx hy
    | smul c x _ hx =>
      simp only [SetLike.val_smul, Algebra.smul_def, map_mul] at hx ⊢
      rw [← IsScalarTower.algebraMap_apply k F F', IsScalarTower.algebraMap_apply k k' F',
        ← Algebra.smul_def]
      exact S_W.smul_mem _ hx
  have hW_mem : ∀ w ∈ W, algebraMap F F' (w : F) ∈ S_W := fun w hw ↦
    hspan_mem ⟨w, hw⟩ (by rw [bW.span_eq]; trivial)
  have hx₀_mem : algebraMap F F' (x₀ : F) ∈ S_W :=
    mem_span_image_of_conorm_surjective hF hex hF' htop hsurj' rfl hW_mem x₀
  have himg_eq : S_W =
      Submodule.span k' ((fun i ↦ algebraMap F F' (b i : F)) '' Set.range Sum.inl) := by
    dsimp only [S_W]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, ⟨i, rfl⟩, hi⟩,
      fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  rw [himg_eq] at hx₀_mem
  have hnot_mem : Sum.inr j₀ ∉ Set.range (Sum.inl :
      Module.Basis.ofVectorSpaceIndex k W →
        Module.Basis.ofVectorSpaceIndex k W ⊕ Module.Basis.ofVectorSpaceIndex k V) := by
    rintro ⟨i, hi⟩
    cases hi
  exact hli.notMem_span_image hnot_mem hx₀_mem

section ConcreteWitness

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- Concrete `[Nontrivial]` witness of Mumford's surjectivity theorem on `RatFunc ℚ` (`g = 0`,
`A = 0`, `B = P_∞`). -/
theorem nontrivial_surjective_riemannRochMulLinearMap_ratFunc :
    Nontrivial (riemannRochSpace (WeilDivisor.ofPoint (Place.infty ℚ))) ∧
      Function.Surjective (riemannRochMulLinearMap (0 : Divisor ℚ (RatFunc ℚ))
        (WeilDivisor.ofPoint (Place.infty ℚ))) := by
  have hF := IsFunctionField.ratFunc ℚ
  have hex := isIntegrallyClosedIn_ratFunc (k := ℚ)
  let P_inf : Divisor ℚ (RatFunc ℚ) := WeilDivisor.ofPoint (Place.infty ℚ)
  have hBdim : Divisor.dim P_inf = 2 := by
    simpa [P_inf] using dim_natCast_zsmul_ofPoint_infty (k := ℚ) 1
  have hnt : Nontrivial (riemannRochSpace P_inf) :=
    Module.nontrivial_of_finrank_pos (R := ℚ) (by rw [← Divisor.dim_def P_inf, hBdim]; omega)
  refine ⟨hnt, surjective_riemannRochMulLinearMap hF hex ?_ ?_⟩
  · rw [genus_ratFunc, Divisor.degree_zero]; norm_num
  · rw [genus_ratFunc, Divisor.degree_ofPoint, Place.degree_infty]; norm_num

end ConcreteWitness

end GeneralBase

end TauCeti.Divisor
