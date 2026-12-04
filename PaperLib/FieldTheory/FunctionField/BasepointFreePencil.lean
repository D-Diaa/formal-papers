module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import PaperLib.FieldTheory.FunctionField.LinearSeries
public import PaperLib.FieldTheory.FunctionField.GoppaCode

import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Consequences.SeparatingElement
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Basepoint-Free Pencils and Squarefree Generic Fibres on Algebraic Function Fields

This module specializes Castelnuovo's basepoint-free pencil trick
(`AlgebraicGeometry.IsBasePointFreePencilRelation` and `AlgebraicGeometry.pencilTrickEquiv`) to
Riemann–Roch spaces `TauCeti.riemannRochSpace` on algebraic function fields `F / k`, and constructs
squarefree basepoint-free pencils of degree `2g` over algebraically closed base fields.

## Main declarations

* `TauCeti.Divisor.pencilPairBilin`, `TauCeti.Divisor.pencilPairMulMap`,
  `TauCeti.Divisor.pencilPairSubBilin`, `TauCeti.Divisor.pencilPairSubMulMap`:
  bilinear and tensor multiplication maps along a pair of sections `s₀, s₁ ∈ L(A)`.
* `TauCeti.Divisor.isBasePointFreePencilRelation_riemannRochPair`:
  exact `IsBasePointFreePencilRelation` when `div s₀ + A` and `div s₁ + A` have disjoint supports.
* `TauCeti.Divisor.finrank_range_pencilPairMulMap`:
  dimension identity `finrank (im (s₀ · L(B) + s₁ · L(B))) + (B - A).dim = 2 * B.dim`.
* `TauCeti.Divisor.range_pencilPairMulMap_le_range_riemannRochMulLinearMap`:
  containment of the pencil image in `im(riemannRochMulLinearMap A B)`.
* `TauCeti.Divisor.exists_squarefree_pencil_of_isAlgClosed`:
  existence of a pencil `(u₀, u₁)` in `L(A)` (`deg A = 2g`, `g ≥ 1`, `IsAlgClosed k`) with
  disjoint effective zero divisors and `2g` distinct simple zeros for `u₀`.
-/

public section

noncomputable section

open scoped IntermediateField TensorProduct

open TauCeti.AlgebraicGeometry

namespace TauCeti.Divisor

section BasepointFreePencil

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The $k$-bilinear map pairing `(c₀, c₁) ∈ k × k` and `g ∈ L(B)` with
`c₀ • s₀ * g + c₁ • s₁ * g` in `L(A + B)` for sections `s₀, s₁ ∈ L(A)`. -/
def pencilPairBilin (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A) :
    (k × k) →ₗ[k] riemannRochSpace B →ₗ[k] riemannRochSpace (A + B) :=
  LinearMap.mk₂ k
    (fun p g ↦ p.1 • riemannRochMulBilin A B s₀ g + p.2 • riemannRochMulBilin A B s₁ g)
    (fun p q g ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel)
    (fun c p g ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← smul_smul, smul_add])
    (fun p g₁ g₂ ↦ by simp only [map_add, smul_add]; abel)
    (fun c p g ↦ by simp only [map_smul, smul_add, smul_comm c])

/-- The $k$-linear multiplication map `(k × k) ⊗[k] L(B) →ₗ[k] L(A + B)` attached to a pair of
sections `s₀, s₁ ∈ L(A)`. -/
def pencilPairMulMap (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A) :
    ((k × k) ⊗[k] riemannRochSpace B) →ₗ[k] riemannRochSpace (A + B) :=
  TensorProduct.lift (pencilPairBilin A B s₀ s₁)

/-- Definitional unfolding of `pencilPairMulMap`. -/
theorem pencilPairMulMap_def (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A) :
    pencilPairMulMap A B s₀ s₁ = TensorProduct.lift (pencilPairBilin A B s₀ s₁) := by rfl

/-- Evaluation of `pencilPairMulMap` on pure tensors. -/
@[simp, grind =]
theorem pencilPairMulMap_tmul (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A)
    (p : k × k) (g : riemannRochSpace B) :
    (pencilPairMulMap A B s₀ s₁ (p ⊗ₜ[k] g) : F) =
      algebraMap k F p.1 * ((s₀ : F) * g) + algebraMap k F p.2 * ((s₁ : F) * g) := by
  change ((p.1 • riemannRochMulBilin A B s₀ g + p.2 • riemannRochMulBilin A B s₁ g :
    riemannRochSpace (A + B)) : F) = _
  simp only [Submodule.coe_add, SetLike.val_smul, riemannRochMulBilin_apply_coe, Algebra.smul_def]

/-- The $k$-bilinear map pairing `(c₀, c₁) ∈ k × k` and `u ∈ L(B - A)` into `L(B)` via
`s₀, s₁ ∈ L(A)`. -/
def pencilPairSubBilin (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A) :
    (k × k) →ₗ[k] riemannRochSpace (B - A) →ₗ[k] riemannRochSpace B :=
  LinearMap.mk₂ k
    (fun p u ↦ Submodule.inclusion (riemannRochSpace_mono (add_sub_cancel A B).le)
      (pencilPairBilin A (B - A) s₀ s₁ p u))
    (fun p q u ↦ by rw [map_add, LinearMap.add_apply, map_add])
    (fun c p u ↦ by rw [map_smul, LinearMap.smul_apply, map_smul])
    (fun p u₁ u₂ ↦ by rw [map_add, map_add])
    (fun c p u ↦ by rw [map_smul, map_smul])

/-- The $k$-linear multiplication map `(k × k) ⊗[k] L(B - A) →ₗ[k] L(B)` attached to a pair of
sections `s₀, s₁ ∈ L(A)`. -/
def pencilPairSubMulMap (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A) :
    ((k × k) ⊗[k] riemannRochSpace (B - A)) →ₗ[k] riemannRochSpace B :=
  TensorProduct.lift (pencilPairSubBilin A B s₀ s₁)

/-- Definitional unfolding of `pencilPairSubMulMap`. -/
theorem pencilPairSubMulMap_def (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A) :
    pencilPairSubMulMap A B s₀ s₁ = TensorProduct.lift (pencilPairSubBilin A B s₀ s₁) := by rfl

/-- Evaluation of `pencilPairSubMulMap` on pure tensors. -/
@[simp, grind =]
theorem pencilPairSubMulMap_tmul (A B : Divisor k F) (s₀ s₁ : riemannRochSpace A)
    (p : k × k) (u : riemannRochSpace (B - A)) :
    (pencilPairSubMulMap A B s₀ s₁ (p ⊗ₜ[k] u) : F) =
      algebraMap k F p.1 * ((s₀ : F) * u) + algebraMap k F p.2 * ((s₁ : F) * u) := by
  change ((p.1 • riemannRochMulBilin A (B - A) s₀ u +
    p.2 • riemannRochMulBilin A (B - A) s₁ u : riemannRochSpace (A + (B - A))) : F) = _
  simp only [Submodule.coe_add, SetLike.val_smul, riemannRochMulBilin_apply_coe, Algebra.smul_def]

/-- **Basepoint-free pencil relation on function-field sections**: for nonzero sections
`s₀, s₁ ∈ L(A)` whose effective zero divisors `div s₀ + A` and `div s₁ + A` are disjoint
(`(div s₀ + A) ⊓ (div s₁ + A) = 0`), the multiplication maps on `L(B - A) → L(B) → L(A + B)`
form an exact `IsBasePointFreePencilRelation`. -/
theorem isBasePointFreePencilRelation_riemannRochPair (hF : IsFunctionField k F)
    {A B : Divisor k F} {s₀ s₁ : riemannRochSpace A} (hs₀ : (s₀ : F) ≠ 0) (hs₁ : (s₁ : F) ≠ 0)
    (hdisj : (principal hF (Units.mk0 _ hs₀) + A) ⊓
      (principal hF (Units.mk0 _ hs₁) + A) = 0) :
    _root_.AlgebraicGeometry.IsBasePointFreePencilRelation (Module.Basis.finTwoProd k)
      (pencilPairSubMulMap A B s₀ s₁) (pencilPairMulMap A B s₀ s₁) := by
  rw [_root_.AlgebraicGeometry.isBasePointFreePencilRelation_iff]
  intro g₀ g₁
  constructor
  · intro heq
    have hF_eq : (s₀ : F) * g₁ = (s₁ : F) * g₀ := by
      have hcoe := congrArg Subtype.val heq
      simpa [pencilPairMulMap_tmul] using hcoe
    have hu_eq : (g₀ : F) / (s₀ : F) = (g₁ : F) / (s₁ : F) := by
      rw [div_eq_div_iff hs₀ hs₁]
      linear_combination -hF_eq
    have hu_mem : (g₀ : F) / (s₀ : F) ∈ riemannRochSpace (B - A) := by
      by_cases hg₀ : (g₀ : F) = 0
      · simp [hg₀]
      · have hg₁ : (g₁ : F) ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hF_eq
          exact hs₁ ((mul_eq_zero.mp hF_eq.symm).resolve_right hg₀)
        rw [mem_riemannRochSpace_iff_neg_le_ord (div_ne_zero hg₀ hs₀)]
        intro P
        have hdisjP := congrArg (fun D : Divisor k F ↦ D.coeff P) hdisj
        simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_add, coeff_principal,
          WeilDivisor.coeff_zero, min_eq_iff] at hdisjP
        have hBg₀ := (mem_riemannRochSpace_iff_neg_le_ord hg₀).mp g₀.2 P
        have hBg₁ := (mem_riemannRochSpace_iff_neg_le_ord hg₁).mp g₁.2 P
        rcases hdisjP with ⟨hs0P, _⟩ | ⟨hs1P, _⟩
        · have hs0ord : P.ord (s₀ : F) = -A.coeff P := by
            rw [Units.val_mk0] at hs0P
            omega
          rw [P.ord_div hg₀ hs₀, hs0ord, WeilDivisor.coeff_sub]
          omega
        · have hs1ord : P.ord (s₁ : F) = -A.coeff P := by
            rw [Units.val_mk0] at hs1P
            omega
          rw [hu_eq, P.ord_div hg₁ hs₁, hs1ord, WeilDivisor.coeff_sub]
          omega
    refine ⟨⟨(g₀ : F) / (s₀ : F), hu_mem⟩, ⟨?_, ?_⟩, ?_⟩
    · ext
      simp only [pencilPairSubMulMap_tmul, Module.Basis.finTwoProd_zero, map_one, one_mul,
        map_zero, zero_mul, add_zero]
      exact (mul_div_cancel₀ _ hs₀).symm
    · ext
      simp only [pencilPairSubMulMap_tmul, Module.Basis.finTwoProd_one, map_zero, zero_mul,
        map_one, one_mul, zero_add]
      rw [hu_eq]
      exact (mul_div_cancel₀ _ hs₁).symm
    · intro u ⟨hu₀, _⟩
      ext
      have hcoe := congrArg Subtype.val hu₀
      simp only [pencilPairSubMulMap_tmul, Module.Basis.finTwoProd_zero, map_one, one_mul,
        map_zero, zero_mul, add_zero] at hcoe
      change (u : F) = (g₀ : F) / (s₀ : F)
      rw [hcoe, mul_div_cancel_left₀ _ hs₀]
  · rintro ⟨u, ⟨hg₀, hg₁⟩, _⟩
    subst hg₀ hg₁
    ext
    simp only [pencilPairMulMap_tmul, pencilPairSubMulMap_tmul, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, map_one, one_mul, map_zero, zero_mul, add_zero, zero_add]
    ring

/-- **Basepoint-free pencil dimension identity**: for nonzero `s₀, s₁ ∈ L(A)` with
`(div s₀ + A) ⊓ (div s₁ + A) = 0`,
`finrank k (LinearMap.range (pencilPairMulMap A B s₀ s₁)) + (B - A).dim = 2 * B.dim`. -/
theorem finrank_range_pencilPairMulMap (hF : IsFunctionField k F)
    {A B : Divisor k F} {s₀ s₁ : riemannRochSpace A} (hs₀ : (s₀ : F) ≠ 0) (hs₁ : (s₁ : F) ≠ 0)
    (hdisj : (principal hF (Units.mk0 _ hs₀) + A) ⊓
      (principal hF (Units.mk0 _ hs₁) + A) = 0) :
    Module.finrank k (LinearMap.range (pencilPairMulMap A B s₀ s₁)) + (B - A).dim =
      2 * B.dim := by
  let _ := finiteDimensional_riemannRochSpace hF B
  let _ := finiteDimensional_riemannRochSpace hF (B - A)
  have hrel := isBasePointFreePencilRelation_riemannRochPair hF (B := B) hs₀ hs₁ hdisj
  have heq : LinearMap.ker (pencilPairMulMap A B s₀ s₁) ≃ₗ[k] riemannRochSpace (B - A) :=
    (_root_.AlgebraicGeometry.pencilTrickEquiv hrel).symm
  have hker : Module.finrank k (LinearMap.ker (pencilPairMulMap A B s₀ s₁)) = (B - A).dim := by
    rw [heq.finrank_eq, Divisor.dim_def]
  have hrk := LinearMap.finrank_range_add_finrank_ker (pencilPairMulMap A B s₀ s₁)
  rw [hker, Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self,
    ← Divisor.dim_def] at hrk
  omega

/-- The image of a pencil pair `pencilPairMulMap A B s₀ s₁` lies in the range of the full
multiplication map `riemannRochMulLinearMap A B`. -/
theorem range_pencilPairMulMap_le_range_riemannRochMulLinearMap (A B : Divisor k F)
    (s₀ s₁ : riemannRochSpace A) :
    LinearMap.range (pencilPairMulMap A B s₀ s₁) ≤
      LinearMap.range (riemannRochMulLinearMap A B) := by
  rintro _ ⟨z, rfl⟩
  rw [_root_.AlgebraicGeometry.pencilTensor_eq_add_tmul (Module.Basis.finTwoProd k) z, map_add]
  have h0 : pencilPairMulMap A B s₀ s₁
      (Module.Basis.finTwoProd k 0 ⊗ₜ[k]
        _root_.AlgebraicGeometry.pencilTensorCoord (Module.Basis.finTwoProd k) 0 z) =
      riemannRochMulLinearMap A B
        (s₀ ⊗ₜ[k] _root_.AlgebraicGeometry.pencilTensorCoord
          (Module.Basis.finTwoProd k) 0 z) := by
    ext
    simp [pencilPairMulMap_tmul]
  have h1 : pencilPairMulMap A B s₀ s₁
      (Module.Basis.finTwoProd k 1 ⊗ₜ[k]
        _root_.AlgebraicGeometry.pencilTensorCoord (Module.Basis.finTwoProd k) 1 z) =
      riemannRochMulLinearMap A B
        (s₁ ⊗ₜ[k] _root_.AlgebraicGeometry.pencilTensorCoord
          (Module.Basis.finTwoProd k) 1 z) := by
    ext
    simp [pencilPairMulMap_tmul]
  rw [h0, h1, ← map_add]
  exact LinearMap.mem_range_self _ _

end BasepointFreePencil

section SquarefreePencil

private lemma exists_separating_ratio_of_prime_char
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 1 ≤ genus k F) {A : Divisor k F} (hA : A.degree = 2 * (genus k F : ℤ))
    {s₀ : riemannRochSpace A} (hs₀ : (s₀ : F) ≠ 0) (s₁₀ : riemannRochSpace A)
    (p : ℕ) [hprime : Fact p.Prime] [CharP F p]
    (U : ↥(principal hF (Units.mk0 _ hs₀) + A).support → Submodule k (riemannRochSpace A))
    (hU : ∀ P, (s₁₀ : riemannRochSpace A) ∉ U P)
    (hdisj : ∀ s₁ : riemannRochSpace A, (hs₁ : (s₁ : F) ≠ 0) →
      (∀ P, s₁ ∉ U P) →
      (principal hF (Units.mk0 _ hs₁) + A) ⊓ (principal hF (Units.mk0 _ hs₀) + A) = 0)
    (hs_div : ∀ s : riemannRochSpace A, (∀ P, s ∉ U P) → (s : F) ≠ 0)
    (hU_sub : ∀ s : riemannRochSpace A,
      (∀ P, {c : k | s₁₀ + c • s ∈ U P}.Subsingleton)) :
    ∃ s₁ : riemannRochSpace A, ∃ hs₁ : (s₁ : F) ≠ 0,
      (principal hF (Units.mk0 _ hs₁) + A) ⊓ (principal hF (Units.mk0 _ hs₀) + A) = 0 ∧
        Transcendental k ((s₁ : F) / s₀) ∧
          Algebra.IsSeparable k⟮(s₁ : F) / s₀⟯ F := by
  classical
  let D₀ : Divisor k F := principal hF (Units.mk0 _ hs₀) + A
  have hD₀0 : 0 ≤ D₀ := by
    rw [WeilDivisor.le_iff]
    intro P
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
    have := (mem_riemannRochSpace_iff_neg_le_ord hs₀).mp s₀.2 P
    omega
  have hD₀deg : D₀.degree = 2 * (genus k F : ℤ) := by
    rw [degree_add, degree_principal, hA, zero_add]
  have hAdim : A.dim = genus k F + 1 := by
    have h := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := A) (by omega)
    omega
  by_cases ht₁₀ : (s₁₀ : F) / s₀ ∈ (frobenius F p).fieldRange
  · let E : Divisor k F := Finsupp.mapRange (· / (p : ℤ)) (Int.zero_ediv _) D₀
    have hEcoeff (P : Place k F) : E.coeff P = D₀.coeff P / p := Finsupp.mapRange_apply ..
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hprime.out.pos
    have hE0 : 0 ≤ E := by
      rw [WeilDivisor.le_iff]
      intro P
      rw [WeilDivisor.coeff_zero, hEcoeff]
      exact Int.ediv_nonneg (WeilDivisor.coeff_nonneg hD₀0 P) hp_pos.le
    have hpE : (p : ℤ) • E ≤ D₀ := WeilDivisor.le_iff.mpr fun P ↦ by
      rw [WeilDivisor.coeff_zsmul, hEcoeff]
      exact Int.mul_ediv_self_le hp_pos.ne'
    have hEdeg_mul : (p : ℤ) * E.degree ≤ 2 * (genus k F : ℤ) := by
      simpa [hD₀deg] using degree_le_of_le hpE
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hprime.out.two_le
    have hEdeg_nonneg : 0 ≤ E.degree := degree_nonneg hE0
    have hEdeg_le : E.degree ≤ genus k F := by nlinarith
    have hEdim_lt : E.dim < A.dim := by
      rw [hAdim]
      by_cases hEzero : E.degree = 0
      · have hEeq0 : E = 0 := (degree_eq_zero_iff hF hE0).mp hEzero
        rw [hEeq0, dim_zero_of_isIntegrallyClosedIn hF hex]
        omega
      · by_cases hg1 : genus k F = 1
        · have hhigh : 2 * (genus k F : ℤ) - 1 ≤ E.degree := by omega
          have hdimE := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
            hF hex hhigh
          omega
        · have hcliff := two_mul_dim_le_degree_add_two hF hex hEdeg_nonneg (by omega)
          omega
    have hD₀dim : D₀.dim = A.dim :=
      dim_eq_of_linearlyEquivalent hF ((linearlyEquivalent_iff hF).mpr
        ⟨Units.mk0 _ hs₀, by simp [D₀]⟩)
    have hnot_all : ¬ ∀ v ∈ riemannRochSpace D₀, v ∈ (frobenius F p).fieldRange := by
      intro hall
      have hle := finrank_le_dim_of_forall_mem_fieldRange_frobenius hF p
        (D := D₀) (E := E)
        (fun P ↦ by rw [hEcoeff, mul_add_one]; exact Int.lt_mul_ediv_self_add hp_pos)
        le_rfl hall
      rw [← Divisor.dim_def, hD₀dim] at hle
      omega
    push Not at hnot_all
    obtain ⟨t_sep, ht_mem, ht_nfp⟩ := hnot_all
    have ht_mul_mem : t_sep * s₀ ∈ riemannRochSpace A := by
      by_cases ht0 : t_sep = 0
      · simp [ht0]
      · rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero ht0 hs₀)]
        intro P
        have h1 := (mem_riemannRochSpace_iff_neg_le_ord ht0).mp ht_mem P
        rw [P.ord_mul ht0 hs₀]
        have hP : D₀.coeff P = P.ord (s₀ : F) + A.coeff P := by
          rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
        omega
    let s_sep : riemannRochSpace A := ⟨t_sep * s₀, ht_mul_mem⟩
    let bad_c : Set k := {0} ∪ ⋃ P : ↥D₀.support, {c : k | s₁₀ + c • s_sep ∈ U P}
    have hbad_fin : bad_c.Finite :=
      (Set.finite_singleton (0 : k)).union
        (Set.finite_iUnion fun P ↦ (hU_sub s_sep P).finite)
    obtain ⟨c, hc_not⟩ := (Set.Infinite.sdiff Set.infinite_univ hbad_fin).nonempty
    have hc0 : c ≠ 0 := fun h ↦ hc_not.2 (Or.inl (Set.mem_singleton_iff.mpr h))
    have hs₁U : ∀ P : ↥D₀.support, s₁₀ + c • s_sep ∉ U P :=
      fun P hP ↦ hc_not.2 (Or.inr (Set.mem_iUnion.mpr ⟨P, hP⟩))
    have hs₁0 : (s₁₀ + c • s_sep : riemannRochSpace A).1 ≠ 0 := hs_div _ hs₁U
    have ht_nfp' : ((s₁₀ + c • s_sep : riemannRochSpace A).1 / s₀) ∉
        (frobenius F p).fieldRange := by
      intro hmem
      have hsub_mem : algebraMap k F c * t_sep ∈ (frobenius F p).fieldRange := by
        have heq : algebraMap k F c * t_sep =
            ((s₁₀ + c • s_sep : riemannRochSpace A).1 / s₀) - (s₁₀ : F) / s₀ := by
          change _ = ((s₁₀ : F) + c • (t_sep * (s₀ : F))) / s₀ - (s₁₀ : F) / s₀
          rw [Algebra.smul_def, add_div, ← mul_assoc, mul_div_cancel_right₀ _ hs₀,
            add_sub_cancel_left]
        rw [heq]
        exact (frobenius F p).fieldRange.sub_mem hmem ht₁₀
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hprime.out.pos
      have hc_mem : algebraMap k F c ∈ (frobenius F p).fieldRange :=
        ⟨algebraMap k F d, by simp [frobenius_def, ← map_pow, hd]⟩
      have hne : algebraMap k F c ≠ 0 := (map_ne_zero _).mpr hc0
      have ht_mem_fp : t_sep ∈ (frobenius F p).fieldRange := by
        simpa [mul_div_cancel_left₀ _ hne] using
          (frobenius F p).fieldRange.div_mem hsub_mem hc_mem
      exact ht_nfp ht_mem_fp
    obtain ⟨ht_t, ht_s⟩ :=
      hF.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius p ht_nfp'
    exact ⟨s₁₀ + c • s_sep, hs₁0, hdisj _ hs₁0 hs₁U, ht_t, ht_s⟩
  · have hs₁₀0 : (s₁₀ : F) ≠ 0 := hs_div s₁₀ hU
    obtain ⟨ht_t, ht_s⟩ :=
      hF.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius p ht₁₀
    exact ⟨s₁₀, hs₁₀0, hdisj s₁₀ hs₁₀0 hU, ht_t, ht_s⟩

private lemma exists_pencil_with_separating_ratio
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 1 ≤ genus k F) {A : Divisor k F} (hA : A.degree = 2 * (genus k F : ℤ)) :
    ∃ (s₀ s₁ : riemannRochSpace A) (hs₀ : (s₀ : F) ≠ 0) (hs₁ : (s₁ : F) ≠ 0),
      0 ≤ principal hF (Units.mk0 _ hs₀) + A ∧
      (principal hF (Units.mk0 _ hs₁) + A) ⊓ (principal hF (Units.mk0 _ hs₀) + A) = 0 ∧
      Transcendental k ((s₁ : F) / s₀) ∧
      Algebra.IsSeparable k⟮(s₁ : F) / s₀⟯ F := by
  classical
  have hAbpf : A.IsBasepointFree :=
    isBasepointFree_of_two_mul_genus_le_degree hF hex (by omega)
  have hAdim : A.dim = genus k F + 1 := by
    have h := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := A) (by omega)
    omega
  have hAne : riemannRochSpace A ≠ ⊥ :=
    (one_le_dim_iff_riemannRochSpace_ne_bot hF A).mp (by omega)
  obtain ⟨s₀val, hs₀A, hs₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAne
  let s₀ : riemannRochSpace A := ⟨s₀val, hs₀A⟩
  let D₀ : Divisor k F := principal hF (Units.mk0 (s₀ : F) hs₀) + A
  have hD₀0 : 0 ≤ D₀ := by
    rw [WeilDivisor.le_iff]
    intro P
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
    have := (mem_riemannRochSpace_iff_neg_le_ord hs₀).mp s₀.2 P
    dsimp only [s₀] at *
    omega
  have hD₀deg : D₀.degree = 2 * (genus k F : ℤ) := by
    rw [degree_add, degree_principal, hA, zero_add]
  have hD₀ne : D₀.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : D₀ = 0 := Finsupp.support_eq_empty.mp hemp
    rw [h0, degree_zero] at hD₀deg
    omega
  let U : ↥D₀.support → Submodule k (riemannRochSpace A) :=
    fun P ↦ (riemannRochSpace (A - WeilDivisor.ofPoint P.1)).submoduleOf (riemannRochSpace A)
  have hU_ne : ∀ P : ↥D₀.support, U P ≠ ⊤ := fun P htop ↦ by
    have hbp : A.IsBasepoint P.1 := by
      rw [isBasepoint_iff]
      exact le_antisymm (riemannRochSpace_mono (sub_le_self A (WeilDivisor.ofPoint_nonneg P.1)))
        (Submodule.submoduleOf_eq_top.mp htop)
    exact isBasepointFree_iff.mp hAbpf P.1 hbp
  obtain ⟨s₁₀, hs₁₀⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hU_ne
  have hs_div : ∀ s : riemannRochSpace A, (∀ P : ↥D₀.support, s ∉ U P) → (s : F) ≠ 0 :=
    fun s hs h0 ↦ by
      obtain ⟨P, hP⟩ := hD₀ne
      apply hs ⟨P, hP⟩
      rw [show s = 0 from Subtype.ext h0]
      exact zero_mem _
  have mk_disj : ∀ s₁ : riemannRochSpace A, (hs₁0 : (s₁ : F) ≠ 0) →
      (∀ P : ↥D₀.support, s₁ ∉ U P) →
      (principal hF (Units.mk0 _ hs₁0) + A) ⊓ D₀ = 0 := fun s₁ hs₁0 hs₁U ↦ by
    ext P
    rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_zero, min_eq_iff]
    have hD₁P : 0 ≤ (principal hF (Units.mk0 _ hs₁0) + A).coeff P := by
      rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
      have := (mem_riemannRochSpace_iff_neg_le_ord hs₁0).mp s₁.2 P
      omega
    by_cases hPD₀ : P ∈ D₀.support
    · left
      have hnot : (s₁ : F) ∉ riemannRochSpace (A - WeilDivisor.ofPoint P) := fun hmem ↦
        hs₁U ⟨P, hPD₀⟩ hmem
      have hord := ord_eq_neg_coeff_of_not_mem_sub_ofPoint s₁.2 hnot
      have h0 : (principal hF (Units.mk0 _ hs₁0) + A).coeff P = 0 := by
        rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0, hord, neg_add_cancel]
      exact ⟨h0, h0.symm ▸ WeilDivisor.coeff_nonneg hD₀0 P⟩
    · right
      have h0 : D₀.coeff P = 0 := Finsupp.notMem_support_iff.mp hPD₀
      exact ⟨h0, h0.symm ▸ hD₁P⟩
  have hU_sub : ∀ (s : riemannRochSpace A) (P : ↥D₀.support),
      {c : k | s₁₀ + c • s ∈ U P}.Subsingleton := by
    intro s P c₁ hc₁ c₂ hc₂
    by_contra hcne
    have hdiff : (c₁ - c₂) • s ∈ U P := by
      have heq : (c₁ - c₂) • s = (s₁₀ + c₁ • s) - (s₁₀ + c₂ • s) := by module
      exact heq ▸ (U P).sub_mem hc₁ hc₂
    have hs_mem : s ∈ U P := by
      have := (U P).smul_mem (c₁ - c₂)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcne), one_smul] at this
    exact hs₁₀ P (by simpa using (U P).sub_mem hc₁ ((U P).smul_mem c₁ hs_mem))
  obtain ⟨p, hp⟩ := ExpChar.exists F
  cases hp with
  | zero =>
    have hs₁₀0 : (s₁₀ : F) ≠ 0 := hs_div s₁₀ hs₁₀
    have hdisj := mk_disj s₁₀ hs₁₀0 hs₁₀
    have hnot_span : (s₁₀ : F) / s₀ ∉ Submodule.span k {(1 : F)} := by
      rintro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      rw [Algebra.smul_def, mul_one] at hc
      obtain ⟨P, hP⟩ := hD₀ne
      have hPpos : 0 < D₀.coeff P := by
        have := WeilDivisor.mem_support_iff.mp hP
        have := WeilDivisor.coeff_nonneg hD₀0 P
        omega
      have hD₁P : (principal hF (Units.mk0 _ hs₁₀0) + A).coeff P = 0 := by
        have := congrArg (fun D : Divisor k F ↦ D.coeff P) hdisj
        rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_zero, min_eq_iff] at this
        rcases this with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
      have hord_diff : P.ord ((s₁₀ : F) / s₀) = -D₀.coeff P := by
        rw [P.ord_div hs₁₀0 hs₀]
        have h1 : P.ord (s₁₀ : F) + A.coeff P = 0 := by
          simpa [WeilDivisor.coeff_add, coeff_principal] using hD₁P
        have h2 : P.ord (s₀ : F) + A.coeff P = D₀.coeff P := by
          dsimp only [D₀]
          rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
        dsimp only [s₀] at h2 ⊢
        omega
      rw [← hc, P.ord_algebraMap] at hord_diff
      dsimp only [D₀] at hord_diff hPpos
      omega
    have ht := hex.transcendental_of_notMem_span_one hnot_span
    have _ : FiniteDimensional k⟮(s₁₀ : F) / s₀⟯ F := hF.finiteDimensional_adjoin ht
    exact ⟨s₀, s₁₀, hs₀, hs₁₀0, hD₀0, hdisj, ht, inferInstance⟩
  | @prime _ hprime _ =>
    have _ : Fact p.Prime := ⟨hprime⟩
    obtain ⟨s₁, hs₁, hdisj, ht_t, ht_s⟩ :=
      exists_separating_ratio_of_prime_char hF hex hg hA hs₀ s₁₀ p U hs₁₀ mk_disj hs_div hU_sub
    exact ⟨s₀, s₁, hs₀, hs₁, hD₀0, hdisj, ht_t, ht_s⟩

private lemma coeff_principal_add_of_unramified
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {A : Divisor k F} {s₀ s₁ : riemannRochSpace A}
    {hs₀ : (s₀ : F) ≠ 0} {hs₁ : (s₁ : F) ≠ 0}
    (hD₀0 : 0 ≤ principal hF (Units.mk0 _ hs₀) + A)
    (hdisj₁₀ : (principal hF (Units.mk0 _ hs₁) + A) ⊓
      (principal hF (Units.mk0 _ hs₀) + A) = 0)
    (ht_trans : Transcendental k ((s₁ : F) / s₀))
    {c₀ : k} {f_val : Place k F → k}
    (hf_val : ∀ P : Place k F, ∀ h : ((s₁ : F) / s₀) ∈ P.integers,
      f_val P = P.evalAtRational (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) ⟨_, h⟩)
    (bad : Finset k)
    (hbad_mem : ∀ P : Place k F,
      Place.ramificationIdx (k' := k) ↥k⟮(s₁ : F) / s₀⟯ P ≠ 1 → f_val P ∈ bad)
    (hc₀_bad : c₀ ∉ bad) :
    let u₀ : riemannRochSpace A := s₁ - c₀ • s₀
    ∀ hu₀ : (u₀ : F) ≠ 0, ∀ P ∈ (principal hF (Units.mk0 _ hu₀) + A).support,
      (principal hF (Units.mk0 _ hu₀) + A).coeff P = 1 := by
  classical
  let t : F := (s₁ : F) / s₀
  let D₀ : Divisor k F := principal hF (Units.mk0 (s₀ : F) hs₀) + A
  have hP1 : ∀ P : Place k F, P.degree = 1 :=
    fun P ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have ht_fin : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin ht_trans
  have hKt : IsFunctionField k ↥k⟮t⟯ := ht_trans.isFunctionField_adjoin
  intro u₀ hu₀ P hP
  have hdiv_nonneg : 0 ≤ principal hF (Units.mk0 _ hu₀) + A := by
    rw [WeilDivisor.le_iff]
    intro Q
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
    have := (mem_riemannRochSpace_iff_neg_le_ord hu₀).mp u₀.2 Q
    omega
  have hPpos : 0 < (principal hF (Units.mk0 _ hu₀) + A).coeff P := by
    have := WeilDivisor.mem_support_iff.mp hP
    have := WeilDivisor.coeff_nonneg hdiv_nonneg P
    omega
  have hnotD₀ : P ∉ D₀.support := by
    intro hPD₀
    have hD₀P : 0 < D₀.coeff P := by
      have h1 := WeilDivisor.mem_support_iff.mp hPD₀
      have h2 := WeilDivisor.coeff_nonneg hD₀0 P
      dsimp only [D₀] at h1 ⊢
      omega
    dsimp only [D₀] at hD₀P
    have hD₁P : (principal hF (Units.mk0 _ hs₁) + A).coeff P = 0 := by
      have := congrArg (fun D : Divisor k F ↦ D.coeff P) hdisj₁₀
      rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_zero, min_eq_iff] at this
      rcases this with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
    have hs₁ord : P.ord (s₁ : F) = -A.coeff P := by
      rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at hD₁P
      omega
    have hs₀ord : -A.coeff P < P.ord (s₀ : F) := by
      rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at hD₀P
      omega
    have hord_u₀ : P.ord (u₀ : F) = -A.coeff P := by
      by_cases hc : c₀ = 0
      · simpa [u₀, hc] using hs₁ord
      · have hne_ord : P.ord (s₁ : F) ≠ P.ord (-(c₀ • (s₀ : F))) := by
          rw [P.ord_neg, Algebra.smul_def, P.ord_mul ((map_ne_zero _).mpr hc) hs₀,
            P.ord_algebraMap c₀, zero_add]
          omega
        have hmin := P.ord_add_eq_min_of_ord_ne hs₁
          (neg_ne_zero.mpr (smul_ne_zero hc hs₀)) hne_ord
        rw [P.ord_neg, Algebra.smul_def, P.ord_mul ((map_ne_zero _).mpr hc) hs₀,
          P.ord_algebraMap c₀, zero_add] at hmin
        have hsub : (u₀ : F) = (s₁ : F) + -(algebraMap k F c₀ * (s₀ : F)) := by
          simp [u₀, sub_eq_add_neg, Algebra.smul_def]
        rw [hsub, hmin, hs₁ord]
        omega
    rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0, hord_u₀, neg_add_cancel] at hPpos
    omega
  have hout : (principal hF (Units.mk0 _ hu₀) + A).coeff P = P.ord (t - algebraMap k F c₀) := by
    have h0 : D₀.coeff P = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnotD₀)
    dsimp only [D₀] at h0
    have hs₀ord : P.ord (s₀ : F) = -A.coeff P := by
      rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at h0
      omega
    have hdiv : t - algebraMap k F c₀ = (u₀ : F) / s₀ := by
      simp [t, u₀, Algebra.smul_def, sub_div, mul_div_cancel_right₀ _ hs₀]
    rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0, hdiv, P.ord_div hu₀ hs₀, hs₀ord]
    omega
  have hord_pos : 0 < P.ord (t - algebraMap k F c₀) := hout ▸ hPpos
  have hsub_ne : t - algebraMap k F c₀ ≠ 0 :=
    sub_ne_zero.mpr fun (h : t = algebraMap k F c₀) ↦
      ht_trans (show IsAlgebraic k t from h ▸ isAlgebraic_algebraMap c₀)
  have hlt : P.valuation (t - algebraMap k F c₀) < 1 :=
    (P.valuation_lt_one_iff_ord_pos hsub_ne).mpr hord_pos
  have ht_int : t ∈ P.integers := by
    rw [Place.mem_integers_iff, show t = (t - algebraMap k F c₀) + algebraMap k F c₀ by ring]
    refine (P.valuation.map_add _ _).trans (max_le hlt.le ?_)
    by_cases hc : c₀ = 0
    · simp [hc]
    · exact (P.isTrivialOn.eq_one c₀ hc).le
  have hev : P.evalAtRational (hP1 P) ⟨t, ht_int⟩ = c₀ :=
    (P.evalAtRational_eq_iff_valuation_sub_lt_one (hP1 P) ⟨t, ht_int⟩ c₀).mpr hlt
  have hP_unram : Place.ramificationIdx (k' := k) ↥k⟮t⟯ P = 1 := by
    by_contra hne
    exact hc₀_bad ((hf_val P ht_int).trans hev ▸ hbad_mem P hne)
  let y₀ : ↥k⟮t⟯ :=
    ⟨t - algebraMap k F c₀,
      sub_mem (IntermediateField.mem_adjoin_simple_self k t)
        (IntermediateField.algebraMap_mem _ c₀)⟩
  have hy₀_top : k⟮y₀⟯ = ⊤ := by
    rw [eq_top_iff, ← IntermediateField.adjoin_adjoinSimple_gen_eq_top t,
      IntermediateField.adjoin_simple_le_iff]
    have hgen : IntermediateField.AdjoinSimple.gen k t = y₀ + algebraMap k ↥k⟮t⟯ c₀ := by
      ext
      simp [y₀]
    rw [hgen]
    exact add_mem (IntermediateField.mem_adjoin_simple_self k y₀)
      (IntermediateField.algebraMap_mem _ c₀)
  have hfin1 : Module.finrank k⟮y₀⟯ ↥k⟮t⟯ = 1 :=
    IntermediateField.finrank_eq_one_iff_eq_top.mpr hy₀_top
  let P₀ : Place k ↥k⟮t⟯ := P.restrict k ↥k⟮t⟯
  have hord_eq : P.ord (t - algebraMap k F c₀) = P₀.ord y₀ := by
    have h := Place.ord_algebraMap_restrict (k := k) (F := ↥k⟮t⟯) (k' := k) (F' := F) P y₀
    rw [hP_unram, Nat.cast_one, one_mul] at h
    exact h
  have hP₀pos : 0 < P₀.ord y₀ := hord_eq ▸ hord_pos
  have _ : FiniteDimensional k⟮y₀⟯ ↥k⟮t⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap ↥k⟮y₀⟯ ↥k⟮t⟯)
      fun x ↦ ⟨⟨x, hy₀_top.symm ▸ trivial⟩, rfl⟩
  have hsum := Place.sum_ord_mul_degree_le_finrank (x := y₀) (S := {P₀}) (by simpa using hP₀pos)
  rw [Finset.sum_singleton, hfin1, Nat.cast_one] at hsum
  have hP₀deg : (1 : ℤ) ≤ P₀.degree := by
    exact_mod_cast P₀.one_le_degree_of_isFunctionField hKt
  have hP₀ord1 : P₀.ord y₀ = 1 := by nlinarith
  rw [hout, hord_eq, hP₀ord1]

/-- **Squarefree basepoint-free pencil over an algebraically closed base field**:
if `IsAlgClosed k`, `1 ≤ genus k F`, and `A.degree = 2 * genus k F`, then `L(A)` admits a pair of
nonzero sections `u₀, u₁` with disjoint effective zero divisors and `2 * genus k F` distinct
simple zeros for `u₀`. -/
theorem exists_squarefree_pencil_of_isAlgClosed
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 1 ≤ genus k F) {A : Divisor k F} (hA : A.degree = 2 * (genus k F : ℤ)) :
    ∃ (u₀ u₁ : riemannRochSpace A) (hu₀ : (u₀ : F) ≠ 0) (hu₁ : (u₁ : F) ≠ 0)
      (S₀ : Finset (Place k F)),
      (principal hF (Units.mk0 _ hu₀) + A) ⊓ (principal hF (Units.mk0 _ hu₁) + A) = 0 ∧
        principal hF (Units.mk0 _ hu₀) + A = ∑ P ∈ S₀, WeilDivisor.ofPoint P ∧
          S₀.card = 2 * genus k F := by
  classical
  have hP1 : ∀ P : Place k F, P.degree = 1 :=
    fun P ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  obtain ⟨s₀, s₁, hs₀, hs₁, hD₀0, hdisj₁₀, ht_trans, ht_sep⟩ :=
    exists_pencil_with_separating_ratio hF hex hg hA
  let t : F := (s₁ : F) / s₀
  have ht_fin : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin ht_trans
  have hKt : IsFunctionField k ↥k⟮t⟯ := ht_trans.isFunctionField_adjoin
  have hS_ram : {P : Place k F | Place.ramificationIdx (k' := k) ↥k⟮t⟯ P ≠ 1}.Finite :=
    Place.finite_setOf_ramificationIdx_ne_one (k := k) (k' := k) (F := ↥k⟮t⟯) (F' := F) hKt
  let f_val : Place k F → k :=
    fun P ↦ if h : t ∈ P.integers then P.evalAtRational (hP1 P) ⟨t, h⟩ else 0
  let bad : Finset k := hS_ram.toFinset.image f_val
  obtain ⟨c₀, hc₀_not⟩ := (Set.Infinite.sdiff Set.infinite_univ bad.finite_toSet).nonempty
  obtain ⟨c₁, hc₁_not⟩ :=
    (Set.Infinite.sdiff Set.infinite_univ (insert c₀ bad).finite_toSet).nonempty
  have hc₀_bad : c₀ ∉ bad := fun h ↦ hc₀_not.2 (Finset.mem_coe.mpr h)
  have hc₁_ne : c₁ ≠ c₀ := fun h ↦
    hc₁_not.2 (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self c₀ bad))
  let u₀ : riemannRochSpace A := s₁ - c₀ • s₀
  let u₁ : riemannRochSpace A := s₁ - c₁ • s₀
  have hu_ne : ∀ c : k, ((s₁ - c • s₀ : riemannRochSpace A) : F) ≠ 0 := fun c h0 ↦ by
    have hEq : (s₁ : F) = algebraMap k F c * s₀ := by
      have := sub_eq_zero.mp h0
      simpa [Algebra.smul_def] using this
    have ht_eq : t = algebraMap k F c := by simp [t, hEq, mul_div_cancel_right₀ _ hs₀]
    exact ht_trans (show IsAlgebraic k t from ht_eq ▸ isAlgebraic_algebraMap c)
  have hu₀ : (u₀ : F) ≠ 0 := hu_ne c₀
  have hu₁ : (u₁ : F) ≠ 0 := hu_ne c₁
  have hu_div_nonneg : ∀ (u : riemannRochSpace A) (hu : (u : F) ≠ 0),
      0 ≤ principal hF (Units.mk0 _ hu) + A := fun u hu ↦ by
    rw [WeilDivisor.le_iff]
    intro P
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
    have := (mem_riemannRochSpace_iff_neg_le_ord hu).mp u.2 P
    omega
  let D₀ : Divisor k F := principal hF (Units.mk0 _ hs₀) + A
  have hu_out : ∀ (c : k) {P : Place k F}, P ∉ D₀.support →
      (principal hF (Units.mk0 _ (hu_ne c)) + A).coeff P = P.ord (t - algebraMap k F c) := by
    intro c P hPD₀
    have h0 : D₀.coeff P = 0 := Finsupp.notMem_support_iff.mp (by simpa using hPD₀)
    dsimp only [D₀] at h0
    have hs₀ord : P.ord (s₀ : F) = -A.coeff P := by
      rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at h0
      omega
    have hdiv : t - algebraMap k F c = ((s₁ - c • s₀ : riemannRochSpace A) : F) / s₀ := by
      simp [t, Algebra.smul_def, sub_div, mul_div_cancel_right₀ _ hs₀]
    rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0, hdiv,
      P.ord_div (hu_ne c) hs₀, hs₀ord]
    omega
  have hdisj_u : (principal hF (Units.mk0 _ hu₀) + A) ⊓
      (principal hF (Units.mk0 _ hu₁) + A) = 0 := by
    ext P
    rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_zero, min_eq_iff]
    have h0' := (WeilDivisor.le_iff.mp (hu_div_nonneg u₀ hu₀)) P
    have h1' := (WeilDivisor.le_iff.mp (hu_div_nonneg u₁ hu₁)) P
    simp only [WeilDivisor.coeff_zero] at h0' h1'
    by_cases hPD₀ : P ∈ D₀.support
    · have hD₀P : 0 < D₀.coeff P := by
        have h1 := WeilDivisor.mem_support_iff.mp hPD₀
        have h2 := WeilDivisor.coeff_nonneg hD₀0 P
        dsimp only [D₀] at h1 ⊢
        omega
      dsimp only [D₀] at hD₀P
      have hD₁P : (principal hF (Units.mk0 _ hs₁) + A).coeff P = 0 := by
        have := congrArg (fun D : Divisor k F ↦ D.coeff P) hdisj₁₀
        rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_zero, min_eq_iff] at this
        rcases this with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
      have hs₁ord : P.ord (s₁ : F) = -A.coeff P := by
        rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at hD₁P
        omega
      have hs₀ord : -A.coeff P < P.ord (s₀ : F) := by
        rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at hD₀P
        omega
      have hord : P.ord (u₀ : F) = -A.coeff P := by
        by_cases hc : c₀ = 0
        · simpa [u₀, hc] using hs₁ord
        · have hne_ord : P.ord (s₁ : F) ≠ P.ord (-(c₀ • (s₀ : F))) := by
            rw [P.ord_neg, Algebra.smul_def, P.ord_mul ((map_ne_zero _).mpr hc) hs₀,
              P.ord_algebraMap c₀, zero_add]
            omega
          have hmin := P.ord_add_eq_min_of_ord_ne hs₁
            (neg_ne_zero.mpr (smul_ne_zero hc hs₀)) hne_ord
          rw [P.ord_neg, Algebra.smul_def, P.ord_mul ((map_ne_zero _).mpr hc) hs₀,
            P.ord_algebraMap c₀, zero_add] at hmin
          have hsub : (u₀ : F) = (s₁ : F) + -(algebraMap k F c₀ * (s₀ : F)) := by
            simp [u₀, sub_eq_add_neg, Algebra.smul_def]
          rw [hsub, hmin, hs₁ord]
          omega
      left
      rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0, hord, neg_add_cancel]
      exact ⟨rfl, h1'⟩
    · by_cases hc0pos : 0 < (principal hF (Units.mk0 _ hu₀) + A).coeff P
      · right
        have hc1_zero : (principal hF (Units.mk0 _ hu₁) + A).coeff P = 0 := by
          by_contra hc1pos
          have hc1pos' : 0 < (principal hF (Units.mk0 _ hu₁) + A).coeff P := by omega
          rw [hu_out c₀ hPD₀] at hc0pos
          rw [hu_out c₁ hPD₀] at hc1pos'
          have hne0 : t - algebraMap k F c₀ ≠ 0 :=
            sub_ne_zero.mpr fun (h : t = algebraMap k F c₀) ↦
              ht_trans (show IsAlgebraic k t from h ▸ isAlgebraic_algebraMap c₀)
          have hne1 : t - algebraMap k F c₁ ≠ 0 :=
            sub_ne_zero.mpr fun (h : t = algebraMap k F c₁) ↦
              ht_trans (show IsAlgebraic k t from h ▸ isAlgebraic_algebraMap c₁)
          have hlt0 : P.valuation (t - algebraMap k F c₀) < 1 :=
            (P.valuation_lt_one_iff_ord_pos hne0).mpr hc0pos
          have hlt1 : P.valuation (t - algebraMap k F c₁) < 1 :=
            (P.valuation_lt_one_iff_ord_pos hne1).mpr hc1pos'
          have hdiff : algebraMap k F (c₁ - c₀) =
              (t - algebraMap k F c₀) - (t - algebraMap k F c₁) := by
            rw [map_sub]
            ring
          have hlt_diff : P.valuation (algebraMap k F (c₁ - c₀)) < 1 := by
            rw [hdiff]
            exact (P.valuation.map_sub _ _).trans_lt (max_lt hlt0 hlt1)
          have h1_diff : P.valuation (algebraMap k F (c₁ - c₀)) = 1 :=
            P.isTrivialOn.eq_one _ (sub_ne_zero.mpr hc₁_ne)
          exact (lt_irrefl _) (h1_diff ▸ hlt_diff)
        exact ⟨hc1_zero, hc1_zero.symm ▸ h0'⟩
      · left
        have ha0 : (principal hF (Units.mk0 _ hu₀) + A).coeff P = 0 := by omega
        exact ⟨ha0, ha0.symm ▸ h1'⟩
  have hsq : ∀ P ∈ (principal hF (Units.mk0 _ hu₀) + A).support,
      (principal hF (Units.mk0 _ hu₀) + A).coeff P = 1 :=
    coeff_principal_add_of_unramified hF hD₀0 hdisj₁₀ ht_trans
      (fun P h ↦ by dsimp only [f_val, t]; split_ifs; rfl) bad
      (fun P hne ↦ Finset.mem_image_of_mem f_val (hS_ram.mem_toFinset.mpr hne)) hc₀_bad hu₀
  let S₀ := (principal hF (Units.mk0 _ hu₀) + A).support
  have hS₀_eq : principal hF (Units.mk0 _ hu₀) + A = ∑ P ∈ S₀, WeilDivisor.ofPoint P := by
    ext Q
    have hrhs : (∑ P ∈ S₀, WeilDivisor.ofPoint P).coeff Q =
        ∑ P ∈ S₀, (WeilDivisor.ofPoint P).coeff Q := by
      rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
      rfl
    change (principal hF (Units.mk0 _ hu₀) + A).coeff Q =
      (∑ P ∈ S₀, WeilDivisor.ofPoint P).coeff Q
    rw [hrhs]
    by_cases hQ : Q ∈ S₀
    · rw [Finset.sum_eq_single Q (fun P _ hPQ ↦ WeilDivisor.coeff_ofPoint_of_ne hPQ.symm)
        (fun h ↦ absurd hQ h), WeilDivisor.coeff_ofPoint_self]
      exact hsq Q hQ
    · rw [Finset.sum_eq_zero fun P hP ↦
        WeilDivisor.coeff_ofPoint_of_ne (fun (h : Q = P) ↦ hQ (h ▸ hP))]
      exact Finsupp.notMem_support_iff.mp hQ
  have hS₀_card : S₀.card = 2 * genus k F := by
    have hdeg1 : (principal hF (Units.mk0 _ hu₀) + A).degree = 2 * (genus k F : ℤ) := by
      rw [degree_add, degree_principal, hA, zero_add]
    have hdeg2 : Divisor.degree (∑ P ∈ S₀, WeilDivisor.ofPoint P) = (S₀.card : ℤ) := by
      rw [map_sum]
      simp only [Divisor.degree_ofPoint, hP1, Nat.cast_one, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hS₀_eq, hdeg2] at hdeg1
    omega
  exact ⟨u₀, u₁, hu₀, hu₁, S₀, hdisj_u, hS₀_eq, hS₀_card⟩

end SquarefreePencil

end TauCeti.Divisor
