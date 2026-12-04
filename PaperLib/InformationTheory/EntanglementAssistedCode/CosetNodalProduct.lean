module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
public import PaperLib.InformationTheory.EntanglementAssistedCode.HullDimensionGRS
import Mathlib.Tactic.LinearCombination

/-!
# Barycentric Nodal Products on Additive Subspace Cosets and Multiplicative Subgroup Cosets

This module computes explicit barycentric nodal weights `grsNodalUnit` on structured algebraic
evaluation loci over finite fields:
1. Full finite-field evaluation loci `α : ι ≃ F` (`grsNodalUnit = -1`).
2. Unions of additive `F`-subspace cosets `W + β_b • η` in an extension `K / F`, together with
   even-degree squareness of the scale factor `subspaceCosetScale`.
3. Multiplicative subgroups `G ≤ Kˣ` and zero-adjoined multiplicative subgroups `Option G`.
4. Unions of multiplicative subgroup cosets `β_b G` and zero-adjoined coset unions `Option (κ × G)`,
   together with existence of coset configurations fixed by a quadratic involution `σ`.

## Main declarations

* `TauCeti.LinearCode.subspaceCosetLocus`: evaluation locus `(b, w) ↦ (w : K) + β b • η` on `κ × W`.
* `TauCeti.LinearCode.subspaceCosetScale`: the uniform coset nodal scale factor
  `(∏ h ∈ univ.erase 0, (h : K)) * (∏ g : W, (η - (g : K))) ^ (t - 1)`.
* `TauCeti.LinearCode.mulSubgroupZeroLocus`: zero-adjoined multiplicative subgroup locus on
  `Option G`.
* `TauCeti.LinearCode.mulCosetLocus`: multiplicative coset locus `(b, g) ↦ (β b : E) * (g : E)` on
  `κ × G`.
* `TauCeti.LinearCode.mulCosetZeroLocus`: zero-adjoined multiplicative coset locus on
  `Option (κ × G)`.

* `TauCeti.LinearCode.grsNodalUnit_equiv_eq_neg_one`: on `α : ι ≃ F`, `grsNodalUnit _ i = -1`.
* `TauCeti.LinearCode.grsNodalUnit_subspaceCosetLocus` and
  `TauCeti.LinearCode.subspaceCosetScale_mul_grsNodalUnit`: explicit nodal weights on additive
  subspace cosets and `Fˣ`-rationality of `subspaceCosetScale * u_i`.
* `TauCeti.LinearCode.isSquare_subspaceCosetScale`: squareness of `subspaceCosetScale` in odd-length
  even-degree extensions.
* `TauCeti.LinearCode.grsNodalUnit_mulCosetLocus` and
  `TauCeti.LinearCode.grsNodalUnit_mulCosetZeroLocus_some` and
  `TauCeti.LinearCode.grsNodalUnit_mulCosetZeroLocus_none`: explicit nodal weights on multiplicative
  coset unions and zero-adjoined coset unions.
-/

public section

noncomputable section

namespace TauCeti

namespace LinearCode

open Module Polynomial

/-! ### 1. Full Finite-Field Nodal Weights -/

section FullField

/-- On any finite field `F`, if `α : ι ≃ F` enumerates every element of `F` once, then every
barycentric nodal weight equals `-1`. -/
theorem grsNodalUnit_equiv_eq_neg_one {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    (α : ι ≃ F) (i : ι) :
    (grsNodalUnit α.injective i : F) = -1 := by
  classical
  let _ := Fintype.ofFinite F
  have hprod_F : ∏ j ∈ Finset.univ.erase i, (α i - α j) = -1 := by
    have h1 : ∏ j ∈ Finset.univ.erase i, (α i - α j) =
        ∏ x ∈ Finset.univ.erase (α i), (α i - x) := by
      refine Finset.prod_bij (fun j _ ↦ α j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        rw [Finset.mem_erase] at hj ⊢
        exact ⟨fun h ↦ hj.1 (α.injective h.symm |>.symm), Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h
        exact α.injective h
      · intro x hx
        rw [Finset.mem_erase] at hx
        refine ⟨α.symm x, ?_, α.apply_symm_apply x⟩
        rw [Finset.mem_erase]
        exact ⟨fun h ↦ hx.1 (by rw [← h, α.apply_symm_apply]), Finset.mem_univ _⟩
    have h2 : ∏ x ∈ Finset.univ.erase (α i), (α i - x) =
        ∏ y ∈ Finset.univ.erase (0 : F), y := by
      refine Finset.prod_bij (fun x _ ↦ α i - x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        rw [Finset.mem_erase] at hx ⊢
        exact ⟨sub_ne_zero.mpr hx.1.symm, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ h
        exact sub_right_inj.mp h
      · intro y hy
        rw [Finset.mem_erase] at hy
        refine ⟨α i - y, ?_, by ring⟩
        rw [Finset.mem_erase]
        exact ⟨fun h ↦ hy.1 (sub_eq_self.mp h), Finset.mem_univ _⟩
    have h3 : ∏ y ∈ Finset.univ.erase (0 : F), y = ∏ u : Fˣ, (u : F) := by
      symm
      refine Finset.prod_bij (fun (u : Fˣ) _ ↦ (u : F)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro u _
        exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h
        exact Units.ext h
      · intro y hy
        rw [Finset.mem_erase] at hy
        exact ⟨Units.mk0 y hy.1, Finset.mem_univ _, rfl⟩
    have h4 : ∏ u : Fˣ, (u : F) = -1 := by
      simpa only [map_prod, Units.coeHom_apply, Units.val_neg, Units.val_one] using
        congrArg (Units.coeHom F) (FiniteField.prod_univ_units_id_eq_neg_one (K := F))
    exact h1.trans (h2.trans (h3.trans h4))
  rw [coe_grsNodalUnit, Finset.prod_inv_distrib, hprod_F, inv_neg, inv_one]

end FullField

/-! ### 2. Additive Subspace Coset Loci and Nodal Weights -/

section SubspaceCosets

variable {F K κ : Type*} [Field F] [Field K] [Algebra F K]

/-- Evaluation locus `(b, w) ↦ (w : K) + β b • η` indexing the disjoint union of `|κ|` affine cosets
`W + β_b η` of an `F`-subspace `W ≤ K`. -/
def subspaceCosetLocus (W : Submodule F K) (η : K) (β : κ → F) (p : κ × W) : K :=
  (p.2 : K) + β p.1 • η

/-- Defining formula for `subspaceCosetLocus`. -/
theorem subspaceCosetLocus_def (W : Submodule F K) (η : K) (β : κ → F) (p : κ × W) :
    subspaceCosetLocus W η β p = (p.2 : K) + β p.1 • η := by
  rfl

/-- Evaluation of `subspaceCosetLocus` on `(b, w)`. -/
@[simp, grind =]
theorem subspaceCosetLocus_apply (W : Submodule F K) (η : K) (β : κ → F) (b : κ) (w : W) :
    subspaceCosetLocus W η β (b, w) = (w : K) + β b • η := by
  rfl

/-- `subspaceCosetLocus W η β` is injective whenever `η ∉ W` and `β` is injective. -/
theorem injective_subspaceCosetLocus {W : Submodule F K} {η : K} (hη : η ∉ W)
    {β : κ → F} (hβ : Function.Injective β) :
    Function.Injective (subspaceCosetLocus W η β) := by
  rintro ⟨b₁, w₁⟩ ⟨b₂, w₂⟩ h
  simp only [subspaceCosetLocus_apply] at h
  have hb : b₁ = b₂ := by
    by_contra hne
    have hdiff_ne : β b₁ - β b₂ ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hne (hβ heq))
    have hsmul : (β b₁ - β b₂) • η = (w₂ : K) - (w₁ : K) := by
      rw [sub_smul]
      linear_combination h
    have hmem : (β b₁ - β b₂) • η ∈ W := hsmul ▸ W.sub_mem w₂.2 w₁.2
    have hη_mem : η ∈ W := by
      have := W.smul_mem (β b₁ - β b₂)⁻¹ hmem
      rwa [inv_smul_smul₀ hdiff_ne] at this
    exact hη hη_mem
  subst hb
  have hw : (w₁ : K) = (w₂ : K) := by linear_combination h
  exact Prod.ext rfl (Subtype.ext hw)

/-- The uniform coset nodal scale factor
`ε = (∏ h ∈ univ.erase 0, (h : K)) * (∏ g : W, (η - (g : K))) ^ (t - 1)` associated with `t`
cosets of a finite `F`-subspace `W ≤ K` shifted along `η`. -/
def subspaceCosetScale (W : Submodule F K) [Fintype W] [DecidableEq W] (η : K) (t : ℕ) : K :=
  (∏ h ∈ Finset.univ.erase (0 : W), (h : K)) * (∏ g : W, (η - (g : K))) ^ (t - 1)

/-- Defining formula for `subspaceCosetScale`. -/
theorem subspaceCosetScale_def (W : Submodule F K) [Fintype W] [DecidableEq W] (η : K) (t : ℕ) :
    subspaceCosetScale W η t =
      (∏ h ∈ Finset.univ.erase (0 : W), (h : K)) * (∏ g : W, (η - (g : K))) ^ (t - 1) := by
  rfl

/-- `subspaceCosetScale W η t` is nonzero whenever `η ∉ W`. -/
theorem subspaceCosetScale_ne_zero {W : Submodule F K} [Fintype W] [DecidableEq W] {η : K}
    (hη : η ∉ W) (t : ℕ) :
    subspaceCosetScale W η t ≠ 0 := by
  rw [subspaceCosetScale_def]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun h hh ↦ ?_)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun g _ ↦ ?_))
  · exact Submodule.coe_eq_zero.not.mpr (Finset.mem_erase.mp hh).1
  · exact sub_ne_zero.mpr fun heq ↦ hη (heq ▸ g.2)

/-- Product of differences across a distinct affine coset `W + β_j η`: for any `c : F` and `ξ : W`,
`∏ γ : W, ((ξ : K) - (γ : K) + c • η) = c • ∏ g : W, (η - (g : K))`. -/
theorem prod_subspace_shift_smul [Finite F] (W : Submodule F K) [Fintype W]
    (ξ : W) (c : F) (η : K) :
    ∏ γ : W, ((ξ : K) - (γ : K) + c • η) = c • ∏ g : W, (η - (g : K)) := by
  have hbij : ∏ γ : W, ((ξ : K) - (γ : K) + c • η) = ∏ g : W, (c • η - (g : K)) := by
    refine Finset.prod_bij (fun γ _ ↦ γ - ξ) (fun _ _ ↦ Finset.mem_univ _)
      (fun γ₁ _ γ₂ _ h ↦ sub_left_inj.mp h)
      (fun g _ ↦ ⟨g + ξ, Finset.mem_univ _, add_sub_cancel_right g ξ⟩)
      fun γ _ ↦ ?_
    rw [Submodule.coe_sub]
    ring
  have heval (x : K) : W.subspacePolynomial.eval x = ∏ g : W, (x - (g : K)) := by
    rw [W.subspacePolynomial_eq_prod, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun g _ ↦ by simp
  rw [hbij, ← heval (c • η), W.eval_subspacePolynomial_smul, heval η]

/-- **Explicit nodal weight formula on additive subspace cosets**: for `(b, ξ) : κ × W` with
`η ∉ W` and `β : κ → F` injective,
`u_{(b, ξ)} = (∏_{h ≠ 0} h⁻¹) * (∏_{g ∈ W} (η - g)) ^ (1 - |κ| : ℤ) * ∏_{j ≠ b} (β_b - β_j)⁻¹`. -/
theorem grsNodalUnit_subspaceCosetLocus [Finite F] [Fintype κ] [DecidableEq κ]
    {W : Submodule F K} [Fintype W]
    [DecidableEq W] {η : K} (hη : η ∉ W) {β : κ → F} (hβ : Function.Injective β)
    (b : κ) (ξ : W) :
    (grsNodalUnit (injective_subspaceCosetLocus hη hβ) (b, ξ) : K) =
      (∏ h ∈ Finset.univ.erase (0 : W), (h : K)⁻¹) *
        (∏ g : W, (η - (g : K))) ^ (1 - (Fintype.card κ : ℤ)) *
        (∏ j ∈ Finset.univ.erase b, (algebraMap F K (β b - β j))⁻¹) := by
  have hcard_pos : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨b⟩
  have hsplit : (Finset.univ.erase (b, ξ) : Finset (κ × W)) =
      ({b} : Finset κ) ×ˢ (Finset.univ.erase ξ) ∪
        (Finset.univ.erase b) ×ˢ (Finset.univ : Finset W) := by
    ext ⟨j, γ⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton]
    by_cases hj : j = b
    · subst hj
      simp
    · simp [hj]
  have hdisj : Disjoint
      (({b} : Finset κ) ×ˢ (Finset.univ.erase ξ))
      ((Finset.univ.erase b) ×ˢ (Finset.univ : Finset W)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hb1 : p.1 = b := Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1
    exact (Finset.mem_erase.mp (Finset.mem_product.mp hp₂).1).1 hb1
  have hsame : ∏ γ ∈ Finset.univ.erase ξ,
      (subspaceCosetLocus W η β (b, ξ) - subspaceCosetLocus W η β (b, γ)) =
      ∏ h ∈ Finset.univ.erase (0 : W), (h : K) := by
    refine Finset.prod_bij (fun γ _ ↦ ξ - γ) ?_ ?_ ?_ ?_
    · intro γ hγ
      rw [Finset.mem_erase] at hγ ⊢
      exact ⟨sub_ne_zero.mpr hγ.1.symm, Finset.mem_univ _⟩
    · intro γ₁ _ γ₂ _ h
      exact sub_right_inj.mp h
    · intro h hh
      rw [Finset.mem_erase] at hh
      refine ⟨ξ - h, ?_, by abel⟩
      rw [Finset.mem_erase]
      exact ⟨fun heq ↦ hh.1 (sub_eq_self.mp heq), Finset.mem_univ _⟩
    · intro γ _
      simp only [subspaceCosetLocus_apply, Submodule.coe_sub]
      ring
  have hother : ∏ j ∈ Finset.univ.erase b, ∏ γ : W,
      (subspaceCosetLocus W η β (b, ξ) - subspaceCosetLocus W η β (j, γ)) =
      (∏ g : W, (η - (g : K))) ^ (Fintype.card κ - 1) *
        ∏ j ∈ Finset.univ.erase b, algebraMap F K (β b - β j) := by
    have hinner (j : κ) : ∏ γ : W,
        (subspaceCosetLocus W η β (b, ξ) - subspaceCosetLocus W η β (j, γ)) =
        algebraMap F K (β b - β j) * ∏ g : W, (η - (g : K)) := by
      have hrew : ∀ γ : W, subspaceCosetLocus W η β (b, ξ) - subspaceCosetLocus W η β (j, γ) =
          (ξ : K) - (γ : K) + (β b - β j) • η := fun γ ↦ by
        simp only [subspaceCosetLocus_apply, sub_smul]
        ring
      simp_rw [hrew]
      rw [prod_subspace_shift_smul W ξ (β b - β j) η, Algebra.smul_def]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, mul_comm]
  have hzpow : ((∏ g : W, (η - (g : K))) ^ (Fintype.card κ - 1))⁻¹ =
      (∏ g : W, (η - (g : K))) ^ (1 - (Fintype.card κ : ℤ)) := by
    have hexp : (1 - (Fintype.card κ : ℤ)) = -((Fintype.card κ - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  rw [coe_grsNodalUnit, Finset.prod_inv_distrib, hsplit, Finset.prod_union hdisj,
    Finset.prod_product, Finset.prod_singleton, Finset.prod_product]
  rw [hsame, hother, mul_inv_rev, mul_inv_rev, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
    hzpow]
  ring

/-- Multiplying `u_{(b, ξ)}` by `subspaceCosetScale W η |κ|` lands in the nonzero image of the
subfield `F`:
`subspaceCosetScale W η |κ| * u_{(b, ξ)} = algebraMap F K (∏ j ∈ univ.erase b, (β b - β j)⁻¹)`. -/
theorem subspaceCosetScale_mul_grsNodalUnit [Finite F] [Fintype κ] [DecidableEq κ]
    {W : Submodule F K} [Fintype W]
    [DecidableEq W] {η : K} (hη : η ∉ W) {β : κ → F} (hβ : Function.Injective β)
    (b : κ) (ξ : W) :
    subspaceCosetScale W η (Fintype.card κ) *
        (grsNodalUnit (injective_subspaceCosetLocus hη hβ) (b, ξ) : K) =
      algebraMap F K (∏ j ∈ Finset.univ.erase b, (β b - β j)⁻¹) := by
  have hcard_pos : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨b⟩
  have hH_ne : ∏ h ∈ Finset.univ.erase (0 : W), (h : K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h hh ↦
      Submodule.coe_eq_zero.not.mpr (Finset.mem_erase.mp hh).1
  have hP_ne : ∏ g : W, (η - (g : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g _ ↦ sub_ne_zero.mpr fun heq ↦ hη (heq ▸ g.2)
  have hzpow : (∏ g : W, (η - (g : K))) ^ (Fintype.card κ - 1) *
      (∏ g : W, (η - (g : K))) ^ (1 - (Fintype.card κ : ℤ)) = 1 := by
    have hexp : (1 - (Fintype.card κ : ℤ)) = -((Fintype.card κ - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hP_ne)]
  rw [subspaceCosetScale_def, grsNodalUnit_subspaceCosetLocus hη hβ b ξ, Finset.prod_inv_distrib,
    map_prod]
  have hmap : ∏ j ∈ Finset.univ.erase b, (algebraMap F K) (β b - β j)⁻¹ =
      ∏ j ∈ Finset.univ.erase b, ((algebraMap F K) (β b - β j))⁻¹ :=
    Finset.prod_congr rfl fun j _ ↦ map_inv₀ _ _
  rw [hmap]
  calc ((∏ h ∈ Finset.univ.erase (0 : W), (h : K)) *
          (∏ g : W, (η - (g : K))) ^ (Fintype.card κ - 1)) *
        ((∏ h ∈ Finset.univ.erase (0 : W), (h : K))⁻¹ *
          (∏ g : W, (η - (g : K))) ^ (1 - (Fintype.card κ : ℤ)) *
          ∏ j ∈ Finset.univ.erase b, ((algebraMap F K) (β b - β j))⁻¹)
      = ((∏ h ∈ Finset.univ.erase (0 : W), (h : K)) *
          (∏ h ∈ Finset.univ.erase (0 : W), (h : K))⁻¹) *
        ((∏ g : W, (η - (g : K))) ^ (Fintype.card κ - 1) *
          (∏ g : W, (η - (g : K))) ^ (1 - (Fintype.card κ : ℤ))) *
        ∏ j ∈ Finset.univ.erase b, ((algebraMap F K) (β b - β j))⁻¹ := by ring
    _ = ∏ j ∈ Finset.univ.erase b, ((algebraMap F K) (β b - β j))⁻¹ := by
        rw [mul_inv_cancel₀ hH_ne, hzpow, one_mul, one_mul]

/-- The element `∏ j ∈ Finset.univ.erase b, (β b - β j)⁻¹ : F` is nonzero whenever `β` is
injective. -/
theorem prod_erase_sub_inv_ne_zero [Fintype κ] [DecidableEq κ] {β : κ → F}
    (hβ : Function.Injective β)
    (b : κ) :
    ∏ j ∈ Finset.univ.erase b, (β b - β j)⁻¹ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj ↦
    inv_ne_zero (sub_ne_zero.mpr fun heq : β b = β j ↦ (Finset.mem_erase.mp hj).1 (hβ heq).symm)

/-- **Squareness of `subspaceCosetScale` in odd-coset-count even-degree finite-field extensions**:
if `K` is finite, `2 ∣ Module.finrank F K`, and `Odd (Fintype.card κ)`, then
`IsSquare (subspaceCosetScale W η (Fintype.card κ))`. -/
theorem isSquare_subspaceCosetScale [Finite K] [Fintype κ]
    {W : Submodule F K} [Fintype W] [DecidableEq W]
    (η : K) (heven_deg : 2 ∣ Module.finrank F K) (hodd_κ : Odd (Fintype.card κ)) :
    IsSquare (subspaceCosetScale W η (Fintype.card κ)) := by
  by_cases hchar2 : ringChar K = 2
  · let _ : CharP K 2 := hchar2 ▸ ringChar.of_eq rfl
    have hinj : Function.Injective (frobenius K 2) := RingHom.injective (frobenius K 2)
    have hsurj : Function.Surjective (frobenius K 2) :=
      (Finite.injective_iff_bijective.mp hinj).2
    obtain ⟨y, hy⟩ := hsurj (subspaceCosetScale W η (Fintype.card κ))
    exact ⟨y, by rw [← sq]; exact hy.symm⟩
  · rw [subspaceCosetScale_def]
    refine IsSquare.mul ?_ ?_
    · let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
      let S_pos : Finset W := (Finset.univ.erase 0).filter fun h ↦ e h < e (-h)
      let S_neg : Finset W := (Finset.univ.erase 0).filter fun h ↦ e (-h) < e h
      have hne_neg {h : W} (hh : h ∈ Finset.univ.erase (0 : W)) : h ≠ -h := by
        intro heq
        have hval : (h : K) + (h : K) = 0 := by
          have := congrArg (Subtype.val : W → K) heq
          rw [Submodule.coe_neg] at this
          linear_combination this
        have h2 : (2 : K) * (h : K) = 0 := by rwa [two_mul]
        have h0 : (h : K) = 0 := (mul_eq_zero.mp h2).resolve_left (Ring.two_ne_zero hchar2)
        exact (Finset.mem_erase.mp hh).1 (Submodule.coe_eq_zero.mp h0)
      have hunion : Finset.univ.erase (0 : W) = S_pos ∪ S_neg := by
        ext h
        simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hh
          rcases lt_trichotomy (e h) (e (-h)) with hlt | heq | hgt
          · exact Or.inl ⟨hh, hlt⟩
          · exact absurd (e.injective heq) (hne_neg hh)
          · exact Or.inr ⟨hh, hgt⟩
        · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
      have hdisj : Disjoint S_pos S_neg := by
        rw [Finset.disjoint_left]
        intro h h₁ h₂
        exact lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      have hbij_neg : ∏ h ∈ S_neg, (h : K) = ∏ h ∈ S_pos, -(h : K) := by
        symm
        refine Finset.prod_bij (fun h _ ↦ -h) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
          fun h _ ↦ (W.coe_neg h).symm
        · intro h hh
          obtain ⟨hh0, hlt⟩ := Finset.mem_filter.mp hh
          rw [Finset.mem_filter, Finset.mem_erase, neg_neg]
          exact ⟨⟨neg_ne_zero.mpr (Finset.mem_erase.mp hh0).1, Finset.mem_univ _⟩, hlt⟩
        · intro h hh
          obtain ⟨hh0, hlt⟩ := Finset.mem_filter.mp hh
          refine ⟨-h, ?_, neg_neg h⟩
          rw [Finset.mem_filter, Finset.mem_erase]
          exact ⟨⟨neg_ne_zero.mpr (Finset.mem_erase.mp hh0).1, Finset.mem_univ _⟩,
            by simpa only [neg_neg] using hlt⟩
      have hprod_eq : ∏ h ∈ Finset.univ.erase (0 : W), (h : K) =
          (-1 : K) ^ S_pos.card * (∏ h ∈ S_pos, (h : K)) ^ 2 := by
        rw [hunion, Finset.prod_union hdisj, hbij_neg, Finset.prod_neg, sq]
        ring
      have hneg1_sq : IsSquare (-1 : K) := by
        simpa only [map_neg, map_one] using
          FiniteField.isSquare_algebraMap_of_two_dvd_finrank heven_deg (-1 : F)
      rw [hprod_eq]
      exact (hneg1_sq.pow S_pos.card).mul ⟨∏ h ∈ S_pos, (h : K), sq _⟩
    · rcases hodd_κ with ⟨m, hm⟩
      have hexp : Fintype.card κ - 1 = 2 * m := by omega
      rw [hexp, pow_mul']
      exact ⟨(∏ g : W, (η - (g : K))) ^ m, sq _⟩

end SubspaceCosets

/-! ### 3. Multiplicative Subgroups and Zero-Adjoined Multiplicative Subgroups -/

section MultiplicativeSubgroups

variable {K : Type*} [Field K]

/-- For any finite subgroup `G ≤ Kˣ` of the multiplicative group of a field `K`,
`∏ g : G, (X - C ((g : Kˣ) : K)) = X ^ Fintype.card G - 1`. -/
theorem prod_X_sub_C_subgroup_units (G : Subgroup Kˣ) [Fintype G] :
    ∏ g : G, (X - C ((g : Kˣ) : K)) = (X : K[X]) ^ Fintype.card G - 1 := by
  classical
  let α : G → K := fun g ↦ ((g : Kˣ) : K)
  have hα : Function.Injective α := fun g₁ g₂ h ↦ Subtype.ext (Units.ext h)
  let P : K[X] := Lagrange.nodal Finset.univ α
  let Q : K[X] := X ^ Fintype.card G - 1
  have hP_eq : P = ∏ g : G, (X - C (α g)) := Lagrange.nodal_eq Finset.univ α
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hP_monic : P.Monic := Lagrange.nodal_monic
  have hQ_monic : Q.Monic := by
    simpa only [map_one] using Polynomial.monic_X_pow_sub_C (1 : K) hcard_pos.ne'
  have hP_deg : P.degree = ↑(Fintype.card G) := by
    rw [Lagrange.degree_nodal, Finset.card_univ]
  have hQ_deg : Q.degree = ↑(Fintype.card G) := by
    simpa only [map_one] using Polynomial.degree_X_pow_sub_C hcard_pos (1 : K)
  have hsub_deg : (P - Q).degree < ↑(Finset.univ : Finset G).card := by
    rw [Finset.card_univ]
    have hP_nd : P.natDegree = Fintype.card G := Polynomial.natDegree_eq_of_degree_eq_some hP_deg
    have hQ_nd : Q.natDegree = Fintype.card G := Polynomial.natDegree_eq_of_degree_eq_some hQ_deg
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_sub]
    rcases lt_or_eq_of_le hm with hgt | rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_nd ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_nd ▸ hgt), sub_self]
    · have hcP : P.coeff (Fintype.card G) = 1 := hP_nd ▸ hP_monic.leadingCoeff
      have hcQ : Q.coeff (Fintype.card G) = 1 := hQ_nd ▸ hQ_monic.leadingCoeff
      rw [hcP, hcQ, sub_self]
  have hdiff_zero : P - Q = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hsub_deg
      fun g _ ↦ ?_
    have hg_pow : (α g) ^ Fintype.card G = 1 := by
      have hg1 : g ^ Fintype.card G = 1 := pow_card_eq_one
      have hu : (g : Kˣ) ^ Fintype.card G = 1 := congrArg Subtype.val hg1
      simpa only [α, Units.val_pow_eq_pow_val, Units.val_one] using congrArg (Units.val : Kˣ → K) hu
    have hP_ev : P.eval (α g) = 0 := by
      rw [hP_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ g) (by simp)
    simp [Q, hP_ev, hg_pow]
  rw [← hP_eq]
  exact sub_eq_zero.mp hdiff_zero

/-- For any finite subgroup `G ≤ Kˣ` and element `g₀ : G`,
`∏ g ∈ Finset.univ.erase g₀, (g₀ - g) = |G| * g₀⁻¹`. -/
theorem prod_erase_subgroup_units_sub (G : Subgroup Kˣ) [Fintype G] [DecidableEq G] (g₀ : G) :
    ∏ g ∈ Finset.univ.erase g₀, (((g₀ : Kˣ) : K) - ((g : Kˣ) : K)) =
      (Fintype.card G : K) * (((g₀ : Kˣ)⁻¹ : Kˣ) : K) := by
  let m := Fintype.card G
  have hm_pos : 1 ≤ m := Fintype.card_pos
  have h1_prod : ∏ h ∈ Finset.univ.erase (1 : G), ((1 : K) - ((h : Kˣ) : K)) = (m : K) := by
    have hfac1 : (X - 1) * ∏ h ∈ Finset.univ.erase (1 : G), (X - C ((h : Kˣ) : K)) =
        (X : K[X]) ^ m - 1 := by
      have := Finset.mul_prod_erase (Finset.univ : Finset G)
        (fun h : G ↦ X - C ((h : Kˣ) : K)) (Finset.mem_univ (1 : G))
      simpa only [OneMemClass.coe_one, Units.val_one, map_one] using
        this.trans (prod_X_sub_C_subgroup_units G)
    have hfac2 : (X - 1) * (∑ j ∈ Finset.range m, (X : K[X]) ^ j) = (X : K[X]) ^ m - 1 := by
      rw [mul_comm]
      exact geom_sum_mul X m
    have hX1 : (X - 1 : K[X]) ≠ 0 := by
      simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : K)
    have hpoly_eq : ∏ h ∈ Finset.univ.erase (1 : G), (X - C ((h : Kˣ) : K)) =
        ∑ j ∈ Finset.range m, (X : K[X]) ^ j :=
      mul_left_cancel₀ hX1 (hfac1.trans hfac2.symm)
    have hev := congrArg (Polynomial.evalRingHom (1 : K)) hpoly_eq
    simpa [map_prod, map_sum] using hev
  have hshift : ∏ g ∈ Finset.univ.erase g₀, (((g₀ : Kˣ) : K) - ((g : Kˣ) : K)) =
      (((g₀ : Kˣ) : K) ^ (m - 1)) *
        ∏ h ∈ Finset.univ.erase (1 : G), ((1 : K) - ((h : Kˣ) : K)) := by
    have hbij : ∏ g ∈ Finset.univ.erase g₀, (((g₀ : Kˣ) : K) - ((g : Kˣ) : K)) =
        ∏ h ∈ Finset.univ.erase (1 : G),
          (((g₀ : Kˣ) : K) * (1 - ((h : Kˣ) : K))) := by
      symm
      refine Finset.prod_bij (fun h _ ↦ g₀ * h) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_ ?_
      · intro h hh
        rw [Finset.mem_erase] at hh ⊢
        exact ⟨fun heq ↦ hh.1 (mul_left_cancel (heq.trans (mul_one g₀).symm)), Finset.mem_univ _⟩
      · intro g hg
        rw [Finset.mem_erase] at hg
        refine ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left g₀ g⟩
        rw [Finset.mem_erase]
        exact ⟨fun heq ↦ hg.1 (by rw [← mul_inv_cancel_left g₀ g, heq, mul_one]),
          Finset.mem_univ _⟩
      · intro h _
        simp only [Subgroup.coe_mul, Units.val_mul]
        ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hg_pow : ((g₀ : Kˣ) : K) ^ m = 1 := by
    have hg1 : g₀ ^ m = 1 := pow_card_eq_one
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one, Units.val_pow_eq_pow_val,
      Units.val_one] using congrArg (fun x : G ↦ ((x : Kˣ) : K)) hg1
  have hpow_inv : ((g₀ : Kˣ) : K) ^ (m - 1) = (((g₀ : Kˣ)⁻¹ : Kˣ) : K) := by
    apply mul_right_cancel₀ (Units.ne_zero (g₀ : Kˣ))
    rw [← pow_succ, Nat.sub_add_cancel hm_pos, hg_pow, Units.inv_mul]
  rw [hshift, h1_prod, hpow_inv, mul_comm]

/-- Zero-adjoined multiplicative subgroup evaluation locus `Option G → K` (`none ↦ 0`,
`some g ↦ g`). -/
def mulSubgroupZeroLocus (G : Subgroup Kˣ) : Option G → K
  | none => 0
  | some g => ((g : Kˣ) : K)

/-- Defining formula for `mulSubgroupZeroLocus` at `none`. -/
@[simp, grind =]
theorem mulSubgroupZeroLocus_none (G : Subgroup Kˣ) :
    mulSubgroupZeroLocus G none = 0 := by
  rfl

/-- Defining formula for `mulSubgroupZeroLocus` at `some g`. -/
@[simp, grind =]
theorem mulSubgroupZeroLocus_some (G : Subgroup Kˣ) (g : G) :
    mulSubgroupZeroLocus G (some g) = ((g : Kˣ) : K) := by
  rfl

/-- `mulSubgroupZeroLocus G` is injective. -/
theorem injective_mulSubgroupZeroLocus (G : Subgroup Kˣ) :
    Function.Injective (mulSubgroupZeroLocus G) := by
  intro o₁ o₂ h
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some g => exact absurd h.symm (Units.ne_zero (g : Kˣ))
  | some g₁ =>
    cases o₂ with
    | none => exact absurd h (Units.ne_zero (g₁ : Kˣ))
    | some g₂ => exact congrArg some (Subtype.ext (Units.ext h))

/-- Barycentric nodal weight of `mulSubgroupZeroLocus G` at `some g`: equals `|G|⁻¹`. -/
theorem grsNodalUnit_mulSubgroupZeroLocus_some (G : Subgroup Kˣ) [Fintype G] (g : G) :
    (grsNodalUnit (injective_mulSubgroupZeroLocus G) (some g) : K) = (Fintype.card G : K)⁻¹ := by
  classical
  have hsplit : (Finset.univ.erase (some g) : Finset (Option G)) =
      insert none ((Finset.univ.erase g).map ⟨some, Option.some_injective G⟩) := by
    ext o
    cases o <;> simp
  have hnotMem : none ∉ (Finset.univ.erase g).map ⟨some, Option.some_injective G⟩ := by simp
  rw [coe_grsNodalUnit, Finset.prod_inv_distrib, hsplit, Finset.prod_insert hnotMem,
    Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, mulSubgroupZeroLocus_some, mulSubgroupZeroLocus_none,
    sub_zero]
  rw [prod_erase_subgroup_units_sub G g]
  have hmul : ((g : Kˣ) : K) * ((Fintype.card G : K) * (((g : Kˣ)⁻¹ : Kˣ) : K)) =
      (Fintype.card G : K) := by
    calc ((g : Kˣ) : K) * ((Fintype.card G : K) * (((g : Kˣ)⁻¹ : Kˣ) : K))
        = (Fintype.card G : K) * (((g : Kˣ) : K) * (((g : Kˣ)⁻¹ : Kˣ) : K)) := by ring
      _ = (Fintype.card G : K) := by rw [Units.mul_inv, mul_one]
  rw [hmul]

/-- Barycentric nodal weight of `mulSubgroupZeroLocus G` at `none` (`0`): equals `-1`. -/
theorem grsNodalUnit_mulSubgroupZeroLocus_none (G : Subgroup Kˣ) [Fintype G] :
    (grsNodalUnit (injective_mulSubgroupZeroLocus G) none : K) = -1 := by
  classical
  have herase : (Finset.univ.erase (none : Option G)) =
      (Finset.univ : Finset G).map ⟨some, Option.some_injective G⟩ := by
    ext o
    cases o <;> simp
  have h0 : ∏ g : G, ((0 : K) - ((g : Kˣ) : K)) = -1 := by
    have hev := congrArg (Polynomial.eval 0) (prod_X_sub_C_subgroup_units G)
    simpa [Polynomial.eval_prod, zero_pow Fintype.card_pos.ne'] using hev
  rw [coe_grsNodalUnit, Finset.prod_inv_distrib, herase, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, mulSubgroupZeroLocus_none, mulSubgroupZeroLocus_some]
  rw [h0, inv_neg, inv_one]

/-- Every positive divisor `m ∣ (Fintype.card F - 1)` is realized as the cardinality `Nat.card G`
of a multiplicative subgroup `G : Subgroup Fˣ` of a finite field `F`. -/
theorem exists_subgroup_units_natCard {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hdvd : m ∣ Fintype.card F - 1) :
    ∃ G : Subgroup Fˣ, Nat.card G = m := by
  classical
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_ω : orderOf ω = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_eq_fintype_card, Fintype.card_units]
  let q1 := Fintype.card F - 1
  let d := q1 / m
  have hd_mul : d * m = q1 := Nat.div_mul_cancel hdvd
  have hd_pos : 0 < d := by
    have hq1_pos : 0 < q1 := by
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    exact Nat.pos_of_mul_pos_right (hd_mul.symm ▸ hq1_pos)
  let θ : Fˣ := ω ^ d
  have hgcd : Nat.gcd q1 d = d := Nat.gcd_eq_right (⟨m, hd_mul.symm⟩)
  have hord_θ : orderOf θ = m := by
    have hord_ω' : orderOf ω = q1 := hord_ω
    dsimp only [θ]
    rw [orderOf_pow' ω hd_pos.ne', hord_ω', hgcd, ← hd_mul, Nat.mul_div_right _ hd_pos]
  refine ⟨Subgroup.zpowers θ, ?_⟩
  rw [Nat.card_zpowers, hord_θ]

end MultiplicativeSubgroups

/-! ### 4. Multiplicative Subgroup Coset Unions and Quadratic-Involution Configurations -/

section MultiplicativeCosets

variable {E κ : Type*} [Field E]

/-- Evaluation locus `(b, g) ↦ (β b : E) * ((g : Eˣ) : E)` indexing the union of multiplicative
cosets `β_b G` of `G ≤ Eˣ`. -/
def mulCosetLocus (G : Subgroup Eˣ) (β : κ → Eˣ) (p : κ × G) : E :=
  (β p.1 : E) * ((p.2 : Eˣ) : E)

/-- Defining formula for `mulCosetLocus`. -/
theorem mulCosetLocus_def (G : Subgroup Eˣ) (β : κ → Eˣ) (p : κ × G) :
    mulCosetLocus G β p = (β p.1 : E) * ((p.2 : Eˣ) : E) := by
  rfl

/-- Evaluation of `mulCosetLocus` on `(b, g)`. -/
@[simp, grind =]
theorem mulCosetLocus_apply (G : Subgroup Eˣ) (β : κ → Eˣ) (b : κ) (g : G) :
    mulCosetLocus G β (b, g) = (β b : E) * ((g : Eˣ) : E) := by
  rfl

/-- Every point of `mulCosetLocus G β` is nonzero. -/
theorem mulCosetLocus_ne_zero (G : Subgroup Eˣ) (β : κ → Eˣ) (p : κ × G) :
    mulCosetLocus G β p ≠ 0 :=
  mul_ne_zero (Units.ne_zero (β p.1)) (Units.ne_zero (p.2 : Eˣ))

/-- `mulCosetLocus G β` is injective whenever `b ↦ (β b : E) ^ |G|` is injective on `κ`. -/
theorem injective_mulCosetLocus {G : Subgroup Eˣ} [Fintype G] {β : κ → Eˣ}
    (hβ : Function.Injective fun b : κ ↦ (β b : E) ^ Fintype.card G) :
    Function.Injective (mulCosetLocus G β) := by
  rintro ⟨b₁, g₁⟩ ⟨b₂, g₂⟩ h
  simp only [mulCosetLocus_apply] at h
  have hg_pow (g : G) : ((g : Eˣ) : E) ^ Fintype.card G = 1 := by
    have hg1 : g ^ Fintype.card G = 1 := pow_card_eq_one
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one, Units.val_pow_eq_pow_val,
      Units.val_one] using congrArg (fun x : G ↦ ((x : Eˣ) : E)) hg1
  have hpow := congrArg (· ^ Fintype.card G) h
  rw [mul_pow, mul_pow, hg_pow g₁, hg_pow g₂, mul_one, mul_one] at hpow
  have hb : b₁ = b₂ := hβ hpow
  subst hb
  have hg_eq : ((g₁ : Eˣ) : E) = ((g₂ : Eˣ) : E) :=
    mul_left_cancel₀ (Units.ne_zero (β b₁)) h
  exact Prod.ext rfl (Subtype.ext (Units.ext hg_eq))

/-- Product of `x - β_s g` across a multiplicative coset `β_s G`: equals `x ^ |G| - (β s) ^ |G|`. -/
theorem prod_mulCoset_sub (G : Subgroup Eˣ) [Fintype G] (u : Eˣ) (x : E) :
    ∏ g : G, (x - (u : E) * ((g : Eˣ) : E)) = x ^ Fintype.card G - (u : E) ^ Fintype.card G := by
  let m := Fintype.card G
  have hrew (g : G) : x - (u : E) * ((g : Eˣ) : E) =
      (u : E) * (x * (↑u⁻¹ : E) - ((g : Eˣ) : E)) := by
    calc x - (u : E) * ((g : Eˣ) : E)
        = (x * ((↑u⁻¹ : E) * (u : E))) - (u : E) * ((g : Eˣ) : E) := by
            rw [Units.inv_mul, mul_one]
      _ = (u : E) * (x * (↑u⁻¹ : E) - ((g : Eˣ) : E)) := by ring
  simp_rw [hrew]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hev := congrArg (Polynomial.eval (x * (↑u⁻¹ : E))) (prod_X_sub_C_subgroup_units G)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one] at hev
  rw [hev, mul_pow]
  have hu_pow : (u : E) ^ m * (↑u⁻¹ : E) ^ m = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  calc (u : E) ^ m * (x ^ m * (↑u⁻¹ : E) ^ m - 1)
      = x ^ m * ((u : E) ^ m * (↑u⁻¹ : E) ^ m) - (u : E) ^ m := by ring
    _ = x ^ m - (u : E) ^ m := by rw [hu_pow, mul_one]

/-- **Explicit nodal weight on multiplicative subgroup coset unions**: for `(b, g₀) : κ × G`,
`u_{(b, g₀)} = |G|⁻¹ * a_{(b, g₀)} * ((β b)^|G|)⁻¹ * ∏_{s ≠ b} ((β b)^|G| - (β s)^|G|)⁻¹`. -/
theorem grsNodalUnit_mulCosetLocus [Fintype κ] [DecidableEq κ] {G : Subgroup Eˣ} [Fintype G]
    {β : κ → Eˣ} (hβ : Function.Injective fun b : κ ↦ (β b : E) ^ Fintype.card G)
    (b : κ) (g₀ : G) :
    (grsNodalUnit (injective_mulCosetLocus hβ) (b, g₀) : E) =
      (Fintype.card G : E)⁻¹ * mulCosetLocus G β (b, g₀) *
        ((β b : E) ^ Fintype.card G)⁻¹ *
        ∏ s ∈ Finset.univ.erase b,
          ((β b : E) ^ Fintype.card G - (β s : E) ^ Fintype.card G)⁻¹ := by
  classical
  let m := Fintype.card G
  have hm_pos : 1 ≤ m := Fintype.card_pos
  have hg₀_pow : ((g₀ : Eˣ) : E) ^ m = 1 := by
    have hg1 : g₀ ^ m = 1 := pow_card_eq_one
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one, Units.val_pow_eq_pow_val,
      Units.val_one] using congrArg (fun x : G ↦ ((x : Eˣ) : E)) hg1
  have hsplit : (Finset.univ.erase (b, g₀) : Finset (κ × G)) =
      ({b} : Finset κ) ×ˢ (Finset.univ.erase g₀) ∪
        (Finset.univ.erase b) ×ˢ (Finset.univ : Finset G) := by
    ext ⟨s, g⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton]
    by_cases hs : s = b
    · subst hs
      simp
    · simp [hs]
  have hdisj : Disjoint
      (({b} : Finset κ) ×ˢ (Finset.univ.erase g₀))
      ((Finset.univ.erase b) ×ˢ (Finset.univ : Finset G)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hb1 : p.1 = b := Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1
    exact (Finset.mem_erase.mp (Finset.mem_product.mp hp₂).1).1 hb1
  have hsame : ∏ g ∈ Finset.univ.erase g₀,
      (mulCosetLocus G β (b, g₀) - mulCosetLocus G β (b, g)) =
      (m : E) * (mulCosetLocus G β (b, g₀))⁻¹ * (β b : E) ^ m := by
    have hrew (g : G) : mulCosetLocus G β (b, g₀) - mulCosetLocus G β (b, g) =
        (β b : E) * (((g₀ : Eˣ) : E) - ((g : Eˣ) : E)) := by
      simp only [mulCosetLocus_apply]; ring
    simp_rw [hrew]
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
      prod_erase_subgroup_units_sub G g₀]
    have hpow_b : (β b : E) ^ (m - 1) * (β b : E) = (β b : E) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hb_inv : (↑(β b)⁻¹ : E) * (β b : E) = 1 := Units.inv_mul (β b)
    have hinv_a : (mulCosetLocus G β (b, g₀))⁻¹ =
        (↑(β b)⁻¹ : E) * (((g₀ : Eˣ)⁻¹ : Eˣ) : E) := by
      rw [mulCosetLocus_apply, mul_inv_rev, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
        mul_comm]
    rw [hinv_a, ← hpow_b]
    calc (β b : E) ^ (m - 1) * ((m : E) * (((g₀ : Eˣ)⁻¹ : Eˣ) : E))
        = ((↑(β b)⁻¹ : E) * (β b : E)) *
            ((β b : E) ^ (m - 1) * ((m : E) * (((g₀ : Eˣ)⁻¹ : Eˣ) : E))) := by
              rw [hb_inv, one_mul]
      _ = (m : E) * ((↑(β b)⁻¹ : E) * (((g₀ : Eˣ)⁻¹ : Eˣ) : E)) *
            ((β b : E) ^ (m - 1) * (β b : E)) := by ring
  have hother (s : κ) : ∏ g : G,
      (mulCosetLocus G β (b, g₀) - mulCosetLocus G β (s, g)) =
      (β b : E) ^ m - (β s : E) ^ m := by
    simp only [mulCosetLocus_apply]
    rw [prod_mulCoset_sub G (β s), mul_pow, hg₀_pow, mul_one]
  rw [coe_grsNodalUnit, Finset.prod_inv_distrib, hsplit, Finset.prod_union hdisj,
    Finset.prod_product, Finset.prod_singleton, Finset.prod_product]
  simp_rw [hother]
  rw [hsame, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, ← Finset.prod_inv_distrib]
  ring

/-- If a field endomorphism `σ : E →+* E` fixes `(β s : E) ^ |G|` for all `s : κ`, then
`(mulCosetLocus G β p)⁻¹ * u_p` is fixed by `σ` (and nonzero) for every `p : κ × G`. -/
theorem map_inv_mulCosetLocus_mul_grsNodalUnit [Fintype κ] {G : Subgroup Eˣ} [Fintype G]
    {β : κ → Eˣ} (hβ : Function.Injective fun b : κ ↦ (β b : E) ^ Fintype.card G)
    (σ : E →+* E) (hfix : ∀ s : κ, σ ((β s : E) ^ Fintype.card G) = (β s : E) ^ Fintype.card G)
    (p : κ × G) :
    σ ((mulCosetLocus G β p)⁻¹ * (grsNodalUnit (injective_mulCosetLocus hβ) p : E)) =
      (mulCosetLocus G β p)⁻¹ * (grsNodalUnit (injective_mulCosetLocus hβ) p : E) := by
  classical
  rcases p with ⟨b, g₀⟩
  have ha_ne : mulCosetLocus G β (b, g₀) ≠ 0 := mulCosetLocus_ne_zero G β (b, g₀)
  have hval : (mulCosetLocus G β (b, g₀))⁻¹ *
      (grsNodalUnit (injective_mulCosetLocus hβ) (b, g₀) : E) =
      (Fintype.card G : E)⁻¹ * ((β b : E) ^ Fintype.card G)⁻¹ *
        ∏ s ∈ Finset.univ.erase b,
          ((β b : E) ^ Fintype.card G - (β s : E) ^ Fintype.card G)⁻¹ := by
    rw [grsNodalUnit_mulCosetLocus hβ b g₀]
    calc (mulCosetLocus G β (b, g₀))⁻¹ *
            ((Fintype.card G : E)⁻¹ * mulCosetLocus G β (b, g₀) *
              ((β b : E) ^ Fintype.card G)⁻¹ *
              ∏ s ∈ Finset.univ.erase b,
                ((β b : E) ^ Fintype.card G - (β s : E) ^ Fintype.card G)⁻¹)
        = ((mulCosetLocus G β (b, g₀))⁻¹ * mulCosetLocus G β (b, g₀)) *
            ((Fintype.card G : E)⁻¹ * ((β b : E) ^ Fintype.card G)⁻¹ *
              ∏ s ∈ Finset.univ.erase b,
                ((β b : E) ^ Fintype.card G - (β s : E) ^ Fintype.card G)⁻¹) := by ring
      _ = (Fintype.card G : E)⁻¹ * ((β b : E) ^ Fintype.card G)⁻¹ *
            ∏ s ∈ Finset.univ.erase b,
              ((β b : E) ^ Fintype.card G - (β s : E) ^ Fintype.card G)⁻¹ := by
            rw [inv_mul_cancel₀ ha_ne, one_mul]
  rw [hval, map_mul, map_mul, map_inv₀, map_natCast, map_inv₀, hfix b, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [map_inv₀, map_sub, hfix b, hfix s]

/-- Zero-adjoined multiplicative subgroup coset evaluation locus `Option (κ × G) → E`. -/
def mulCosetZeroLocus (G : Subgroup Eˣ) (β : κ → Eˣ) : Option (κ × G) → E
  | none => 0
  | some p => mulCosetLocus G β p

/-- Evaluation of `mulCosetZeroLocus` at `none`. -/
@[simp, grind =]
theorem mulCosetZeroLocus_none (G : Subgroup Eˣ) (β : κ → Eˣ) :
    mulCosetZeroLocus G β none = 0 := by
  rfl

/-- Evaluation of `mulCosetZeroLocus` at `some p`. -/
@[simp, grind =]
theorem mulCosetZeroLocus_some (G : Subgroup Eˣ) (β : κ → Eˣ) (p : κ × G) :
    mulCosetZeroLocus G β (some p) = mulCosetLocus G β p := by
  rfl

/-- `mulCosetZeroLocus G β` is injective whenever `b ↦ (β b : E) ^ |G|` is injective on `κ`. -/
theorem injective_mulCosetZeroLocus {G : Subgroup Eˣ} [Fintype G] {β : κ → Eˣ}
    (hβ : Function.Injective fun b : κ ↦ (β b : E) ^ Fintype.card G) :
    Function.Injective (mulCosetZeroLocus G β) := by
  intro o₁ o₂ h
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some p => exact absurd h.symm (mulCosetLocus_ne_zero G β p)
  | some p₁ =>
    cases o₂ with
    | none => exact absurd h (mulCosetLocus_ne_zero G β p₁)
    | some p₂ => exact congrArg some (injective_mulCosetLocus hβ h)

/-- Nodal weight of `mulCosetZeroLocus G β` at `some p`: equals
`(mulCosetLocus G β p)⁻¹ * grsNodalUnit (injective_mulCosetLocus hβ) p`. -/
theorem grsNodalUnit_mulCosetZeroLocus_some [Fintype κ] {G : Subgroup Eˣ} [Fintype G] {β : κ → Eˣ}
    (hβ : Function.Injective fun b : κ ↦ (β b : E) ^ Fintype.card G) (p : κ × G) :
    (grsNodalUnit (injective_mulCosetZeroLocus hβ) (some p) : E) =
      (mulCosetLocus G β p)⁻¹ * (grsNodalUnit (injective_mulCosetLocus hβ) p : E) := by
  classical
  have hsplit : (Finset.univ.erase (some p) : Finset (Option (κ × G))) =
      insert none ((Finset.univ.erase p).map ⟨some, Option.some_injective (κ × G)⟩) := by
    ext o
    cases o <;> simp
  have hnotMem : none ∉ (Finset.univ.erase p).map ⟨some, Option.some_injective (κ × G)⟩ := by simp
  rw [coe_grsNodalUnit, coe_grsNodalUnit, hsplit, Finset.prod_insert hnotMem, Finset.prod_map]
  simp [mulCosetZeroLocus_some, mulCosetZeroLocus_none]

/-- Nodal weight of `mulCosetZeroLocus G β` at `none` (`0`): equals
`(-1) ^ |κ| * ∏ s : κ, ((β s : E) ^ |G|)⁻¹`. -/
theorem grsNodalUnit_mulCosetZeroLocus_none [Fintype κ] {G : Subgroup Eˣ} [Fintype G] {β : κ → Eˣ}
    (hβ : Function.Injective fun b : κ ↦ (β b : E) ^ Fintype.card G) :
    (grsNodalUnit (injective_mulCosetZeroLocus hβ) none : E) =
      (-1 : E) ^ Fintype.card κ * ∏ s : κ, ((β s : E) ^ Fintype.card G)⁻¹ := by
  classical
  have herase : (Finset.univ.erase (none : Option (κ × G))) =
      (Finset.univ : Finset (κ × G)).map ⟨some, Option.some_injective (κ × G)⟩ := by
    ext o
    cases o <;> simp
  have hprod : ∏ p : κ × G, ((0 : E) - mulCosetLocus G β p) =
      (-1 : E) ^ Fintype.card κ * ∏ s : κ, (β s : E) ^ Fintype.card G := by
    rw [Fintype.prod_prod_type]
    have hinner (s : κ) : ∏ g : G, ((0 : E) - mulCosetLocus G β (s, g)) =
        -(β s : E) ^ Fintype.card G := by
      simp only [mulCosetLocus_apply]
      rw [prod_mulCoset_sub G (β s) 0, zero_pow Fintype.card_pos.ne', zero_sub]
    simp_rw [hinner]
    rw [Finset.prod_neg, Finset.card_univ]
  rw [coe_grsNodalUnit, Finset.prod_inv_distrib, herase, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, mulCosetZeroLocus_none, mulCosetZeroLocus_some]
  rw [hprod, mul_inv_rev, ← inv_pow, inv_neg, inv_one, ← Finset.prod_inv_distrib, mul_comm]

/-- If `σ : E →+* E` fixes `(β s : E) ^ |G|` for all `s : κ`, then `σ` fixes every nodal weight of
`mulCosetZeroLocus G β` on `Option (κ × G)`. -/
theorem map_grsNodalUnit_mulCosetZeroLocus [Fintype κ] {G : Subgroup Eˣ} [Fintype G] {β : κ → Eˣ}
    (hβ : Function.Injective fun b : κ ↦ (β b : E) ^ Fintype.card G)
    (σ : E →+* E) (hfix : ∀ s : κ, σ ((β s : E) ^ Fintype.card G) = (β s : E) ^ Fintype.card G)
    (o : Option (κ × G)) :
    σ (grsNodalUnit (injective_mulCosetZeroLocus hβ) o : E) =
      (grsNodalUnit (injective_mulCosetZeroLocus hβ) o : E) := by
  cases o with
  | some p =>
    rw [grsNodalUnit_mulCosetZeroLocus_some hβ]
    exact map_inv_mulCosetLocus_mul_grsNodalUnit hβ σ hfix p
  | none =>
    rw [grsNodalUnit_mulCosetZeroLocus_none hβ, map_mul, map_pow, map_neg, map_one, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [map_inv₀, hfix s]

/-- **Existence of quadratic-involution-compatible multiplicative coset configurations**: let `E`
be a finite field with quadratic involution `σ : E →+* E` and fixed-subfield cardinality
`q = Nat.card (σ.eqLocusField (RingHom.id E))`. For every `n' ∣ (q ^ 2 - 1)` and every
`t ≤ (q - 1) / (n' / Nat.gcd n' (q + 1))`, there exist a subgroup `G : Subgroup Eˣ` of
cardinality `n'` and coset representatives `β : Fin t → Eˣ` such that `b ↦ (β b : E) ^ n'` is
injective on `Fin t` and fixed pointwise by `σ`. -/
theorem exists_mulCoset_quadratic_config {E : Type*} [Field E] [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n' t : ℕ}
    (hn' : n' ∣ Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1)
    (ht : t ≤ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1) /
      (n' / Nat.gcd n' (Nat.card (σ.eqLocusField (RingHom.id E)) + 1))) :
    ∃ (G : Subgroup Eˣ) (β : Fin t → Eˣ),
      Nat.card G = n' ∧
      Function.Injective (fun b : Fin t ↦ (β b : E) ^ n') ∧
      ∀ b : Fin t, σ ((β b : E) ^ n') = (β b : E) ^ n' := by
  classical
  let _ := Fintype.ofFinite E
  let K₀ := σ.eqLocusField (RingHom.id E)
  let q := Nat.card K₀
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have hcardE : Fintype.card E = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)
  have hq2_ge : 4 ≤ q ^ 2 := by nlinarith
  have hq2_pos : 0 < q ^ 2 - 1 := by omega
  have hn'_pos : 0 < n' := by
    rcases eq_or_ne n' 0 with rfl | h0
    · exact absurd (Nat.eq_zero_of_zero_dvd hn') hq2_pos.ne'
    · omega
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord_ω : orderOf ω = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_eq_fintype_card, Fintype.card_units,
      hcardE]
  let d := (q ^ 2 - 1) / n'
  have hd_mul : d * n' = q ^ 2 - 1 := Nat.div_mul_cancel hn'
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_right (hd_mul.symm ▸ hq2_pos)
  let G : Subgroup Eˣ := Subgroup.zpowers (ω ^ d)
  have hG_card : Nat.card G = n' := by
    have hgcd : Nat.gcd (q ^ 2 - 1) d = d := Nat.gcd_eq_right ⟨n', hd_mul.symm⟩
    rw [Nat.card_zpowers, orderOf_pow' ω hd_pos.ne', hord_ω, hgcd, ← hd_mul,
      Nat.mul_div_right _ hd_pos]
  let n₂ := Nat.gcd n' (q + 1)
  let n₁ := n' / n₂
  have hn₂_pos : 0 < n₂ := Nat.gcd_pos_of_pos_left _ hn'_pos
  have hn₁₂ : n₁ * n₂ = n' := Nat.div_mul_cancel (Nat.gcd_dvd_left n' (q + 1))
  have hn₁_pos : 0 < n₁ := Nat.pos_of_mul_pos_right (hn₁₂.symm ▸ hn'_pos)
  have hq1_div : ((q + 1) / n₂) * n₂ = q + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right n' (q + 1))
  let β : Fin t → Eˣ := fun b ↦ ω ^ ((b : ℕ) * ((q + 1) / n₂))
  have hβ_pow (b : Fin t) : β b ^ n' = ω ^ ((b : ℕ) * n₁ * (q + 1)) := by
    dsimp only [β]
    rw [← pow_mul]
    congr 1
    calc (b : ℕ) * ((q + 1) / n₂) * n'
        = (b : ℕ) * ((q + 1) / n₂) * (n₁ * n₂) := by rw [hn₁₂]
      _ = (b : ℕ) * n₁ * (((q + 1) / n₂) * n₂) := by ring
      _ = (b : ℕ) * n₁ * (q + 1) := by rw [hq1_div]
  have hq_fac : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  refine ⟨G, β, hG_card, ?_, ?_⟩
  · intro b₁ b₂ hEq
    have huEq : β b₁ ^ n' = β b₂ ^ n' :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val] using hEq)
    rw [hβ_pow b₁, hβ_pow b₂] at huEq
    have hlt_imp {i j : Fin t} (hij : (i : ℕ) < (j : ℕ))
        (hp : ω ^ ((i : ℕ) * n₁ * (q + 1)) = ω ^ ((j : ℕ) * n₁ * (q + 1))) : False := by
      let k := (j : ℕ) - (i : ℕ)
      have hk_pos : 0 < k := by omega
      have hk_lt : k < (q - 1) / n₁ := by
        have hj : (j : ℕ) < t := j.2
        have ht' : t ≤ (q - 1) / n₁ := ht
        omega
      have hk_n1 : k * n₁ < q - 1 := by
        have h1 : (k + 1) * n₁ ≤ ((q - 1) / n₁) * n₁ :=
          Nat.mul_le_mul_right n₁ hk_lt
        have h2 : ((q - 1) / n₁) * n₁ ≤ q - 1 := Nat.div_mul_le_self (q - 1) n₁
        nlinarith
      have hexp_pos : 0 < k * n₁ * (q + 1) :=
        Nat.mul_pos (Nat.mul_pos hk_pos hn₁_pos) (by omega)
      have hexp_lt : k * n₁ * (q + 1) < orderOf ω := by
        rw [hord_ω, ← hq_fac, mul_comm (q + 1)]
        exact Nat.mul_lt_mul_of_pos_right hk_n1 (by omega)
      have hsplit_exp : (j : ℕ) * n₁ * (q + 1) =
          (i : ℕ) * n₁ * (q + 1) + k * n₁ * (q + 1) := by
        have hji : (j : ℕ) = (i : ℕ) + k := by omega
        rw [hji, Nat.add_mul, Nat.add_mul]
      rw [hsplit_exp, pow_add] at hp
      have hone : ω ^ (k * n₁ * (q + 1)) = 1 :=
        mul_left_cancel (hp.symm.trans (mul_one _).symm)
      exact pow_ne_one_of_lt_orderOf hexp_pos.ne' hexp_lt hone
    rcases lt_trichotomy (b₁ : ℕ) (b₂ : ℕ) with hlt | heq | hgt
    · exact False.elim (hlt_imp hlt huEq)
    · exact Fin.ext heq
    · exact False.elim (hlt_imp hgt huEq.symm)
  · intro b
    rw [FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := σ)]
    have hval : ((β b : E) ^ n') ^ q = (((β b ^ n') ^ q : Eˣ) : E) := by
      simp [Units.val_pow_eq_pow_val]
    have hpow_q1 : (β b ^ n') ^ (q - 1) = 1 := by
      rw [hβ_pow b, ← pow_mul]
      have hexp : (b : ℕ) * n₁ * (q + 1) * (q - 1) = (q ^ 2 - 1) * ((b : ℕ) * n₁) := by
        calc (b : ℕ) * n₁ * (q + 1) * (q - 1)
            = ((q + 1) * (q - 1)) * ((b : ℕ) * n₁) := by ring
          _ = (q ^ 2 - 1) * ((b : ℕ) * n₁) := by rw [hq_fac]
      rw [hexp, pow_mul, ← hord_ω, pow_orderOf_eq_one, one_pow]
    have hu_fix : (β b ^ n') ^ q = β b ^ n' := by
      have hq_eq : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq_eq, pow_succ, hpow_q1, one_mul]
    rw [hval, hu_fix, Units.val_pow_eq_pow_val]

end MultiplicativeCosets

end LinearCode

end TauCeti

end
