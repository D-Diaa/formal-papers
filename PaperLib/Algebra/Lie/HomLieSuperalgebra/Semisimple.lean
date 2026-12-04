module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.LinearAlgebra.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Semisimple

/-!
# Semisimple Even Endomorphisms and Graded Invariant Complements

This module develops the graded invariant complement theory for semisimple even endomorphisms on
`ZMod 2`-graded modules (superspaces).

## Main definitions

- `PaperLib.Superalgebra.restrictEven`: restriction of an even endomorphism `θ : M →ₗ[R] M` to
  the homogeneous summand `ℳ i`.
- `PaperLib.Superalgebra.quotientLiftEnd`: induced endomorphism on `M ⧸ S` for a `θ`-invariant
  submodule `S`.
- `PaperLib.Superalgebra.equivariantSectionOfCompl`: linear section `M ⧸ S →ₗ[R] M` induced by a
  complementary submodule `W` (`IsCompl S W`).

## Main results

- `PaperLib.Superalgebra.isSemisimple_iff_restrictEven`: `Module.End.IsSemisimple θ` holds iff
  both `restrictEven ℳ θ hθ 0` and `restrictEven ℳ θ hθ 1` are semisimple.
- `PaperLib.Superalgebra.exists_isCompl_isGradedSubmodule_invariant`: if
  `Module.End.IsSemisimple θ`, every graded `θ`-invariant submodule `S ≤ M` admits a graded
  `θ`-invariant complement `W ≤ M` (`IsCompl S W`).
- `PaperLib.Superalgebra.map_eq_self_of_isCompl_of_surjective`: when `θ` is surjective and
  `IsCompl S W` with both `S` and `W` `θ`-invariant, `Submodule.map θ S = S` and
  `Submodule.map θ W = W`.
- `PaperLib.Superalgebra.equivariantSectionOfCompl_spec`,
  `PaperLib.Superalgebra.complOfEquivariantSection`, and
  `PaperLib.Superalgebra.equivariantSectionOfCompl_complOfEquivariantSection`: bijective
  correspondence between graded `θ`-invariant complements to `S` and even `θ`-equivariant linear
  sections `M ⧸ S →ₗ[R] M`.
- `PaperLib.Superalgebra.isSemisimple_quotientLift`: semisimplicity passes to the induced
  endomorphism on `M ⧸ S` for any `θ`-invariant submodule `S`.
- `PaperLib.Superalgebra.isSemisimple_of_span_eigenvectors` and
  `PaperLib.Superalgebra.isSemisimple_of_scalar_on_graded`: over a field `K`, any endomorphism
  spanned by eigenvectors (in particular acting as scalars on `ℳ 0` and `ℳ 1`) is semisimple.
- `PaperLib.Superalgebra.HomLieSuperalgebra.unipotentEvenAbelian_not_isCompl_invariant`: sharpness
  witness over any field `K`, showing the unipotent automorphism `θ(a, b) = (a + b, b)` on `K × K`
  leaves `K × {0}` invariant with no `θ`-invariant complement.

## References

- N. Bourbaki, *Algebra I. Chapters 1–3*, Springer, Berlin, 1998, ISBN:3-540-64243-9.
- V. G. Kac, *Lie superalgebras*, Adv. Math. **26** (1977), 8–96,
  doi:10.1016/0001-8708(77)90017-2.
- M. Scheunert, *The Theory of Lie Superalgebras*, Lecture Notes in Math. 716, Springer, Berlin,
  1979, doi:10.1007/bfb0070929.
-/

public section

open _root_.Superalgebra

namespace PaperLib.Superalgebra

open Polynomial

section EvenRestriction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- Restriction of an even `R`-linear endomorphism `θ` (`∀ i x, x ∈ ℳ i → θ x ∈ ℳ i`) to the
homogeneous summand `ℳ i`. -/
@[expose]
def restrictEven (θ : M →ₗ[R] M) (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i)
    (i : ZMod 2) : Module.End R ↥(ℳ i) :=
  θ.restrict (fun _ hx ↦ hθ hx)

theorem restrictEven_def (θ : M →ₗ[R] M) (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i)
    (i : ZMod 2) :
    restrictEven ℳ θ hθ i = θ.restrict (fun _ hx ↦ hθ hx) := rfl

@[simp, grind =]
theorem coe_restrictEven_apply (θ : M →ₗ[R] M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) (i : ZMod 2) (x : ↥(ℳ i)) :
    (restrictEven ℳ θ hθ i x : M) = θ (x : M) := rfl

theorem subtype_comp_restrictEven (θ : M →ₗ[R] M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) (i : ZMod 2) :
    (ℳ i).subtype.comp (restrictEven ℳ θ hθ i) = θ.comp (ℳ i).subtype := rfl

end EvenRestriction

section SemisimpleCharacterization

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- An even `R`-linear endomorphism `θ` is semisimple on `(M, ℳ)` if and only if its
restrictions to `ℳ 0` and `ℳ 1` are both semisimple. -/
theorem isSemisimple_iff_restrictEven (θ : Module.End R M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) :
    θ.IsSemisimple ↔
      (restrictEven ℳ θ hθ 0).IsSemisimple ∧ (restrictEven ℳ θ hθ 1).IsSemisimple := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · exact Module.End.IsSemisimple.of_injective h (ℳ 0).subtype Subtype.val_injective
      (subtype_comp_restrictEven ℳ θ hθ 0)
  · exact Module.End.IsSemisimple.of_injective h (ℳ 1).subtype Subtype.val_injective
      (subtype_comp_restrictEven ℳ θ hθ 1)
  · have hm : ∀ i : ZMod 2, (restrictEven ℳ θ hθ i).IsSemisimple := fun i ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> assumption
    let toAE (i : ZMod 2) :
        Module.AEval' (restrictEven ℳ θ hθ i) →ₗ[R[X]] Module.AEval' θ :=
      LinearMap.ofAEval _ ((Module.AEval'.of θ).toLinearMap.comp (ℳ i).subtype) fun x ↦ by
        simp [Module.AEval'.X_smul_of]
    have hrange : ∀ i : ZMod 2,
        IsSemisimpleModule R[X] (LinearMap.range (toAE i)) := fun i ↦ by
      have : IsSemisimpleModule R[X] (Module.AEval' (restrictEven ℳ θ hθ i)) := hm i
      exact IsSemisimpleModule.of_surjective (LinearMap.rangeRestrict (toAE i))
        (LinearMap.surjective_rangeRestrict (toAE i))
    have hsup : (LinearMap.range (toAE 0)) ⊔ (LinearMap.range (toAE 1)) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := (Module.AEval'.of θ).surjective y
      have h0 : Module.AEval'.of θ (proj ℳ 0 x) ∈ LinearMap.range (toAE 0) :=
        ⟨Module.AEval'.of (restrictEven ℳ θ hθ 0) ⟨proj ℳ 0 x, proj_mem ℳ 0 x⟩, rfl⟩
      have h1 : Module.AEval'.of θ (proj ℳ 1 x) ∈ LinearMap.range (toAE 1) :=
        ⟨Module.AEval'.of (restrictEven ℳ θ hθ 1) ⟨proj ℳ 1 x, proj_mem ℳ 1 x⟩, rfl⟩
      have hsum : Module.AEval'.of θ x =
          Module.AEval'.of θ (proj ℳ 0 x) + Module.AEval'.of θ (proj ℳ 1 x) := by
        rw [← map_add, proj_zero_add_proj_one]
      rw [hsum]
      exact Submodule.add_mem_sup h0 h1
    change IsSemisimpleModule R[X] (Module.AEval' θ)
    have hs0 : IsSemisimpleModule R[X] (LinearMap.range (toAE 0)) := hrange 0
    have hs1 : IsSemisimpleModule R[X] (LinearMap.range (toAE 1)) := hrange 1
    exact isSemisimpleModule_of_isSemisimpleModule_submodule'
      (p := Bool.rec (LinearMap.range (toAE 1)) (LinearMap.range (toAE 0)))
      (fun b ↦ by cases b <;> assumption)
      (by simpa [iSup_bool_eq] using hsup)

end SemisimpleCharacterization

section GradedInvariantComplement

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- If `θ` is semisimple and even on `(M, ℳ)`, then every graded `θ`-invariant submodule `S`
admits a graded `θ`-invariant complementary submodule `W` (`IsCompl S W`). -/
theorem exists_isCompl_isGradedSubmodule_invariant {θ : Module.End R M} (hθ_ss : θ.IsSemisimple)
    (hθ_even : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i)
    {S : Submodule R M} (hS_gr : IsGradedSubmodule ℳ S) (hS_inv : ∀ x ∈ S, θ x ∈ S) :
    ∃ W : Submodule R M, IsGradedSubmodule ℳ W ∧ (∀ x ∈ W, θ x ∈ W) ∧ IsCompl S W := by
  have hcomp := (isSemisimple_iff_restrictEven ℳ θ hθ_even).mp hθ_ss
  have exists_piece : ∀ i : ZMod 2, ∃ W_i : Submodule R ↥(ℳ i),
      W_i ∈ (restrictEven ℳ θ hθ_even i).invtSubmodule ∧
        IsCompl (S.comap (ℳ i).subtype) W_i := fun i ↦ by
    have hss_i : (restrictEven ℳ θ hθ_even i).IsSemisimple := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> [exact hcomp.1; exact hcomp.2]
    have hS_i : S.comap (ℳ i).subtype ∈ (restrictEven ℳ θ hθ_even i).invtSubmodule := by
      intro x hx
      exact hS_inv (x : M) hx
    exact (Module.End.isSemisimple_iff.mp hss_i) _ hS_i
  obtain ⟨W₀, hW₀_inv, hW₀_compl⟩ := exists_piece 0
  obtain ⟨W₁, hW₁_inv, hW₁_compl⟩ := exists_piece 1
  let W : Submodule R M := W₀.map (ℳ 0).subtype ⊔ W₁.map (ℳ 1).subtype
  have hW_mem : ∀ x, x ∈ W ↔ proj ℳ 0 x ∈ W₀.map (ℳ 0).subtype ∧
      proj ℳ 1 x ∈ W₁.map (ℳ 1).subtype := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · rw [Submodule.mem_sup] at hx
      rcases hx with ⟨y₀, hy₀, y₁, hy₁, rfl⟩
      rcases Submodule.mem_map.mp hy₀ with ⟨z₀, hz₀, rfl⟩
      rcases Submodule.mem_map.mp hy₁ with ⟨z₁, hz₁, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [Submodule.coe_subtype, map_add]
        rw [proj_of_mem_same ℳ z₀.2, proj_of_mem_ne ℳ z₁.2 (by decide), add_zero]
        exact Submodule.mem_map.mpr ⟨z₀, hz₀, rfl⟩
      · simp only [Submodule.coe_subtype, map_add]
        rw [proj_of_mem_ne ℳ z₀.2 (by decide), proj_of_mem_same ℳ z₁.2, zero_add]
        exact Submodule.mem_map.mpr ⟨z₁, hz₁, rfl⟩
    · rw [← proj_zero_add_proj_one ℳ x]
      exact Submodule.add_mem_sup h0 h1
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i x hx
    have ⟨h0, h1⟩ := (hW_mem x).mp hx
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact Submodule.mem_sup_left h0
    · exact Submodule.mem_sup_right h1
  · intro x hx
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨y₀, hy₀, y₁, hy₁, rfl⟩
    rcases Submodule.mem_map.mp hy₀ with ⟨z₀, hz₀, rfl⟩
    rcases Submodule.mem_map.mp hy₁ with ⟨z₁, hz₁, rfl⟩
    rw [map_add]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Submodule.mem_map.mpr ⟨restrictEven ℳ θ hθ_even 0 z₀, hW₀_inv hz₀, rfl⟩
    · exact Submodule.mem_map.mpr ⟨restrictEven ℳ θ hθ_even 1 z₁, hW₁_inv hz₁, rfl⟩
  · rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr fun x ⟨hxS, hxW⟩ ↦ ?_),
        codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · have ⟨h0, h1⟩ := (hW_mem x).mp hxW
      rcases Submodule.mem_map.mp h0 with ⟨z₀, hz₀, hz₀_eq⟩
      rcases Submodule.mem_map.mp h1 with ⟨z₁, hz₁, hz₁_eq⟩
      have hs0 : z₀ ∈ S.comap (ℳ 0).subtype := by
        simpa only [Submodule.mem_comap, Submodule.coe_subtype, hz₀_eq] using hS_gr 0 x hxS
      have hs1 : z₁ ∈ S.comap (ℳ 1).subtype := by
        simpa only [Submodule.mem_comap, Submodule.coe_subtype, hz₁_eq] using hS_gr 1 x hxS
      have hz0_zero : z₀ = 0 := hW₀_compl.disjoint.le_bot ⟨hs0, hz₀⟩
      have hz1_zero : z₁ = 0 := hW₁_compl.disjoint.le_bot ⟨hs1, hz₁⟩
      rw [← proj_zero_add_proj_one ℳ x, ← hz₀_eq, ← hz₁_eq, hz0_zero, hz1_zero,
        map_zero, map_zero, add_zero]
    · have hp0 : (⟨proj ℳ 0 x, proj_mem ℳ 0 x⟩ : ↥(ℳ 0)) ∈
          S.comap (ℳ 0).subtype ⊔ W₀ := hW₀_compl.codisjoint.eq_top ▸ trivial
      have hp1 : (⟨proj ℳ 1 x, proj_mem ℳ 1 x⟩ : ↥(ℳ 1)) ∈
          S.comap (ℳ 1).subtype ⊔ W₁ := hW₁_compl.codisjoint.eq_top ▸ trivial
      rw [Submodule.mem_sup] at hp0 hp1
      rcases hp0 with ⟨s₀, hs₀, w₀, hw₀, hsum₀⟩
      rcases hp1 with ⟨s₁, hs₁, w₁, hw₁, hsum₁⟩
      have h0_val : (s₀ : M) + (w₀ : M) = proj ℳ 0 x := congrArg Subtype.val hsum₀
      have h1_val : (s₁ : M) + (w₁ : M) = proj ℳ 1 x := congrArg Subtype.val hsum₁
      rw [← proj_zero_add_proj_one ℳ x, ← h0_val, ← h1_val, add_add_add_comm]
      exact Submodule.add_mem_sup (S.add_mem hs₀ hs₁)
        (Submodule.add_mem_sup (Submodule.mem_map.mpr ⟨w₀, hw₀, rfl⟩)
          (Submodule.mem_map.mpr ⟨w₁, hw₁, rfl⟩))

/-- If `θ : M →ₗ[R] M` is surjective and `IsCompl S W` holds with both `S` and `W` `θ`-invariant,
then `Submodule.map θ S = S` and `Submodule.map θ W = W`. -/
theorem map_eq_self_of_isCompl_of_surjective {θ : M →ₗ[R] M} (hθ_surj : Function.Surjective θ)
    {S W : Submodule R M} (hcompl : IsCompl S W)
    (hS : ∀ x ∈ S, θ x ∈ S) (hW : ∀ x ∈ W, θ x ∈ W) :
    Submodule.map θ S = S ∧ Submodule.map θ W = W := by
  have half : ∀ {A B : Submodule R M}, IsCompl A B →
      (∀ x ∈ A, θ x ∈ A) → (∀ x ∈ B, θ x ∈ B) → Submodule.map θ A = A := by
    intro A B hc hA hB
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr hA) fun a ha ↦ ?_
    obtain ⟨y, hy⟩ := hθ_surj a
    have hy_top : y ∈ A ⊔ B := hc.codisjoint.eq_top ▸ trivial
    rw [Submodule.mem_sup] at hy_top
    rcases hy_top with ⟨a', ha', b', hb', rfl⟩
    have hdiff : a - θ a' = θ b' := by rw [← hy, map_add, add_sub_cancel_left]
    have hmem_inf : θ b' ∈ A ⊓ B := ⟨hdiff ▸ A.sub_mem ha (hA a' ha'), hB b' hb'⟩
    have hb0 : θ b' = 0 := hc.disjoint.le_bot hmem_inf
    rw [hb0, sub_eq_zero] at hdiff
    exact ⟨a', ha', hdiff.symm⟩
  exact ⟨half hcompl hS hW, half hcompl.symm hW hS⟩

end GradedInvariantComplement

section QuotientSections

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Given a graded `θ`-invariant submodule `S`, the induced even `R`-linear endomorphism
`barθ` on `M ⧸ S` satisfying `barθ (S.mkQ x) = S.mkQ (θ x)`. -/
@[expose]
def quotientLiftEnd (θ : M →ₗ[R] M) {S : Submodule R M} (hS_inv : ∀ x ∈ S, θ x ∈ S) :
    Module.End R (M ⧸ S) :=
  S.liftQ (S.mkQ.comp θ) fun _ hx ↦ (Submodule.Quotient.mk_eq_zero S).mpr (hS_inv _ hx)

@[simp, grind =]
theorem quotientLiftEnd_mk (θ : M →ₗ[R] M) {S : Submodule R M} (hS_inv : ∀ x ∈ S, θ x ∈ S)
    (x : M) :
    quotientLiftEnd θ hS_inv (Submodule.Quotient.mk (p := S) x) =
      Submodule.Quotient.mk (p := S) (θ x) := rfl

/-- Given a complement `W` to a submodule `S`, the composite `M ⧸ S ≃ₗ[R] W ↪ M` is a linear
section of `S.mkQ` with range `W`, which is even and `θ`-equivariant whenever `S` and `W` are
graded and `θ`-invariant. -/
@[expose]
noncomputable def equivariantSectionOfCompl {S W : Submodule R M} (hcompl : IsCompl S W) :
    (M ⧸ S) →ₗ[R] M :=
  W.subtype.comp (S.quotientEquivOfIsCompl W hcompl).toLinearMap

theorem equivariantSectionOfCompl_spec (θ : M →ₗ[R] M)
    {S W : Submodule R M} (hS_gr : IsGradedSubmodule ℳ S) (hS_inv : ∀ x ∈ S, θ x ∈ S)
    (hW_gr : IsGradedSubmodule ℳ W) (hW_inv : ∀ x ∈ W, θ x ∈ W) (hcompl : IsCompl S W) :
    let ψ := equivariantSectionOfCompl hcompl
    S.mkQ.comp ψ = LinearMap.id ∧
      θ.comp ψ = ψ.comp (quotientLiftEnd θ hS_inv) ∧
      (∀ i : ZMod 2, ∀ x ∈ ℳ i, ψ (S.mkQ x) ∈ ℳ i) ∧
      LinearMap.range ψ = W := by
  dsimp only
  set e := S.quotientEquivOfIsCompl W hcompl
  have he_inv : ∀ w : W, e.symm w = S.mkQ (w : M) := fun _ ↦ rfl
  have hsec : S.mkQ.comp (W.subtype.comp e.toLinearMap) = LinearMap.id := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨w, rfl⟩ := e.symm.surjective q
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
      Submodule.coe_subtype, LinearMap.id_apply, he_inv]
  refine ⟨hsec, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun q ↦ ?_
    obtain ⟨w, rfl⟩ := e.symm.surjective q
    have h1 : (W.subtype.comp e.toLinearMap) (e.symm w) = (w : M) := by
      simp [e.apply_symm_apply]
    have h2 : quotientLiftEnd θ hS_inv (e.symm w) =
        e.symm ⟨θ (w : M), hW_inv (w : M) w.2⟩ := rfl
    change θ ((W.subtype.comp e.toLinearMap) (e.symm w)) =
      (W.subtype.comp e.toLinearMap) (quotientLiftEnd θ hS_inv (e.symm w))
    simp only [h1, h2, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
      Submodule.coe_subtype]
  · intro i x hx
    have hx_top : x ∈ S ⊔ W := hcompl.codisjoint.eq_top ▸ trivial
    rw [Submodule.mem_sup] at hx_top
    rcases hx_top with ⟨s, hs, w, hw, hsw⟩
    have hpi : proj ℳ i s + proj ℳ i w = x := by
      have := congrArg (proj ℳ i) hsw
      rwa [map_add, proj_of_mem_same ℳ hx] at this
    have hqs : S.mkQ (proj ℳ i s) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (hS_gr i s hs)
    have hq_eq : S.mkQ x = S.mkQ (proj ℳ i w) := by
      rw [← hpi, map_add, hqs, zero_add]
    have hw_mem : proj ℳ i w ∈ W := hW_gr i w hw
    have happ : (W.subtype.comp e.toLinearMap) (S.mkQ (proj ℳ i w)) = proj ℳ i w := by
      have hsymm : S.mkQ (proj ℳ i w) = e.symm ⟨proj ℳ i w, hw_mem⟩ := rfl
      rw [LinearMap.comp_apply, hsymm, LinearEquiv.coe_coe, e.apply_symm_apply,
        Submodule.coe_subtype]
    dsimp only [equivariantSectionOfCompl]
    rw [hq_eq, happ]
    exact proj_mem ℳ i w
  · ext x
    simp only [equivariantSectionOfCompl, LinearMap.mem_range, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype]
    refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ (e q).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, ?_⟩⟩
    rw [e.apply_symm_apply]

/-- Conversely, the range of any even `θ`-equivariant linear section `ψ : M ⧸ S →ₗ[R] M` of `S.mkQ`
is a graded `θ`-invariant complement to `S` in `M`. -/
theorem complOfEquivariantSection (θ : M →ₗ[R] M)
    {S : Submodule R M} (hS_inv : ∀ x ∈ S, θ x ∈ S)
    (ψ : (M ⧸ S) →ₗ[R] M) (hsec : S.mkQ.comp ψ = LinearMap.id)
    (heq : θ.comp ψ = ψ.comp (quotientLiftEnd θ hS_inv))
    (heven : ∀ i : ZMod 2, ∀ x ∈ ℳ i, ψ (S.mkQ x) ∈ ℳ i) :
    IsGradedSubmodule ℳ (LinearMap.range ψ) ∧
      (∀ y ∈ LinearMap.range ψ, θ y ∈ LinearMap.range ψ) ∧
      IsCompl S (LinearMap.range ψ) := by
  have hmk_psi : ∀ q, S.mkQ (ψ q) = q := fun q ↦ LinearMap.congr_fun hsec q
  refine ⟨?_, ?_, ?_⟩
  · intro i y hy
    rcases LinearMap.mem_range.mp hy with ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    have hproj : proj ℳ i (ψ (S.mkQ x)) = ψ (S.mkQ (proj ℳ i x)) := by
      have h0 : ψ (S.mkQ (proj ℳ 0 x)) ∈ ℳ 0 := heven 0 (proj ℳ 0 x) (proj_mem ℳ 0 x)
      have h1 : ψ (S.mkQ (proj ℳ 1 x)) ∈ ℳ 1 := heven 1 (proj ℳ 1 x) (proj_mem ℳ 1 x)
      have hsum : ψ (S.mkQ x) = ψ (S.mkQ (proj ℳ 0 x)) + ψ (S.mkQ (proj ℳ 1 x)) := by
        rw [← map_add, ← map_add, proj_zero_add_proj_one]
      rw [hsum, map_add]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [proj_of_mem_same ℳ h0, proj_of_mem_ne ℳ h1 (by decide), add_zero]
      · rw [proj_of_mem_ne ℳ h0 (by decide), proj_of_mem_same ℳ h1, zero_add]
    rw [hproj]
    exact ⟨S.mkQ (proj ℳ i x), rfl⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨quotientLiftEnd θ hS_inv q, (LinearMap.congr_fun heq q).symm⟩
  · rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr ?_),
        codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · rintro y ⟨hyS, q, rfl⟩
      have hq0 : q = 0 := by rw [← hmk_psi q]; exact (Submodule.Quotient.mk_eq_zero S).mpr hyS
      rw [hq0, map_zero]
    · have hxS : x - ψ (S.mkQ x) ∈ S := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change S.mkQ (x - ψ (S.mkQ x)) = 0
        rw [map_sub, hmk_psi, sub_self]
      rw [← sub_add_cancel x (ψ (S.mkQ x))]
      exact Submodule.add_mem_sup hxS ⟨S.mkQ x, rfl⟩

/-- The reverse inverse identity for the bijection between graded `θ`-invariant complements
and even `θ`-equivariant sections: taking the section associated to `LinearMap.range ψ` recovers
`ψ`. -/
theorem equivariantSectionOfCompl_complOfEquivariantSection (θ : M →ₗ[R] M)
    {S : Submodule R M} (hS_inv : ∀ x ∈ S, θ x ∈ S)
    (ψ : (M ⧸ S) →ₗ[R] M) (hsec : S.mkQ.comp ψ = LinearMap.id)
    (heq : θ.comp ψ = ψ.comp (quotientLiftEnd θ hS_inv))
    (heven : ∀ i : ZMod 2, ∀ x ∈ ℳ i, ψ (S.mkQ x) ∈ ℳ i) :
    equivariantSectionOfCompl (complOfEquivariantSection ℳ θ hS_inv ψ hsec heq heven).2.2 =
      ψ := by
  refine LinearMap.ext fun q ↦ ?_
  let hcompl := (complOfEquivariantSection ℳ θ hS_inv ψ hsec heq heven).2.2
  let e := S.quotientEquivOfIsCompl (LinearMap.range ψ) hcompl
  have hq : e.symm ⟨ψ q, q, rfl⟩ = q := LinearMap.congr_fun hsec q
  change (e q : M) = ψ q
  calc
    (e q : M) = (e (e.symm ⟨ψ q, q, rfl⟩) : M) := by rw [hq]
    _ = ψ q := by rw [e.apply_symm_apply]

/-- Stability of semisimplicity under invariant quotients: if `θ` is semisimple on `M` and `S` is
a `θ`-invariant submodule, then the induced quotient endomorphism `quotientLiftEnd θ hS_inv` is
semisimple on `M ⧸ S`. -/
theorem isSemisimple_quotientLift (θ : Module.End R M) (hθ_ss : θ.IsSemisimple)
    {S : Submodule R M} (hS_inv : ∀ x ∈ S, θ x ∈ S) :
    (quotientLiftEnd θ hS_inv).IsSemisimple := by
  have hS_inv' : S ∈ θ.invtSubmodule := fun _ hx ↦ hS_inv _ hx
  obtain ⟨W, hW_inv, hcompl⟩ := (Module.End.isSemisimple_iff.mp hθ_ss) S hS_inv'
  have hW_ss : Module.End.IsSemisimple (θ.restrict hW_inv) := hθ_ss.restrict hW_inv
  let e : (M ⧸ S) ≃ₗ[R] W := S.quotientEquivOfIsCompl W hcompl
  refine (LinearEquiv.isSemisimple_iff (quotientLiftEnd θ hS_inv) (θ.restrict hW_inv) e ?_).mpr
    hW_ss
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨w, rfl⟩ := e.symm.surjective q
  have hsymm : e.symm w = S.mkQ (w : M) := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
  rw [hsymm, Submodule.mkQ_apply, quotientLiftEnd_mk]
  exact e.apply_symm_apply (θ.restrict hW_inv w)

end QuotientSections

section FieldDiagonalizable

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Over a field `K`, an endomorphism `θ` is semisimple if `M` is spanned by eigenvectors of `θ`. -/
theorem isSemisimple_of_span_eigenvectors (θ : Module.End K M)
    (hspan : Submodule.span K {v : M | ∃ c : K, θ v = c • v} = ⊤) : θ.IsSemisimple := by
  have hle : Submodule.span K {v : M | ∃ c : K, θ v = c • v} ≤ ⨆ μ : K, θ.eigenspace μ :=
    Submodule.span_le.mpr fun _ ⟨c, hvc⟩ ↦
      Submodule.mem_iSup_of_mem c (Module.End.mem_eigenspace_iff.mpr hvc)
  exact TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (top_le_iff.mp (hspan ▸ hle))

/-- Over a field `K`, an endomorphism acting as a scalar on `ℳ 0` and as a scalar on `ℳ 1` is
semisimple. -/
theorem isSemisimple_of_scalar_on_graded (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ]
    (θ : Module.End K M) (c₀ c₁ : K)
    (h0 : ∀ x ∈ ℳ 0, θ x = c₀ • x) (h1 : ∀ x ∈ ℳ 1, θ x = c₁ • x) : θ.IsSemisimple := by
  refine isSemisimple_of_span_eigenvectors θ (eq_top_iff.mpr fun x _ ↦ ?_)
  rw [← proj_zero_add_proj_one ℳ x]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.subset_span ⟨c₀, h0 _ (proj_mem ℳ 0 x)⟩
  · exact Submodule.subset_span ⟨c₁, h1 _ (proj_mem ℳ 1 x)⟩

end FieldDiagonalizable

end PaperLib.Superalgebra

namespace PaperLib.Superalgebra.HomLieSuperalgebra

section SharpnessWitness

/-- Over any field `K`, the unipotent automorphism `θ(a, b) = (a + b, b)` on `K × K` leaves
`S = K × {0}` invariant while admitting no `θ`-invariant complement `W` (demonstrating sharpness of
semisimplicity in `exists_isCompl_isGradedSubmodule_invariant`). -/
theorem unipotentEvenAbelian_not_isCompl_invariant (K : Type*) [Field K] :
    let θ : (K × K) →ₗ[K] (K × K) :=
      { toFun := fun x ↦ (x.1 + x.2, x.2)
        map_add' := fun x y ↦ Prod.ext (by simp; ring) (by simp)
        map_smul' := fun r x ↦ Prod.ext (by simp; ring) (by simp) }
    let S : Submodule K (K × K) := LinearMap.range (LinearMap.inl K K K)
    Function.Bijective θ ∧ (∀ x ∈ S, θ x ∈ S) ∧
      ¬ ∃ W : Submodule K (K × K), (∀ x ∈ W, θ x ∈ W) ∧ IsCompl S W := by
  intro θ S
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    have h2 : (θ x).2 = (θ y).2 := congrArg Prod.snd hxy
    have h1 : (θ x).1 = (θ y).1 := congrArg Prod.fst hxy
    change x.2 = y.2 at h2
    change x.1 + x.2 = y.1 + y.2 at h1
    exact Prod.ext (by rw [h2] at h1; exact add_right_cancel h1) h2
  · intro y
    refine ⟨(y.1 - y.2, y.2), Prod.ext (sub_add_cancel y.1 y.2) rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, Prod.ext (by simp [θ]) rfl⟩
  · rintro ⟨W, hW_inv, hcompl⟩
    have htop : ((0 : K), (1 : K)) ∈ S ⊔ W := hcompl.codisjoint.eq_top ▸ trivial
    rw [Submodule.mem_sup] at htop
    rcases htop with ⟨s, hs, w, hw, hsw⟩
    rcases hs with ⟨c, rfl⟩
    have hw2 : w.2 = 1 := by simpa using congrArg Prod.snd hsw
    have hw_sub : θ w - w ∈ W := W.sub_mem (hW_inv w hw) hw
    have hdiff_eq : θ w - w = (1, 0) := by
      ext
      · change (w.1 + w.2) - w.1 = 1
        rw [add_sub_cancel_left, hw2]
      · change w.2 - w.2 = 0
        rw [sub_self]
    have h10_W : ((1 : K), (0 : K)) ∈ W := hdiff_eq ▸ hw_sub
    have h10_S : ((1 : K), (0 : K)) ∈ S := ⟨1, rfl⟩
    have h10_zero : ((1 : K), (0 : K)) = 0 := hcompl.disjoint.le_bot ⟨h10_S, h10_W⟩
    exact one_ne_zero (congrArg Prod.fst h10_zero)

end SharpnessWitness

end PaperLib.Superalgebra.HomLieSuperalgebra
