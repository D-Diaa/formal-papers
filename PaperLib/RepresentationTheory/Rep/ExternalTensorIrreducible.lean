module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.SU2.Irreducible
public import TauCeti.RepresentationTheory.Tensor.External
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Schur Scalarity, Subrepresentation Dichotomy, and Irreducibility of External Tensor Products

This module develops Schur's lemma, subrepresentation dichotomies, one-dimensional character
rigidity for commutative monoids, external tensor product irreducibility and factor decoupling,
and the reducibility of the tensor square of the fundamental $\mathrm{SU}(2)$ representation:

1. **Lattice dichotomy and indecomposability**: every subrepresentation of an irreducible
   representation is `⊥` or `⊤` (`Superselection.subrepresentation_eq_bot_or_top`), and no
   irreducible representation decomposes as a direct product of two nontrivial representations
   (`Superselection.not_nonempty_equiv_prod_of_isIrreducible`).
2. **Schur scalarity and idempotent rigidity**: over an algebraically closed field, every
   self-intertwiner of a finite-dimensional irreducible representation is a scalar multiple of the
   identity (`Superselection.intertwiningMap_eq_smul_id_of_isIrreducible`), and over any field no
   nontrivial intertwining idempotent exists on an irreducible representation
   (`Superselection.no_nontrivial_intertwining_idempotent`).
3. **Irreducible representations of commutative monoids**: every finite-dimensional irreducible
   representation of a commutative monoid over an algebraically closed field has dimension `1` and
   acts through a multiplicative scalar character
   (`Superselection.finrank_eq_one_and_exists_char_of_isIrreducible_comm`).
4. **External tensor products and factor decoupling**: over any field, irreducibility of an
   external tensor product `ρ_G.externalTensor ρ_L` forces both `ρ_G` and `ρ_L` to be
   irreducible (`Superselection.isIrreducible_left_of_externalTensor`,
   `Superselection.isIrreducible_right_of_externalTensor`); over an algebraically closed field (and
   specifically $\mathbb{C}$), `ρ_G.externalTensor ρ_L` with finite-dimensional left factor is
   irreducible if and only if both factors are irreducible
   (`Superselection.isIrreducible_externalTensor_iff_of_isAlgClosed`,
   `Superselection.isIrreducible_externalTensor_iff`), while `(g, 1)` and `(1, l)` act on
   separate tensor factors (`Superselection.externalTensor_inl_apply`,
   `Superselection.externalTensor_inr_apply`).
5. **Fundamental $\mathrm{SU}(2)$ representation and its tensor square**: the two-dimensional
   fundamental representation `TauCeti.SU2.symPower 1` is irreducible
   (`Superselection.su2_spinHalf_isIrreducible`), whereas its tensor square
   `(TauCeti.SU2.symPower 1).tprod (TauCeti.SU2.symPower 1)` is reducible because it contains a
   one-dimensional invariant antisymmetric subrepresentation
   (`Superselection.su2_spinHalf_tprod_not_isIrreducible`).

## Main declarations

* `Superselection.subrepresentation_eq_bot_or_top`
* `Superselection.not_nonempty_equiv_prod_of_isIrreducible`
* `Superselection.no_nontrivial_intertwining_idempotent`
* `Superselection.intertwiningMap_eq_smul_id_of_isIrreducible`
* `Superselection.finrank_eq_one_and_exists_char_of_isIrreducible_comm`
* `Superselection.isIrreducible_left_of_externalTensor`
* `Superselection.isIrreducible_right_of_externalTensor`
* `Superselection.isIrreducible_externalTensor_iff_of_isAlgClosed`
* `Superselection.isIrreducible_externalTensor_iff`
* `Superselection.externalTensor_inl_apply`
* `Superselection.externalTensor_inr_apply`
* `Superselection.su2_spinHalf_isIrreducible`
* `Superselection.su2_spinHalf_tprod_not_isIrreducible`
-/

public section

open Matrix
open scoped TensorProduct

namespace Superselection

/-! ### 1. Subrepresentation Dichotomy and Direct-Product Indecomposability -/

section Field

variable {𝕜 G W : Type*} [Field 𝕜] [Monoid G] [AddCommGroup W] [Module 𝕜 W]

/-- Every subrepresentation of an irreducible representation is either `⊥` or `⊤`. -/
theorem subrepresentation_eq_bot_or_top {ρ : Representation 𝕜 G W}
    (hρ : Representation.IsIrreducible ρ) (S : Subrepresentation ρ) :
    S = ⊥ ∨ S = ⊤ :=
  hρ.eq_bot_or_eq_top S

/-- An irreducible representation cannot be equivalent to the direct product of two nontrivial
representations. -/
theorem not_nonempty_equiv_prod_of_isIrreducible
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module 𝕜 W₁] [AddCommGroup W₂] [Module 𝕜 W₂]
    {ρ : Representation 𝕜 G W} (hρ : Representation.IsIrreducible ρ)
    (ρ₁ : Representation 𝕜 G W₁) (ρ₂ : Representation 𝕜 G W₂)
    [Nontrivial W₁] [Nontrivial W₂] :
    IsEmpty (ρ.Equiv (ρ₁.prod ρ₂)) := by
  refine ⟨fun e ↦ ?_⟩
  let f : ρ₁.IntertwiningMap ρ :=
    e.symm.toIntertwiningMap.comp (Representation.IntertwiningMap.inl 𝕜 ρ₁ ρ₂)
  rcases hρ.eq_bot_or_eq_top f.range with hbot | htop
  · obtain ⟨w₁, hw₁⟩ := exists_ne (0 : W₁)
    have hmem : f w₁ ∈ (⊥ : Subrepresentation ρ) := hbot ▸ ⟨w₁, rfl⟩
    rw [← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_bot,
      Submodule.mem_bot] at hmem
    have hzero : e.symm (w₁, 0) = 0 := hmem
    have hpair : ((w₁, (0 : W₂)) : W₁ × W₂) = (0, 0) := by
      simpa using congrArg e hzero
    exact hw₁ (Prod.ext_iff.mp hpair).1
  · obtain ⟨w₂, hw₂⟩ := exists_ne (0 : W₂)
    have hmem : e.symm (0, w₂) ∈ f.range := htop ▸ Submodule.mem_top
    obtain ⟨w₁, hw₁⟩ := hmem
    have heq : e.symm (w₁, 0) = e.symm (0, w₂) := hw₁
    have hpair : ((w₁, (0 : W₂)) : W₁ × W₂) = (0, w₂) := by
      simpa using congrArg e heq
    exact hw₂ (Prod.ext_iff.mp hpair).2.symm

/-- No nontrivial invariant idempotent endomorphism can split an irreducible representation. -/
theorem no_nontrivial_intertwining_idempotent {ρ : Representation 𝕜 G W}
    (hρ : Representation.IsIrreducible ρ) (P : ρ.IntertwiningMap ρ) (hP : P * P = P) :
    P = 0 ∨ P = 1 := by
  classical
  let _ : Representation.IsIrreducible ρ := hρ
  let e := Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)
  have he : IsIdempotentElem (e P) := by
    rw [IsIdempotentElem, ← map_mul, hP]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with h0 | h1
  · exact Or.inl (e.injective (by simpa using h0))
  · exact Or.inr (e.injective (by simpa using h1))

end Field

/-! ### 2. Schur Scalarity and Commutative Monoid Characters over Algebraically Closed Fields -/

section AlgClosed

variable {𝕜 G W : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Monoid G] [AddCommGroup W] [Module 𝕜 W]
  [FiniteDimensional 𝕜 W]

/-- Over an algebraically closed field, every self-intertwiner of a finite-dimensional
irreducible representation is a scalar multiple of the identity intertwining map. -/
theorem intertwiningMap_eq_smul_id_of_isIrreducible {ρ : Representation 𝕜 G W}
    (hρ : Representation.IsIrreducible ρ) (T : ρ.IntertwiningMap ρ) :
    ∃ c : 𝕜, T = c • Representation.IntertwiningMap.id ρ := by
  let _ : Representation.IsIrreducible ρ := hρ
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective T
  exact ⟨c, hc.symm⟩

/-- Every finite-dimensional irreducible representation of a commutative monoid over an
algebraically closed field has dimension `1` and acts by a single multiplicative scalar
character `χ : G →* 𝕜`. -/
theorem finrank_eq_one_and_exists_char_of_isIrreducible_comm
    {G : Type*} [CommMonoid G] {ρ : Representation 𝕜 G W}
    (hρ : Representation.IsIrreducible ρ) :
    Module.finrank 𝕜 W = 1 ∧ ∃ χ : G →* 𝕜, ∀ (g : G) (w : W), ρ g w = χ g • w := by
  classical
  let _ : Representation.IsIrreducible ρ := hρ
  have hnt : Nontrivial W := hρ.nontrivial
  refine ⟨hρ.finrank_eq_one_of_isMulCommutative, ?_⟩
  have hscalar : ∀ g : G, ∃ c : 𝕜, ∀ w : W, ρ g w = c • w := fun g ↦ by
    let T : ρ.IntertwiningMap ρ :=
      { toLinearMap := ρ g
        isIntertwining' := fun h ↦ by
          ext w
          simp [← mul_apply_eq_comp, ← map_mul, mul_comm] }
    obtain ⟨c, hc⟩ := intertwiningMap_eq_smul_id_of_isIrreducible hρ T
    refine ⟨c, fun w ↦ ?_⟩
    simpa [T] using DFunLike.congr_fun hc w
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let χfun : G → 𝕜 := fun g ↦ Classical.choose (hscalar g)
  have hχspec : ∀ (g : G) (w : W), ρ g w = χfun g • w :=
    fun g ↦ Classical.choose_spec (hscalar g)
  refine ⟨
    { toFun := χfun
      map_one' := by
        apply smul_left_injective 𝕜 hw₀
        dsimp only
        rw [← hχspec 1 w₀, map_one, Module.End.one_eq_id, LinearMap.id_apply, one_smul]
      map_mul' := fun g₁ g₂ ↦ by
        apply smul_left_injective 𝕜 hw₀
        dsimp only
        rw [← hχspec (g₁ * g₂) w₀, map_mul, mul_apply_eq_comp, hχspec g₂ w₀,
          map_smul, hχspec g₁ w₀, smul_smul, mul_comm] },
    hχspec⟩

end AlgClosed

/-! ### 3. External Tensor Product Irreducibility and Factor Decoupling -/

section ExternalTensor

private def leftTensorSubrepresentation
    {𝕜 G L W_G W_L : Type*} [Field 𝕜] [Monoid G] [Monoid L]
    [AddCommGroup W_G] [Module 𝕜 W_G] [AddCommGroup W_L] [Module 𝕜 W_L]
    (ρ_G : Representation 𝕜 G W_G) (ρ_L : Representation 𝕜 L W_L)
    (S : Subrepresentation ρ_G) :
    Subrepresentation (ρ_G.externalTensor ρ_L) where
  toSubmodule := LinearMap.range (S.toSubmodule.subtype.rTensor W_L)
  apply_mem_toSubmodule := by
    rintro ⟨g, l⟩ _ ⟨z, rfl⟩
    refine ⟨TensorProduct.map (S.toRepresentation g) (ρ_L l) z, ?_⟩
    induction z using TensorProduct.inductionOn with
    | tmul s w =>
      simp only [Representation.externalTensor_apply, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul, Submodule.coe_subtype]
      rfl
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private def rightTensorSubrepresentation
    {𝕜 G L W_G W_L : Type*} [Field 𝕜] [Monoid G] [Monoid L]
    [AddCommGroup W_G] [Module 𝕜 W_G] [AddCommGroup W_L] [Module 𝕜 W_L]
    (ρ_G : Representation 𝕜 G W_G) (ρ_L : Representation 𝕜 L W_L)
    (T : Subrepresentation ρ_L) :
    Subrepresentation (ρ_G.externalTensor ρ_L) where
  toSubmodule := LinearMap.range (T.toSubmodule.subtype.lTensor W_G)
  apply_mem_toSubmodule := by
    rintro ⟨g, l⟩ _ ⟨z, rfl⟩
    refine ⟨TensorProduct.map (ρ_G g) (T.toRepresentation l) z, ?_⟩
    induction z using TensorProduct.inductionOn with
    | tmul w t =>
      simp only [Representation.externalTensor_apply, LinearMap.lTensor_tmul,
        TensorProduct.map_tmul, Submodule.coe_subtype]
      rfl
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem nontrivial_left_of_nontrivial_tensor
    {𝕜 W_G W_L : Type*} [Field 𝕜] [AddCommGroup W_G] [Module 𝕜 W_G]
    [AddCommGroup W_L] [Module 𝕜 W_L] (h : Nontrivial (W_G ⊗[𝕜] W_L)) :
    Nontrivial W_G := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hzero : ∀ z : W_G ⊗[𝕜] W_L, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [Subsingleton.elim x 0]
    | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
  obtain ⟨z, hz⟩ := exists_ne (0 : W_G ⊗[𝕜] W_L)
  exact hz (hzero z)

private theorem nontrivial_right_of_nontrivial_tensor
    {𝕜 W_G W_L : Type*} [Field 𝕜] [AddCommGroup W_G] [Module 𝕜 W_G]
    [AddCommGroup W_L] [Module 𝕜 W_L] (h : Nontrivial (W_G ⊗[𝕜] W_L)) :
    Nontrivial W_L := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hzero : ∀ z : W_G ⊗[𝕜] W_L, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [Subsingleton.elim y 0]
    | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
  obtain ⟨z, hz⟩ := exists_ne (0 : W_G ⊗[𝕜] W_L)
  exact hz (hzero z)

private theorem exists_dual_ne_zero
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {v : V} (hv : v ≠ 0) : ∃ φ : Module.Dual 𝕜 V, φ v ≠ 0 := by
  by_contra hzero
  push Not at hzero
  exact hv ((Module.forall_dual_apply_eq_zero_iff 𝕜 v).mp hzero)

/-- Over any field, if an external tensor product `ρ_G.externalTensor ρ_L` is irreducible, then
the left factor `ρ_G` is irreducible. -/
theorem isIrreducible_left_of_externalTensor
    {𝕜 G L W_G W_L : Type*} [Field 𝕜] [Monoid G] [Monoid L]
    [AddCommGroup W_G] [Module 𝕜 W_G] [AddCommGroup W_L] [Module 𝕜 W_L]
    {ρ_G : Representation 𝕜 G W_G} {ρ_L : Representation 𝕜 L W_L}
    (hGL : Representation.IsIrreducible (ρ_G.externalTensor ρ_L)) :
    Representation.IsIrreducible ρ_G := by
  have hntT : Nontrivial (W_G ⊗[𝕜] W_L) := hGL.nontrivial
  have hntG : Nontrivial W_G := nontrivial_left_of_nontrivial_tensor hntT
  have hntL : Nontrivial W_L := nontrivial_right_of_nontrivial_tensor hntT
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W_L)
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (𝕜 := 𝕜) hw₀
  let eval : W_G ⊗[𝕜] W_L →ₗ[𝕜] W_G :=
    (TensorProduct.rid 𝕜 W_G).toLinearMap ∘ₗ LinearMap.lTensor W_G φ
  refine ⟨fun S ↦ ?_⟩
  rcases hGL.eq_bot_or_eq_top (leftTensorSubrepresentation ρ_G ρ_L S) with hbot | htop
  · refine Or.inl (Subrepresentation.toSubmodule_injective (eq_bot_iff.mpr fun v hv ↦ ?_))
    have hmem : v ⊗ₜ[𝕜] w₀ ∈ (⊥ : Subrepresentation (ρ_G.externalTensor ρ_L)) := by
      rw [← hbot]
      exact ⟨⟨v, hv⟩ ⊗ₜ[𝕜] w₀, rfl⟩
    rw [← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_bot,
      Submodule.mem_bot] at hmem
    have hsmul : φ w₀ • v = 0 := by
      have h1 : eval (v ⊗ₜ[𝕜] w₀) = φ w₀ • v := by simp [eval]
      rw [← h1, hmem, map_zero]
    exact (smul_eq_zero.mp hsmul).resolve_left hφ
  · refine Or.inr (Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun v _ ↦ ?_))
    have heval_mem : ∀ z : S.toSubmodule ⊗[𝕜] W_L,
        eval ((S.toSubmodule.subtype.rTensor W_L) z) ∈ S.toSubmodule := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul s w =>
        simpa [eval] using S.toSubmodule.smul_mem (φ w) s.2
      | add z₁ z₂ ih₁ ih₂ =>
        simpa [map_add] using S.toSubmodule.add_mem ih₁ ih₂
    have hmem : v ⊗ₜ[𝕜] w₀ ∈ leftTensorSubrepresentation ρ_G ρ_L S := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨z, hz⟩ := hmem
    have hsmul : φ w₀ • v ∈ S.toSubmodule := by
      have h1 : eval (v ⊗ₜ[𝕜] w₀) = φ w₀ • v := by simp [eval]
      rw [← h1, ← hz]
      exact heval_mem z
    simpa [hφ] using S.toSubmodule.smul_mem (φ w₀)⁻¹ hsmul

/-- Over any field, if an external tensor product `ρ_G.externalTensor ρ_L` is irreducible, then
the right factor `ρ_L` is irreducible. -/
theorem isIrreducible_right_of_externalTensor
    {𝕜 G L W_G W_L : Type*} [Field 𝕜] [Monoid G] [Monoid L]
    [AddCommGroup W_G] [Module 𝕜 W_G] [AddCommGroup W_L] [Module 𝕜 W_L]
    {ρ_G : Representation 𝕜 G W_G} {ρ_L : Representation 𝕜 L W_L}
    (hGL : Representation.IsIrreducible (ρ_G.externalTensor ρ_L)) :
    Representation.IsIrreducible ρ_L := by
  have hntT : Nontrivial (W_G ⊗[𝕜] W_L) := hGL.nontrivial
  have hntG : Nontrivial W_G := nontrivial_left_of_nontrivial_tensor hntT
  have hntL : Nontrivial W_L := nontrivial_right_of_nontrivial_tensor hntT
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W_G)
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (𝕜 := 𝕜) hv₀
  let eval : W_G ⊗[𝕜] W_L →ₗ[𝕜] W_L :=
    (TensorProduct.lid 𝕜 W_L).toLinearMap ∘ₗ LinearMap.rTensor W_L φ
  refine ⟨fun T ↦ ?_⟩
  rcases hGL.eq_bot_or_eq_top (rightTensorSubrepresentation ρ_G ρ_L T) with hbot | htop
  · refine Or.inl (Subrepresentation.toSubmodule_injective (eq_bot_iff.mpr fun w hw ↦ ?_))
    have hmem : v₀ ⊗ₜ[𝕜] w ∈ (⊥ : Subrepresentation (ρ_G.externalTensor ρ_L)) := by
      rw [← hbot]
      exact ⟨v₀ ⊗ₜ[𝕜] ⟨w, hw⟩, rfl⟩
    rw [← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_bot,
      Submodule.mem_bot] at hmem
    have hsmul : φ v₀ • w = 0 := by
      have h1 : eval (v₀ ⊗ₜ[𝕜] w) = φ v₀ • w := by simp [eval]
      rw [← h1, hmem, map_zero]
    exact (smul_eq_zero.mp hsmul).resolve_left hφ
  · refine Or.inr (Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun w _ ↦ ?_))
    have heval_mem : ∀ z : W_G ⊗[𝕜] T.toSubmodule,
        eval ((T.toSubmodule.subtype.lTensor W_G) z) ∈ T.toSubmodule := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul v t =>
        simpa [eval] using T.toSubmodule.smul_mem (φ v) t.2
      | add z₁ z₂ ih₁ ih₂ =>
        simpa [map_add] using T.toSubmodule.add_mem ih₁ ih₂
    have hmem : v₀ ⊗ₜ[𝕜] w ∈ rightTensorSubrepresentation ρ_G ρ_L T := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨z, hz⟩ := hmem
    have hsmul : φ v₀ • w ∈ T.toSubmodule := by
      have h1 : eval (v₀ ⊗ₜ[𝕜] w) = φ v₀ • w := by simp [eval]
      rw [← h1, ← hz]
      exact heval_mem z
    simpa [hφ] using T.toSubmodule.smul_mem (φ v₀)⁻¹ hsmul

/-- Over an algebraically closed field, an external tensor product of representations (with
finite-dimensional left factor) is irreducible if and only if both factors are irreducible. -/
theorem isIrreducible_externalTensor_iff_of_isAlgClosed
    {𝕜 G L W_G W_L : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Monoid G] [Monoid L]
    [AddCommGroup W_G] [Module 𝕜 W_G] [AddCommGroup W_L] [Module 𝕜 W_L]
    [FiniteDimensional 𝕜 W_G]
    (ρ_G : Representation 𝕜 G W_G) (ρ_L : Representation 𝕜 L W_L) :
    Representation.IsIrreducible (ρ_G.externalTensor ρ_L) ↔
      Representation.IsIrreducible ρ_G ∧ Representation.IsIrreducible ρ_L :=
  ⟨fun hGL ↦ ⟨isIrreducible_left_of_externalTensor hGL,
      isIrreducible_right_of_externalTensor hGL⟩,
    fun ⟨hG, hL⟩ ↦ ρ_G.isIrreducible_externalTensor ρ_L hG hL⟩

/-- For complex representations of groups `G` and `L` with finite-dimensional left factor, the
external tensor product `ρ_G.externalTensor ρ_L` is irreducible if and only if both `ρ_G` and
`ρ_L` are irreducible. -/
theorem isIrreducible_externalTensor_iff
    {G L W_G W_L : Type*} [Group G] [Group L]
    [AddCommGroup W_G] [Module ℂ W_G] [AddCommGroup W_L] [Module ℂ W_L]
    [FiniteDimensional ℂ W_G]
    (ρ_G : Representation ℂ G W_G) (ρ_L : Representation ℂ L W_L) :
    Representation.IsIrreducible (ρ_G.externalTensor ρ_L) ↔
      Representation.IsIrreducible ρ_G ∧ Representation.IsIrreducible ρ_L :=
  isIrreducible_externalTensor_iff_of_isAlgClosed ρ_G ρ_L

/-- Decoupling of the left factor in an external tensor product: `(g, 1)` acts solely on the first
tensor factor. -/
theorem externalTensor_inl_apply
    {𝕜 G L W_G W_L : Type*} [CommSemiring 𝕜] [Monoid G] [Monoid L]
    [AddCommMonoid W_G] [Module 𝕜 W_G] [AddCommMonoid W_L] [Module 𝕜 W_L]
    (ρ_G : Representation 𝕜 G W_G) (ρ_L : Representation 𝕜 L W_L)
    (g : G) (v : W_G) (w : W_L) :
    (ρ_G.externalTensor ρ_L) (g, 1) (v ⊗ₜ w) = (ρ_G g v) ⊗ₜ w := by
  simp

/-- Decoupling of the right factor in an external tensor product: `(1, l)` acts solely on the
second tensor factor. -/
theorem externalTensor_inr_apply
    {𝕜 G L W_G W_L : Type*} [CommSemiring 𝕜] [Monoid G] [Monoid L]
    [AddCommMonoid W_G] [Module 𝕜 W_G] [AddCommMonoid W_L] [Module 𝕜 W_L]
    (ρ_G : Representation 𝕜 G W_G) (ρ_L : Representation 𝕜 L W_L)
    (l : L) (v : W_G) (w : W_L) :
    (ρ_G.externalTensor ρ_L) (1, l) (v ⊗ₜ w) = v ⊗ₜ (ρ_L l w) := by
  simp

end ExternalTensor

/-! ### 4. Tensor Square of the Fundamental `SU(2)` Representation -/

section SU2TensorSquare

/-- The fundamental 2-dimensional representation `TauCeti.SU2.symPower 1` of `SU(2)` is
irreducible. -/
theorem su2_spinHalf_isIrreducible :
    Representation.IsIrreducible (TauCeti.SU2.symPower 1) :=
  TauCeti.SU2.isIrreducible_symPower 1

private abbrev SpinHalfSpace : Type := Sym[ℂ]^1(Fin 2 → ℂ)

private noncomputable def spinHalfBasisVec (k : Fin 2) : SpinHalfSpace :=
  ⨂ₛ[ℂ] (_ : Fin 1), Pi.basisFun ℂ (Fin 2) k

private noncomputable def spinZeroSinglet : SpinHalfSpace ⊗[ℂ] SpinHalfSpace :=
  TensorProduct.tmul ℂ (spinHalfBasisVec 0) (spinHalfBasisVec 1) -
    TensorProduct.tmul ℂ (spinHalfBasisVec 1) (spinHalfBasisVec 0)

private theorem symmetricPower_finOne_add (x y : Fin 2 → ℂ) :
    (⨂ₛ[ℂ] (_ : Fin 1), (x + y)) =
      (⨂ₛ[ℂ] (_ : Fin 1), x) + (⨂ₛ[ℂ] (_ : Fin 1), y) := by
  have hxy : (fun _ : Fin 1 ↦ x + y) = Function.update (fun _ : Fin 1 ↦ x) 0 (x + y) := by
    ext i; fin_cases i; rfl
  have hx : (fun _ : Fin 1 ↦ x) = Function.update (fun _ : Fin 1 ↦ x) 0 x := by
    ext i; fin_cases i; rfl
  have hy : (fun _ : Fin 1 ↦ y) = Function.update (fun _ : Fin 1 ↦ x) 0 y := by
    ext i; fin_cases i; rfl
  rw [hxy]
  conv_rhs => rw [hx, hy]
  exact (SymmetricPower.tprod ℂ (ι := Fin 1) (M := Fin 2 → ℂ)).map_update_add
    (fun _ : Fin 1 ↦ x) 0 x y

private theorem symmetricPower_finOne_smul (c : ℂ) (x : Fin 2 → ℂ) :
    (⨂ₛ[ℂ] (_ : Fin 1), (c • x)) = c • (⨂ₛ[ℂ] (_ : Fin 1), x) := by
  have hcx : (fun _ : Fin 1 ↦ c • x) = Function.update (fun _ : Fin 1 ↦ x) 0 (c • x) := by
    ext i; fin_cases i; rfl
  have hx : (fun _ : Fin 1 ↦ x) = Function.update (fun _ : Fin 1 ↦ x) 0 x := by
    ext i; fin_cases i; rfl
  rw [hcx]
  conv_rhs => rw [hx]
  exact (SymmetricPower.tprod ℂ (ι := Fin 1) (M := Fin 2 → ℂ)).map_update_smul
    (fun _ : Fin 1 ↦ x) 0 c x

private theorem symPower_one_spinHalfBasisVec (g : TauCeti.SU2) (k : Fin 2) :
    TauCeti.SU2.symPower 1 g (spinHalfBasisVec k) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 k • spinHalfBasisVec 0 +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 k • spinHalfBasisVec 1 := by
  rw [spinHalfBasisVec, TauCeti.SU2.symPower_apply_tprod]
  have hvec : (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.basisFun ℂ (Fin 2) k =
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 k • Pi.basisFun ℂ (Fin 2) 0 +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 k • Pi.basisFun ℂ (Fin 2) 1 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec_single]
  simp_rw [hvec]
  rw [symmetricPower_finOne_add, symmetricPower_finOne_smul, symmetricPower_finOne_smul]
  rfl

private theorem tprod_symPower_one_singlet (g : TauCeti.SU2) :
    ((TauCeti.SU2.symPower 1).tprod (TauCeti.SU2.symPower 1)) g spinZeroSinglet =
      spinZeroSinglet := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
    rw [Matrix.det_fin_two] at h
    exact h
  calc
    ((TauCeti.SU2.symPower 1).tprod (TauCeti.SU2.symPower 1)) g spinZeroSinglet
      = (A 0 0 * A 1 1 - A 0 1 * A 1 0) •
            TensorProduct.tmul ℂ (spinHalfBasisVec 0) (spinHalfBasisVec 1) -
          (A 0 0 * A 1 1 - A 0 1 * A 1 0) •
            TensorProduct.tmul ℂ (spinHalfBasisVec 1) (spinHalfBasisVec 0) := by
        rw [spinZeroSinglet, map_sub, Representation.tprod_apply,
          TensorProduct.map_tmul, TensorProduct.map_tmul,
          symPower_one_spinHalfBasisVec g 0, symPower_one_spinHalfBasisVec g 1]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add, smul_smul]
        module
    _ = spinZeroSinglet := by
        rw [hdet, one_smul, one_smul]
        rfl

private theorem spinZeroSinglet_ne_zero : spinZeroSinglet ≠ 0 := by
  let b := (Pi.basisFun ℂ (Fin 2)).symmetricPower 1
  let s₀ : Sym (Fin 2) 1 := Sym.ofFn (fun _ : Fin 1 ↦ (0 : Fin 2))
  let s₁ : Sym (Fin 2) 1 := Sym.ofFn (fun _ : Fin 1 ↦ (1 : Fin 2))
  have hsne : s₀ ≠ s₁ := fun h ↦ by
    have hmem : (0 : Fin 2) ∈ s₁ := h ▸ Sym.mem_ofFn.mpr ⟨0, rfl⟩
    obtain ⟨_, hi⟩ := Sym.mem_ofFn.mp hmem
    exact absurd hi (by decide)
  have hb₀ : spinHalfBasisVec 0 = b s₀ := by
    rw [spinHalfBasisVec, Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn]
  have hb₁ : spinHalfBasisVec 1 = b s₁ := by
    rw [spinHalfBasisVec, Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn]
  let φ : SpinHalfSpace ⊗[ℂ] SpinHalfSpace →ₗ[ℂ] ℂ :=
    (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map (b.coord s₀) (b.coord s₁)
  have h1 : φ (TensorProduct.tmul ℂ (b s₀) (b s₁)) = 1 := by simp [φ]
  have h2 : φ (TensorProduct.tmul ℂ (b s₁) (b s₀)) = 0 := by simp [φ, hsne]
  have hφ : φ spinZeroSinglet = 1 := by
    rw [spinZeroSinglet, map_sub, hb₀, hb₁, h1, h2, sub_zero]
  intro hzero
  rw [hzero, map_zero] at hφ
  exact zero_ne_one hφ

/-- The tensor square `(TauCeti.SU2.symPower 1).tprod (TauCeti.SU2.symPower 1)` of the
fundamental 2-dimensional `SU(2)` representation is reducible, as it contains the 1-dimensional
invariant antisymmetric singlet subrepresentation inside a 4-dimensional carrier. -/
theorem su2_spinHalf_tprod_not_isIrreducible :
    ¬ Representation.IsIrreducible
      ((TauCeti.SU2.symPower 1).tprod (TauCeti.SU2.symPower 1)) := by
  intro hirr
  let ρ₂ := (TauCeti.SU2.symPower 1).tprod (TauCeti.SU2.symPower 1)
  let S : Subrepresentation ρ₂ :=
    { toSubmodule := Submodule.span ℂ {spinZeroSinglet}
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [Submodule.mem_span_singleton] at hv ⊢
        obtain ⟨c, rfl⟩ := hv
        exact ⟨c, by rw [map_smul, tprod_symPower_one_singlet g]⟩ }
  rcases hirr.eq_bot_or_eq_top S with hbot | htop
  · have hmem : spinZeroSinglet ∈ (⊥ : Subrepresentation ρ₂) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton spinZeroSinglet)
    exact spinZeroSinglet_ne_zero hmem
  · have htop_sub : S.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
    have hrank_le : Module.finrank ℂ S.toSubmodule ≤ 1 :=
      le_of_eq (finrank_span_singleton spinZeroSinglet_ne_zero)
    have hrank_top :
        Module.finrank ℂ (⊤ : Submodule ℂ (SpinHalfSpace ⊗[ℂ] SpinHalfSpace)) = 4 := by
      rw [finrank_top, Module.finrank_tensorProduct, TauCeti.SU2.finrank_symPower]
    rw [htop_sub, hrank_top] at hrank_le
    omega

end SU2TensorSquare

end Superselection

end
