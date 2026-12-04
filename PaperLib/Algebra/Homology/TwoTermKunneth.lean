module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.CategoryTheory.Monoidal.Tor

/-!
# Two-Term Projective Presentations, Tor₁, Annihilator Ideals, and Split Künneth Sequences

Given a commutative ring `R` and `d : P₁ →ₗ[R] P₀` presenting `M = P₀ ⧸ LinearMap.range d`, this
module bridges two-term projective presentations, right-exactness tensor cokernel/kernel
identifications, categorical `Tor`, element annihilator ideals (`Ideal.torsionOf`), split Künneth
short exact sequences, and two-term `ℤ`-indexed chain complexes.

## Main declarations

* `Ideal.torsionOf_le_map`, `Ideal.torsionOf_map_of_injective`, `Ideal.torsionOf_map_linearEquiv`,
  `Ideal.mem_torsionOf_quotient_mk_iff`: functoriality, invariance, and quotient membership.
* `LinearMap.twoTermShortComplex`, `LinearMap.twoTermShortComplex_exact`,
  `LinearMap.twoTermShortComplex_shortExact`: presentation `P₁ --d--> P₀ --mkQ--> P₀ ⧸ range d`.
* `LinearMap.rTensorCokerEquiv`, `LinearMap.lTensorCokerEquiv`, `LinearMap.ker_rTensor_range_mkQ`,
  `LinearMap.ker_lTensor_range_mkQ`, `LinearMap.kerLTensorEquivKerRTensor`: tensor cokernel/kernel
  equivalences (requiring neither injectivity of `d` nor projectivity).
* `LinearMap.torsionOf_rTensorCokerEquiv_mk`, `LinearMap.mem_torsionOf_rTensor_mkQ_iff`,
  `LinearMap.mem_torsionOf_quotient_tmul_iff`,
  `LinearMap.mem_torsionOf_of_injective_rTensor_mkQ_iff`,
  `LinearMap.torsionOf_lTensorCokerEquiv_mk`, `LinearMap.mem_torsionOf_lTensor_mkQ_iff`:
  annihilator reductions in tensor products and injective Künneth embeddings.
* `LinearMap.torOneIsoKerLTensor`, `LinearMap.torOneIsoKerRTensor`,
  `LinearMap.isZero_tor_add_two`: `Tor₁` kernel identifications via `TauCeti` and `Tor_{n+2} = 0`.
* `LinearMap.splitKunnethInl`, `LinearMap.splitKunnethShortComplex`,
  `LinearMap.splitKunnethSplitting`, `LinearMap.splitKunnethShortComplex_shortExact`,
  `LinearMap.torsionOf_splitKunnethInl`: canonical split Künneth short exact sequence.
* `LinearMap.twoTermChainComplex`, `LinearMap.twoTermChainComplexHomologyZeroIso`,
  `LinearMap.twoTermChainComplexHomologyOneIso`, `LinearMap.isZero_twoTermChainComplex_homology`,
  `LinearMap.twoTermRTensorHomologyZeroIso`, `LinearMap.twoTermRTensorHomologyOneIso`:
  two-term `ℤ`-indexed chain complex `0 → A --f--> B → 0`, its homology, and Künneth corollaries.
* `LinearMap.intMulTwo`, `LinearMap.intMulTwo_zmod2_witness`, `LinearMap.intMulTwo_int_witness`:
  concrete `[Nontrivial]` torsion (`ZMod 2`) and torsion-free (`ℤ`) witnesses over `ℤ`.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w

namespace Ideal

section Semiring

variable {R : Type*} [Semiring R]
  {M E : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid E] [Module R E]

/-- Any `R`-linear map enlarges (or preserves) the annihilator ideal `Ideal.torsionOf`. -/
theorem torsionOf_le_map (f : M →ₗ[R] E) (x : M) :
    torsionOf R M x ≤ torsionOf R E (f x) := fun _ hr ↦ by
  rw [mem_torsionOf_iff] at hr ⊢; rw [← map_smul, hr, map_zero]

/-- An injective `R`-linear map preserves element annihilator ideals `Ideal.torsionOf`. -/
theorem torsionOf_map_of_injective {f : M →ₗ[R] E} (hf : Function.Injective f) (x : M) :
    torsionOf R E (f x) = torsionOf R M x := by
  ext r; simp only [mem_torsionOf_iff]
  exact ⟨fun hr ↦ hf (by rw [map_smul, hr, map_zero]), fun hr ↦ by rw [← map_smul, hr, map_zero]⟩

/-- An `R`-linear equivalence preserves element annihilator ideals `Ideal.torsionOf`. -/
@[simp] theorem torsionOf_map_linearEquiv (e : M ≃ₗ[R] E) (x : M) :
    torsionOf R E (e x) = torsionOf R M x :=
  torsionOf_map_of_injective (f := e.toLinearMap) e.injective x

end Semiring

section Quotient

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- An element `r : R` annihilates `Submodule.Quotient.mk x` in `M ⧸ S` iff `r • x ∈ S`. -/
theorem mem_torsionOf_quotient_mk_iff (S : Submodule R M) (x : M) (r : R) :
    r ∈ torsionOf R (M ⧸ S) (Submodule.Quotient.mk x) ↔ r • x ∈ S := by
  rw [mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

end Quotient

end Ideal

namespace LinearMap

section ShortComplex

variable {R : Type u} [Ring R]
  {P₁ P₀ : Type v} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]

/-- The short complex `P₁ --d--> P₀ --mkQ--> P₀ ⧸ LinearMap.range d` in `ModuleCat R`. -/
@[expose, simps X₁ X₂ X₃ f g]
def twoTermShortComplex (d : P₁ →ₗ[R] P₀) : ShortComplex (ModuleCat.{v} R) where
  X₁ := ModuleCat.of R P₁
  X₂ := ModuleCat.of R P₀
  X₃ := ModuleCat.of R (P₀ ⧸ LinearMap.range d)
  f := ModuleCat.ofHom d
  g := ModuleCat.ofHom (LinearMap.range d).mkQ
  zero := ModuleCat.hom_ext (LinearMap.range_mkQ_comp d)

/-- The presentation short complex `P₁ --d--> P₀ --mkQ--> P₀ ⧸ range d` is exact at `P₀`. -/
theorem twoTermShortComplex_exact (d : P₁ →ₗ[R] P₀) : d.twoTermShortComplex.Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (Submodule.ker_mkQ (LinearMap.range d)).symm

/-- When `d : P₁ →ₗ[R] P₀` is injective, `0 → P₁ --d--> P₀ --mkQ--> P₀ ⧸ range d → 0` is short
exact in `ModuleCat R`. -/
theorem twoTermShortComplex_shortExact {d : P₁ →ₗ[R] P₀} (hd : Function.Injective d) :
    d.twoTermShortComplex.ShortExact where
  exact := twoTermShortComplex_exact d
  mono_f := (ModuleCat.mono_iff_injective _).mpr hd
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)

end ShortComplex

section TensorCokernel

variable {R : Type u} [CommRing R]
  {P₁ P₀ : Type v} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
  (d : P₁ →ₗ[R] P₀) (N : Type w) [AddCommGroup N] [Module R N]

private lemma exact_self_range_mkQ : Function.Exact d (LinearMap.range d).mkQ :=
  LinearMap.exact_iff.mpr (Submodule.ker_mkQ (LinearMap.range d))

/-- Right-exactness identification `((P₀ ⊗[R] N) ⧸ range (d.rTensor N)) ≃ₗ[R] (P₀ ⧸ range d) ⊗ N`.
Requires neither injectivity of `d` nor projectivity of `P₁, P₀`. -/
noncomputable def rTensorCokerEquiv :
    ((P₀ ⊗[R] N) ⧸ LinearMap.range (d.rTensor N)) ≃ₗ[R] (P₀ ⧸ LinearMap.range d) ⊗[R] N :=
  rTensor.equiv N (exact_self_range_mkQ d) (Submodule.mkQ_surjective _)

@[simp] theorem rTensorCokerEquiv_apply (x : P₀ ⊗[R] N) :
    d.rTensorCokerEquiv N (Submodule.Quotient.mk x) = (LinearMap.range d).mkQ.rTensor N x := by rfl

@[simp] theorem rTensorCokerEquiv_symm_apply (x : P₀ ⊗[R] N) :
    (d.rTensorCokerEquiv N).symm ((LinearMap.range d).mkQ.rTensor N x) = Submodule.Quotient.mk x :=
  by simpa only [rTensorCokerEquiv_apply] using
    (d.rTensorCokerEquiv N).symm_apply_apply (Submodule.Quotient.mk x)

@[simp] theorem rTensorCokerEquiv_symm_tmul (p : P₀) (n : N) :
    (d.rTensorCokerEquiv N).symm (Submodule.Quotient.mk p ⊗ₜ[R] n) =
      Submodule.Quotient.mk (p ⊗ₜ[R] n) := by
  simpa only [LinearMap.rTensor_tmul, Submodule.mkQ_apply] using
    rTensorCokerEquiv_symm_apply d N (p ⊗ₜ[R] n)

/-- Right-exactness kernel formula: `ker (mkQ ⊗ id_N) = range (d ⊗ id_N)`. -/
theorem ker_rTensor_range_mkQ :
    LinearMap.ker ((LinearMap.range d).mkQ.rTensor N) = LinearMap.range (d.rTensor N) :=
  (rTensor_exact N (exact_self_range_mkQ d) (Submodule.mkQ_surjective _)).linearMap_ker_eq

/-- Right-exactness identification `((N ⊗[R] P₀) ⧸ range (d.lTensor N)) ≃ₗ[R] N ⊗ (P₀ ⧸ range d)`.
Requires neither injectivity of `d` nor projectivity of `P₁, P₀`. -/
noncomputable def lTensorCokerEquiv :
    ((N ⊗[R] P₀) ⧸ LinearMap.range (d.lTensor N)) ≃ₗ[R] N ⊗[R] (P₀ ⧸ LinearMap.range d) :=
  lTensor.equiv N (exact_self_range_mkQ d) (Submodule.mkQ_surjective _)

@[simp] theorem lTensorCokerEquiv_apply (x : N ⊗[R] P₀) :
    d.lTensorCokerEquiv N (Submodule.Quotient.mk x) = (LinearMap.range d).mkQ.lTensor N x := by rfl

@[simp] theorem lTensorCokerEquiv_symm_apply (x : N ⊗[R] P₀) :
    (d.lTensorCokerEquiv N).symm ((LinearMap.range d).mkQ.lTensor N x) = Submodule.Quotient.mk x :=
  by simpa only [lTensorCokerEquiv_apply] using
    (d.lTensorCokerEquiv N).symm_apply_apply (Submodule.Quotient.mk x)

@[simp] theorem lTensorCokerEquiv_symm_tmul (n : N) (p : P₀) :
    (d.lTensorCokerEquiv N).symm (n ⊗ₜ[R] Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (n ⊗ₜ[R] p) := by
  simpa only [LinearMap.lTensor_tmul, Submodule.mkQ_apply] using
    lTensorCokerEquiv_symm_apply d N (n ⊗ₜ[R] p)

/-- Right-exactness kernel formula: `ker (id_N ⊗ mkQ) = range (id_N ⊗ d)`. -/
theorem ker_lTensor_range_mkQ :
    LinearMap.ker ((LinearMap.range d).mkQ.lTensor N) = LinearMap.range (d.lTensor N) :=
  (lTensor_exact N (exact_self_range_mkQ d) (Submodule.mkQ_surjective _)).linearMap_ker_eq

private lemma comm_comp_lTensor :
    (TensorProduct.comm R N P₀).toLinearMap.comp (d.lTensor N) =
      (d.rTensor N).comp (TensorProduct.comm R N P₁).toLinearMap := by ext n p; simp

private lemma comm_comp_rTensor :
    (TensorProduct.comm R P₀ N).toLinearMap.comp (d.rTensor N) =
      (d.lTensor N).comp (TensorProduct.comm R P₁ N).toLinearMap := by ext p n; simp

/-- The braiding `TensorProduct.comm R N P₁` restricts to an `R`-linear equivalence
`ker (d.lTensor N) ≃ₗ[R] ker (d.rTensor N)`. -/
noncomputable def kerLTensorEquivKerRTensor :
    LinearMap.ker (d.lTensor N) ≃ₗ[R] LinearMap.ker (d.rTensor N) where
  toFun z := ⟨TensorProduct.comm R N P₁ z.1, by
    have h := LinearMap.congr_fun (comm_comp_lTensor d N) z.1
    simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.mem_ker.mp z.2, map_zero] using h.symm⟩
  map_add' x y := Subtype.ext (map_add (TensorProduct.comm R N P₁) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (TensorProduct.comm R N P₁) r x.1)
  invFun z := ⟨TensorProduct.comm R P₁ N z.1, by
    have h := LinearMap.congr_fun (comm_comp_rTensor d N) z.1
    simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.mem_ker.mp z.2, map_zero] using h.symm⟩
  left_inv z := Subtype.ext (TensorProduct.comm_symm (R := R) (M := N) (N := P₁) ▸
    (TensorProduct.comm R N P₁).symm_apply_apply z.1)
  right_inv z := Subtype.ext (TensorProduct.comm_symm (R := R) (M := P₁) (N := N) ▸
    (TensorProduct.comm R P₁ N).symm_apply_apply z.1)

@[simp] theorem kerLTensorEquivKerRTensor_apply_coe (z : LinearMap.ker (d.lTensor N)) :
    (d.kerLTensorEquivKerRTensor N z : P₁ ⊗[R] N) = TensorProduct.comm R N P₁ z.1 := by rfl

@[simp] theorem kerLTensorEquivKerRTensor_symm_apply_coe (z : LinearMap.ker (d.rTensor N)) :
    ((d.kerLTensorEquivKerRTensor N).symm z : N ⊗[R] P₁) = TensorProduct.comm R P₁ N z.1 := by rfl

/-- The annihilator ideal of `rTensorCokerEquiv (mk x)` equals that of `mk x` in the cokernel. -/
theorem torsionOf_rTensorCokerEquiv_mk (x : P₀ ⊗[R] N) :
    Ideal.torsionOf R ((P₀ ⧸ LinearMap.range d) ⊗[R] N)
        (d.rTensorCokerEquiv N (Submodule.Quotient.mk x)) =
      Ideal.torsionOf R ((P₀ ⊗[R] N) ⧸ LinearMap.range (d.rTensor N)) (Submodule.Quotient.mk x) :=
  Ideal.torsionOf_map_linearEquiv (d.rTensorCokerEquiv N) (Submodule.Quotient.mk x)

/-- Exact membership characterization: `r` annihilates `(mkQ ⊗ id_N)(x)` in
`(P₀ ⧸ range d) ⊗[R] N` iff `r • x ∈ range (d.rTensor N)`. -/
theorem mem_torsionOf_rTensor_mkQ_iff (x : P₀ ⊗[R] N) (r : R) :
    r ∈ Ideal.torsionOf R ((P₀ ⧸ LinearMap.range d) ⊗[R] N)
        ((LinearMap.range d).mkQ.rTensor N x) ↔
      r • x ∈ LinearMap.range (d.rTensor N) := by
  rw [← rTensorCokerEquiv_apply d N x, torsionOf_rTensorCokerEquiv_mk,
    Ideal.mem_torsionOf_quotient_mk_iff]

/-- Pure-tensor annihilator characterization in `(P₀ ⧸ range d) ⊗[R] N`. -/
theorem mem_torsionOf_quotient_tmul_iff (p : P₀) (n : N) (r : R) :
    r ∈ Ideal.torsionOf R ((P₀ ⧸ LinearMap.range d) ⊗[R] N) (Submodule.Quotient.mk p ⊗ₜ[R] n) ↔
      r • (p ⊗ₜ[R] n) ∈ LinearMap.range (d.rTensor N) := by
  simpa only [LinearMap.rTensor_tmul, Submodule.mkQ_apply] using
    mem_torsionOf_rTensor_mkQ_iff d N (p ⊗ₜ[R] n) r

/-- For any injective `R`-linear map `ι : ((P₀ ⧸ range d) ⊗[R] N) →ₗ[R] E`, computing the
annihilator of `ι ((mkQ ⊗ id_N)(x))` reduces to testing `r • x ∈ range (d.rTensor N)`. -/
theorem mem_torsionOf_of_injective_rTensor_mkQ_iff {E : Type*} [AddCommGroup E] [Module R E]
    {ι : ((P₀ ⧸ LinearMap.range d) ⊗[R] N) →ₗ[R] E} (hι : Function.Injective ι)
    (x : P₀ ⊗[R] N) (r : R) :
    r ∈ Ideal.torsionOf R E (ι ((LinearMap.range d).mkQ.rTensor N x)) ↔
      r • x ∈ LinearMap.range (d.rTensor N) := by
  rw [Ideal.torsionOf_map_of_injective hι, mem_torsionOf_rTensor_mkQ_iff]

/-- Symmetric left-tensor annihilator reduction via `lTensorCokerEquiv`. -/
theorem torsionOf_lTensorCokerEquiv_mk (x : N ⊗[R] P₀) :
    Ideal.torsionOf R (N ⊗[R] (P₀ ⧸ LinearMap.range d))
        (d.lTensorCokerEquiv N (Submodule.Quotient.mk x)) =
      Ideal.torsionOf R ((N ⊗[R] P₀) ⧸ LinearMap.range (d.lTensor N)) (Submodule.Quotient.mk x) :=
  Ideal.torsionOf_map_linearEquiv (d.lTensorCokerEquiv N) (Submodule.Quotient.mk x)

/-- Exact membership characterization of the annihilator of `(id_N ⊗ mkQ)(x)` in
`N ⊗[R] (P₀ ⧸ range d)`. -/
theorem mem_torsionOf_lTensor_mkQ_iff (x : N ⊗[R] P₀) (r : R) :
    r ∈ Ideal.torsionOf R (N ⊗[R] (P₀ ⧸ LinearMap.range d))
        ((LinearMap.range d).mkQ.lTensor N x) ↔
      r • x ∈ LinearMap.range (d.lTensor N) := by
  rw [← lTensorCokerEquiv_apply d N x, torsionOf_lTensorCokerEquiv_mk,
    Ideal.mem_torsionOf_quotient_mk_iff]

end TensorCokernel

section Tor

variable {R : Type u} [CommRing R]
  {P₁ P₀ : Type u} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
  [Module.Projective R P₁] [Module.Projective R P₀]

private instance (d : P₁ →ₗ[R] P₀) : CategoryTheory.Projective d.twoTermShortComplex.X₁ :=
  (ModuleCat.of R P₁).projective_of_categoryTheory_projective

private instance (d : P₁ →ₗ[R] P₀) : CategoryTheory.Projective d.twoTermShortComplex.X₂ :=
  (ModuleCat.of R P₀).projective_of_categoryTheory_projective

/-- For an injective `d : P₁ →ₗ[R] P₀` between projective `R`-modules, `Tor₁^R(N, P₀ ⧸ range d)`
is canonically isomorphic to `ker (d.lTensor N)` in `ModuleCat R`. -/
noncomputable def torOneIsoKerLTensor (d : P₁ →ₗ[R] P₀) (hd : Function.Injective d)
    (N : Type u) [AddCommGroup N] [Module R N] :
    ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R N)).obj
        (ModuleCat.of R (P₀ ⧸ LinearMap.range d)) ≅
      ModuleCat.of R (LinearMap.ker (d.lTensor N)) :=
  (twoTermShortComplex_shortExact hd).torOneIsoKernel (ModuleCat.of R N) ≪≫
    ModuleCat.kernelIsoKer (MonoidalCategory.whiskerLeft (ModuleCat.of R N) (ModuleCat.ofHom d))

/-- For an injective `d : P₁ →ₗ[R] P₀` between projective `R`-modules, `Tor₁^R(N, P₀ ⧸ range d)`
is canonically isomorphic to `ker (d.rTensor N)` via braiding `TensorProduct.comm`. -/
noncomputable def torOneIsoKerRTensor (d : P₁ →ₗ[R] P₀) (hd : Function.Injective d)
    (N : Type u) [AddCommGroup N] [Module R N] :
    ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R N)).obj
        (ModuleCat.of R (P₀ ⧸ LinearMap.range d)) ≅
      ModuleCat.of R (LinearMap.ker (d.rTensor N)) :=
  d.torOneIsoKerLTensor hd N ≪≫ (d.kerLTensorEquivKerRTensor N).toModuleIso

/-- Higher `Tor` groups `Tor_{n+2}^R(N, P₀ ⧸ range d)` vanish for a two-term projective
presentation `0 → P₁ --d--> P₀ → P₀ ⧸ range d → 0`. -/
theorem isZero_tor_add_two (d : P₁ →ₗ[R] P₀) (hd : Function.Injective d)
    (N : Type u) [AddCommGroup N] [Module R N] (n : ℕ) :
    IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (n + 2)).obj (ModuleCat.of R N)).obj
      (ModuleCat.of R (P₀ ⧸ LinearMap.range d))) :=
  (twoTermShortComplex_shortExact hd).isZero_Tor_add_two (ModuleCat.of R N) n

end Tor

section SplitKunneth

variable {R : Type u} [CommRing R]
  {P₁ P₀ : Type v} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
  (d : P₁ →ₗ[R] P₀) (N : Type v) [AddCommGroup N] [Module R N]

/-- The canonical left inclusion into `((P₀ ⧸ range d) ⊗[R] N) × ker (d.rTensor N)`. -/
@[expose] noncomputable def splitKunnethInl :
    ((P₀ ⧸ LinearMap.range d) ⊗[R] N) →ₗ[R]
      ((P₀ ⧸ LinearMap.range d) ⊗[R] N) × LinearMap.ker (d.rTensor N) :=
  LinearMap.inl R ((P₀ ⧸ LinearMap.range d) ⊗[R] N) (LinearMap.ker (d.rTensor N))

@[simp] theorem splitKunnethInl_apply (x : (P₀ ⧸ LinearMap.range d) ⊗[R] N) :
    d.splitKunnethInl N x = (x, 0) := rfl

/-- The canonical inclusion `splitKunnethInl` is injective. -/
theorem splitKunnethInl_injective : Function.Injective (d.splitKunnethInl N) :=
  fun _ _ h ↦ (Prod.ext_iff.mp h).1

/-- The canonical split Künneth short exact sequence
`0 → (P₀ ⧸ range d) ⊗ N → ((P₀ ⧸ range d) ⊗ N) × ker (d.rTensor N) → ker (d.rTensor N) → 0`. -/
@[expose, simps X₁ X₂ X₃ f g]
noncomputable def splitKunnethShortComplex : ShortComplex (ModuleCat.{v} R) where
  X₁ := ModuleCat.of R ((P₀ ⧸ LinearMap.range d) ⊗[R] N)
  X₂ := ModuleCat.of R (((P₀ ⧸ LinearMap.range d) ⊗[R] N) × LinearMap.ker (d.rTensor N))
  X₃ := ModuleCat.of R (LinearMap.ker (d.rTensor N))
  f := ModuleCat.ofHom (d.splitKunnethInl N)
  g := ModuleCat.ofHom (LinearMap.snd R _ _)
  zero := by ext x; rfl

/-- Explicit `ShortComplex.Splitting` witnessing that `splitKunnethShortComplex` splits. -/
noncomputable def splitKunnethSplitting : (d.splitKunnethShortComplex N).Splitting where
  r := ModuleCat.ofHom (LinearMap.fst R _ _)
  s := ModuleCat.ofHom (LinearMap.inr R _ _)
  f_r := by ext x; rfl
  s_g := by ext y; rfl
  id := by ext ⟨x, y⟩; exact Prod.ext (add_zero x) (zero_add y)

/-- The canonical split Künneth short complex is short exact in `ModuleCat R`. -/
theorem splitKunnethShortComplex_shortExact : (d.splitKunnethShortComplex N).ShortExact :=
  (d.splitKunnethSplitting N).shortExact

/-- Embedding via `splitKunnethInl` preserves element annihilator ideals. -/
theorem torsionOf_splitKunnethInl (x : (P₀ ⧸ LinearMap.range d) ⊗[R] N) :
    Ideal.torsionOf R (((P₀ ⧸ LinearMap.range d) ⊗[R] N) × LinearMap.ker (d.rTensor N))
        (d.splitKunnethInl N x) =
      Ideal.torsionOf R ((P₀ ⧸ LinearMap.range d) ⊗[R] N) x :=
  Ideal.torsionOf_map_of_injective (d.splitKunnethInl_injective N) x

end SplitKunneth

section TwoTermChainComplex

variable {R : Type u} [Ring R]
  {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The `ℤ`-indexed chain complex `0 → A --f--> B → 0` in `ModuleCat R` in degrees `1` and `0`. -/
@[expose] def twoTermChainComplex (f : A →ₗ[R] B) : ChainComplex (ModuleCat.{v} R) ℤ where
  X
    | 0 => ModuleCat.of R B
    | 1 => ModuleCat.of R A
    | _ => ModuleCat.of R PUnit
  d
    | 1, 0 => ModuleCat.ofHom f
    | _, _ => 0
  shape n m hnm := by
    match n, m with
    | 1, 0 => exact absurd (by simp) hnm
    | 0, _ | 1, (Int.ofNat (_ + 1)) | 1, (Int.negSucc _)
    | (Int.ofNat (_ + 2)), _ | (Int.negSucc _), _ => rfl
  d_comp_d' i j k _ _ := by
    match i, j, k with
    | 1, 0, _ => exact Limits.comp_zero
    | 0, _, _ | 1, (Int.ofNat (_ + 1)), _ | 1, (Int.negSucc _), _
    | (Int.ofNat (_ + 2)), _, _ | (Int.negSucc _), _, _ => exact Limits.zero_comp

@[simp] theorem twoTermChainComplex_X_zero (f : A →ₗ[R] B) :
    (twoTermChainComplex f).X 0 = ModuleCat.of R B := rfl

@[simp] theorem twoTermChainComplex_X_one (f : A →ₗ[R] B) :
    (twoTermChainComplex f).X 1 = ModuleCat.of R A := rfl

@[simp] theorem twoTermChainComplex_d_one_zero (f : A →ₗ[R] B) :
    (twoTermChainComplex f).d 1 0 = ModuleCat.ofHom f := rfl

@[simp] theorem twoTermChainComplex_d_eq_zero_of_ne_one (f : A →ₗ[R] B) {i : ℤ} (hi : i ≠ 1)
    (j : ℤ) : (twoTermChainComplex f).d i j = 0 := by
  match i with
  | 1 => exact absurd rfl hi
  | 0 | (Int.ofNat (_ + 2)) | (Int.negSucc _) => rfl

/-- Outside degrees `0` and `1`, the terms of `twoTermChainComplex f` are zero objects. -/
theorem isZero_twoTermChainComplex_X (f : A →ₗ[R] B) {i : ℤ} (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    IsZero ((twoTermChainComplex f).X i) := by
  have hsub : Subsingleton ((twoTermChainComplex f).X i) := by
    match i with
    | 0 => exact absurd rfl hi0
    | 1 => exact absurd rfl hi1
    | (Int.ofNat (_ + 2)) | (Int.negSucc _) => exact inferInstanceAs (Subsingleton PUnit)
  exact ModuleCat.isZero_iff_subsingleton.mpr hsub

/-- Degree-`0` homology of `0 → A --f--> B → 0` is canonically isomorphic to `B ⧸ range f`. -/
noncomputable def twoTermChainComplexHomologyZeroIso (f : A →ₗ[R] B) :
    (twoTermChainComplex f).homology 0 ≅ ModuleCat.of R (B ⧸ LinearMap.range f) :=
  let K := twoTermChainComplex f
  K.isoHomologyι 0 (-1) (by simp) (twoTermChainComplex_d_eq_zero_of_ne_one f (by decide) (-1)) ≪≫
    K.opcyclesIsoSc' 1 0 (-1) (by simp) (by simp) ≪≫ (K.sc' 1 0 (-1)).moduleCatOpcyclesIso

/-- Degree-`1` homology of `0 → A --f--> B → 0` is canonically isomorphic to `ker f`. -/
noncomputable def twoTermChainComplexHomologyOneIso (f : A →ₗ[R] B) :
    (twoTermChainComplex f).homology 1 ≅ ModuleCat.of R (LinearMap.ker f) :=
  let K := twoTermChainComplex f
  (K.isoHomologyπ 2 1 (by simp) (twoTermChainComplex_d_eq_zero_of_ne_one f (by decide) 1)).symm ≪≫
    K.cyclesIsoSc' 2 1 0 (by simp) (by simp) ≪≫ (K.sc' 2 1 0).moduleCatCyclesIso

/-- All homology groups of `twoTermChainComplex f` outside degrees `0` and `1` vanish. -/
theorem isZero_twoTermChainComplex_homology (f : A →ₗ[R] B) {i : ℤ} (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    IsZero ((twoTermChainComplex f).homology i) := by
  have _ : Subsingleton ((twoTermChainComplex f).X i) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_twoTermChainComplex_X f hi0 hi1)
  have _ : Subsingleton ((twoTermChainComplex f).cycles i) :=
    Function.Injective.subsingleton
      ((ModuleCat.mono_iff_injective ((twoTermChainComplex f).iCycles i)).mp inferInstance)
  exact ModuleCat.isZero_iff_subsingleton.mpr <| Function.Surjective.subsingleton
    ((ModuleCat.epi_iff_surjective ((twoTermChainComplex f).homologyπ i)).mp inferInstance)

end TwoTermChainComplex

section TwoTermChainComplexKunneth

variable {R : Type u} [CommRing R]

/-- Degree-`0` homology of `0 → P₁ ⊗[R] N --(d ⊗ id_N)--> P₀ ⊗[R] N → 0` is isomorphic to
`(P₀ ⧸ range d) ⊗[R] N`. -/
noncomputable def twoTermRTensorHomologyZeroIso
    {P₁ P₀ : Type v} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    (d : P₁ →ₗ[R] P₀) (N : Type v) [AddCommGroup N] [Module R N] :
    (twoTermChainComplex (d.rTensor N)).homology 0 ≅
      ModuleCat.of R ((P₀ ⧸ LinearMap.range d) ⊗[R] N) :=
  twoTermChainComplexHomologyZeroIso (d.rTensor N) ≪≫ (d.rTensorCokerEquiv N).toModuleIso

/-- For an injective `d : P₁ →ₗ[R] P₀` between projective `R`-modules, degree-`1` homology of
`0 → P₁ ⊗[R] N --(d ⊗ id_N)--> P₀ ⊗[R] N → 0` is isomorphic to `Tor₁^R(N, P₀ ⧸ range d)`. -/
noncomputable def twoTermRTensorHomologyOneIso
    {P₁ P₀ : Type u} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    [Module.Projective R P₁] [Module.Projective R P₀]
    (d : P₁ →ₗ[R] P₀) (hd : Function.Injective d)
    (N : Type u) [AddCommGroup N] [Module R N] :
    (twoTermChainComplex (d.rTensor N)).homology 1 ≅
      ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R N)).obj
        (ModuleCat.of R (P₀ ⧸ LinearMap.range d)) :=
  twoTermChainComplexHomologyOneIso (d.rTensor N) ≪≫ (d.torOneIsoKerRTensor hd N).symm

end TwoTermChainComplexKunneth

section Witnesses

/-- Multiplication by `2` on `ℤ`, giving the free resolution `0 → ℤ --(·2)--> ℤ → ℤ/2ℤ → 0`. -/
@[expose] def intMulTwo : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

@[simp] theorem intMulTwo_apply (z : ℤ) : intMulTwo z = 2 * z := by simp [intMulTwo]

/-- Multiplication by `2` on `ℤ` is injective. -/
theorem intMulTwo_injective : Function.Injective intMulTwo := fun x y h ↦ by
  simp only [intMulTwo_apply] at h; omega

private theorem intMulTwo_rTensor_zmod2_eq_zero : intMulTwo.rTensor (ZMod 2) = 0 := by
  apply TensorProduct.ext'; intro a b
  simp only [LinearMap.rTensor_tmul, intMulTwo_apply, LinearMap.zero_apply]
  rw [show (2 : ℤ) * a = (2 : ℤ) • a from rfl, TensorProduct.smul_tmul]
  have h2b : (2 : ℤ) • b = 0 := by
    rw [zsmul_eq_mul, Int.cast_ofNat]; exact ZMod.natCast_self 2 ▸ zero_mul b
  rw [h2b, TensorProduct.tmul_zero]

private theorem mem_torsionOf_int_tmul_iff {N : Type} [AddCommGroup N] [Module ℤ N]
    (p : ℤ) (n : N) (r : ℤ) :
    r ∈ Ideal.torsionOf ℤ ((ℤ ⧸ LinearMap.range intMulTwo) ⊗[ℤ] N)
        (Submodule.Quotient.mk p ⊗ₜ[ℤ] n) ↔
      r • (p ⊗ₜ[ℤ] n) ∈ LinearMap.range (intMulTwo.rTensor N) := by
  convert mem_torsionOf_quotient_tmul_iff intMulTwo N p n r; exact Subsingleton.elim _ _

/-- Positive torsion witness over `ℤ`: for `d = (·2) : ℤ →ₗ[ℤ] ℤ` and `N = ZMod 2`,
both `coker (d ⊗ id)` and `ker (d ⊗ id)` are nontrivial, `Tor₁^ℤ(ℤ/2ℤ, ℤ/2ℤ)` is nontrivial,
and the annihilator ideal of `1̄ ⊗ 1` in `(ℤ ⧸ 2ℤ) ⊗[ℤ] ZMod 2` equals `Ideal.span {2}`. -/
theorem intMulTwo_zmod2_witness :
    Nontrivial ((ℤ ⊗[ℤ] ZMod 2) ⧸ LinearMap.range (intMulTwo.rTensor (ZMod 2))) ∧
      Nontrivial (LinearMap.ker (intMulTwo.rTensor (ZMod 2))) ∧
      Nontrivial (((CategoryTheory.Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ZMod 2))).obj
        (ModuleCat.of ℤ (ℤ ⧸ LinearMap.range intMulTwo))) ∧
      Ideal.torsionOf ℤ ((ℤ ⧸ LinearMap.range intMulTwo) ⊗[ℤ] ZMod 2)
        (Submodule.Quotient.mk (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) = Ideal.span {(2 : ℤ)} := by
  have h1 : (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) ≠ 0 := fun h ↦ by
    have h' := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
    simp only [TensorProduct.lid_tmul, one_smul, map_zero] at h'; exact one_ne_zero h'
  have hrange : LinearMap.range (intMulTwo.rTensor (ZMod 2)) = ⊥ := by
    rw [intMulTwo_rTensor_zmod2_eq_zero, LinearMap.range_zero]
  have hnt_coker : Nontrivial ((ℤ ⊗[ℤ] ZMod 2) ⧸ LinearMap.range (intMulTwo.rTensor (ZMod 2))) :=
    ⟨Submodule.Quotient.mk ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)), 0, fun h ↦ by
      rw [Submodule.Quotient.mk_eq_zero, hrange, Submodule.mem_bot] at h; exact h1 h⟩
  have hnt_ker : Nontrivial (LinearMap.ker (intMulTwo.rTensor (ZMod 2))) :=
    ⟨⟨(1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2), by rw [LinearMap.mem_ker, intMulTwo_rTensor_zmod2_eq_zero]; rfl⟩,
      0, fun h ↦ h1 (congrArg Subtype.val h)⟩
  have hnt_tor : Nontrivial (((CategoryTheory.Tor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ZMod 2))).obj (ModuleCat.of ℤ (ℤ ⧸ LinearMap.range intMulTwo))) :=
    (intMulTwo.torOneIsoKerRTensor intMulTwo_injective (ZMod 2)).toLinearEquiv.toEquiv.nontrivial
  have hann : Ideal.torsionOf ℤ ((ℤ ⧸ LinearMap.range intMulTwo) ⊗[ℤ] ZMod 2)
      (Submodule.Quotient.mk (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) = Ideal.span {(2 : ℤ)} := by
    ext r
    rw [mem_torsionOf_int_tmul_iff, hrange, Submodule.mem_bot, Ideal.mem_span_singleton,
      ← (TensorProduct.lid ℤ (ZMod 2)).map_eq_zero_iff, map_zsmul, TensorProduct.lid_tmul,
      one_smul, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_cast
  exact ⟨hnt_coker, hnt_ker, hnt_tor, hann⟩

/-- Negative / torsion-free witness over `ℤ`: for `d = (·2) : ℤ →ₗ[ℤ] ℤ` and `N = ℤ`,
`ker (d.rTensor ℤ) = ⊥` and `Tor₁^ℤ(ℤ, ℤ/2ℤ) = 0`, while `(ℤ ⧸ 2ℤ) ⊗[ℤ] ℤ` is nontrivial and
the annihilator ideal of `1̄ ⊗ 1` equals `Ideal.span {2}`. -/
theorem intMulTwo_int_witness :
    LinearMap.ker (intMulTwo.rTensor ℤ) = ⊥ ∧
      IsZero (((CategoryTheory.Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (ModuleCat.of ℤ (ℤ ⧸ LinearMap.range intMulTwo))) ∧
      Nontrivial ((ℤ ⧸ LinearMap.range intMulTwo) ⊗[ℤ] ℤ) ∧
      Ideal.torsionOf ℤ ((ℤ ⧸ LinearMap.range intMulTwo) ⊗[ℤ] ℤ)
        (Submodule.Quotient.mk (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = Ideal.span {(2 : ℤ)} := by
  have hcomp : ∀ z : ℤ ⊗[ℤ] ℤ,
      TensorProduct.rid ℤ ℤ (intMulTwo.rTensor ℤ z) = 2 * TensorProduct.rid ℤ ℤ z := fun z ↦ by
    induction z with
    | tmul a b =>
      simp only [rTensor_tmul, intMulTwo_apply, TensorProduct.rid_tmul, smul_eq_mul]; ring
    | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  have hker_eq : LinearMap.ker (intMulTwo.rTensor ℤ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun x y hxy ↦ (TensorProduct.rid ℤ ℤ).injective <|
      mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by rw [← hcomp x, ← hcomp y, hxy])
  have hisZero : IsZero (((CategoryTheory.Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (ModuleCat.of ℤ (ℤ ⧸ LinearMap.range intMulTwo))) := by
    refine IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr ?_)
      (intMulTwo.torOneIsoKerRTensor intMulTwo_injective ℤ)
    exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (by
      rw [hker_eq, Submodule.mem_bot] at hx hy; exact hx.trans hy.symm)⟩
  have hmem_range : ∀ z : ℤ ⊗[ℤ] ℤ,
      z ∈ LinearMap.range (intMulTwo.rTensor ℤ) ↔ (2 : ℤ) ∣ TensorProduct.rid ℤ ℤ z := fun z ↦
    ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨TensorProduct.rid ℤ ℤ w, hcomp w⟩, fun ⟨k, hk⟩ ↦
      ⟨k ⊗ₜ[ℤ] (1 : ℤ),
        (TensorProduct.rid ℤ ℤ).injective (by simpa [intMulTwo_apply] using hk.symm)⟩⟩
  have hann : Ideal.torsionOf ℤ ((ℤ ⧸ LinearMap.range intMulTwo) ⊗[ℤ] ℤ)
      (Submodule.Quotient.mk (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = Ideal.span {(2 : ℤ)} := by
    ext r
    rw [mem_torsionOf_int_tmul_iff, hmem_range, Ideal.mem_span_singleton, map_zsmul,
      TensorProduct.rid_tmul, one_smul, zsmul_eq_mul, mul_one, Int.cast_id]
  have hnt : Nontrivial ((ℤ ⧸ LinearMap.range intMulTwo) ⊗[ℤ] ℤ) :=
    ⟨Submodule.Quotient.mk (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ), 0, fun h ↦ by
      have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := hann ▸ (Ideal.mem_torsionOf_iff _ _).mpr
        (by rw [one_smul, h])
      rw [Ideal.mem_span_singleton] at h1; omega⟩
  exact ⟨hker_eq, hisZero, hnt, hann⟩

end Witnesses

end LinearMap
