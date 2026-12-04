module

public import PaperLib.LinearAlgebra.TensorCoalgebra.PrimitiveHopf.Bialgebra
public import Mathlib.LinearAlgebra.TensorPower.Pairing
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.PiTensorProduct.Hom

/-!
# Tensor-Power Dual Pairing and Graded Dual Pairing `T_R(M^*) → (T^c_R(M))^*`

Given a commutative semiring `R` and an `R`-module `M`, this module establishes bijectivity and
field injectivity of the degree-`n` tensor-power dual pairing `TensorPower.pairingDual`, and
assembles it across all tensor degrees into the canonical graded dual pairing `R`-algebra
homomorphism from `TensorAlgebra R (Module.Dual R M)` into the convolution dual
`WithConv (Module.Dual R (TauCeti.TensorWords R M))`:

- `TensorPower.pairingDual_bijective` proves bijectivity of `TensorPower.pairingDual R M n` for
  finite projective `R`-modules via `PiTensorProduct.piTensorHomMap_bijective`.
- Over any field `K`, `TensorPower.pairingDual_injective_of_field` establishes injectivity on
  arbitrary vector spaces without finiteness hypotheses via finite-codimension coannihilator
  quotients.
- `TauCeti.TensorWords.dualPairingLinearMap` and `TauCeti.TensorWords.dualPairingAlgHom` assemble
  `TensorPower.pairingDual` across all tensor degrees into an `R`-algebra homomorphism intertwining
  concatenation with deconcatenation convolution and evaluating at `1` via the primitive counit,
  with injectivity for finite projective modules
  (`TauCeti.TensorWords.dualPairingAlgHom_injective_of_projective_of_finite`) and over arbitrary
  fields (`TauCeti.TensorWords.dualPairingAlgHom_injective_of_field`).

## Main declarations

- `TensorPower.pairingDual_map_dualMap`, `TensorPower.pairingDual_bijective`,
  `TensorPower.pairingDual_injective_of_field`: naturality, finite-projective bijectivity, and
  arbitrary-dimension field injectivity of `TensorPower.pairingDual`.
- `TauCeti.TensorWords.dualPairingLinearMap`, `TauCeti.TensorWords.dualPairingAlgHom`,
  `TauCeti.TensorWords.dualPairingLinearMap_apply_one`,
  `TauCeti.TensorWords.dualPairingAlgHom_apply_one`: graded dual pairing linear map and
  `R`-algebra homomorphism into the convolution dual of `TensorWords R M`.
- `TauCeti.TensorWords.dualPairingAlgHom_injective_of_projective_of_finite`,
  `TauCeti.TensorWords.dualPairingAlgHom_injective_of_field`,
  `TauCeti.TensorWords.exists_dualPairingAlgHom_mul_ne_comm`,
  `TauCeti.TensorWords.exists_dualPairingAlgHom_mul_ne_comm_int`: injectivity and
  non-commutativity theorems.
-/

public section

open scoped DirectSum TensorProduct
open WithConv

/-! ### 1. Tensor-power dual pairing bijectivity and vector-space injectivity -/

namespace TensorPower

section Naturality

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Naturality of `TensorPower.pairingDual` with respect to `LinearMap.dualMap` on each tensor
factor. -/
theorem pairingDual_map_dualMap (n : ℕ) (g : N →ₗ[R] M) (x : ⨂[R]^n (Module.Dual R M)) :
    pairingDual R N n (PiTensorProduct.map (fun _ : Fin n ↦ g.dualMap) x) =
      (pairingDual R M n x) ∘ₗ PiTensorProduct.map (fun _ : Fin n ↦ g) := by
  have heq :
      pairingDual R N n ∘ₗ PiTensorProduct.map (fun _ : Fin n ↦ g.dualMap) =
        LinearMap.lcomp R R (PiTensorProduct.map (fun _ : Fin n ↦ g)) ∘ₗ
          pairingDual R M n := by
    ext f m
    simp
  exact LinearMap.congr_fun heq x

end Naturality

section FiniteProjective

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Module.Projective R M] [Module.Finite R M]

/-- When `M` is a finitely generated projective `R`-module, the tensor-power dual pairing
`TensorPower.pairingDual R M n : ⨂[R]^n (Module.Dual R M) →ₗ[R] Module.Dual R (⨂[R]^n M)` is
bijective for every `n : ℕ`. -/
theorem pairingDual_bijective (n : ℕ) :
    Function.Bijective (pairingDual R M n) := by
  have heq :
      pairingDual R M n =
        (PiTensorProduct.constantBaseRingEquiv (Fin n) R).toLinearEquiv.congrRight.toLinearMap ∘ₗ
          PiTensorProduct.piTensorHomMap (R := R) (s := fun _ : Fin n ↦ M)
            (t := fun _ : Fin n ↦ R) := by
    ext f m
    simp
  rw [heq, LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp PiTensorProduct.piTensorHomMap_bijective

end FiniteProjective

section FieldInjective

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem exists_finset_dual_span (n : ℕ) (x : ⨂[K]^n (Module.Dual K V)) :
    ∃ s : Finset (Module.Dual K V),
      x ∈ LinearMap.range
        (PiTensorProduct.mapIncl fun _ : Fin n ↦
          Submodule.span K (s : Set (Module.Dual K V))) := by
  classical
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    refine ⟨Finset.univ.image f, ?_⟩
    have hf : ∀ i : Fin n,
        f i ∈ Submodule.span K
          ((Finset.univ.image f : Finset (Module.Dual K V)) : Set (Module.Dual K V)) :=
      fun i ↦ Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i)))
    exact ⟨r • PiTensorProduct.tprod K (fun i ↦ ⟨f i, hf i⟩), by simp⟩
  | add x y hx hy =>
    obtain ⟨sx, ux, rfl⟩ := hx
    obtain ⟨sy, uy, rfl⟩ := hy
    refine ⟨sx ∪ sy, ?_⟩
    let incx : Submodule.span K (sx : Set (Module.Dual K V)) →ₗ[K]
        Submodule.span K (↑(sx ∪ sy) : Set (Module.Dual K V)) :=
      Submodule.inclusion (Submodule.span_mono (by push_cast; exact Set.subset_union_left))
    let incy : Submodule.span K (sy : Set (Module.Dual K V)) →ₗ[K]
        Submodule.span K (↑(sx ∪ sy) : Set (Module.Dual K V)) :=
      Submodule.inclusion (Submodule.span_mono (by push_cast; exact Set.subset_union_right))
    refine ⟨PiTensorProduct.map (fun _ ↦ incx) ux + PiTensorProduct.map (fun _ ↦ incy) uy, ?_⟩
    simp only [map_add, PiTensorProduct.mapIncl]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
      ← PiTensorProduct.map_comp]
    rfl

/-- Over any field `K` and any `K`-vector space `V` (of arbitrary, possibly infinite dimension),
`TensorPower.pairingDual K V n : ⨂[K]^n (Module.Dual K V) →ₗ[K] Module.Dual K (⨂[K]^n V)` is
injective for every `n : ℕ`. -/
theorem pairingDual_injective_of_field (n : ℕ) :
    Function.Injective (pairingDual K V n) := by
  intro x₁ x₂ hx₁₂
  rw [← sub_eq_zero]
  have hx : pairingDual K V n (x₁ - x₂) = 0 := by rw [map_sub, hx₁₂, sub_self]
  generalize x₁ - x₂ = x at hx ⊢
  clear x₁ x₂ hx₁₂
  obtain ⟨s, u, rfl⟩ := exists_finset_dual_span n x
  let W : Submodule K (Module.Dual K V) := Submodule.span K (s : Set (Module.Dual K V))
  have : FiniteDimensional K W := Module.Finite.span_of_finite K s.finite_toSet
  have : FiniteDimensional K (V ⧸ W.dualCoannihilator) :=
    Subspace.finiteDimensional_quot_dualCoannihilator_iff.mpr inferInstance
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property W.dualCoannihilator.mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let jEquiv : W ≃ₗ[K] Module.Dual K (V ⧸ W.dualCoannihilator) :=
    (LinearEquiv.ofEq W W.dualCoannihilator.dualAnnihilator
      Subspace.dualCoannihilator_dualAnnihilator_eq.symm).trans
        (Submodule.dualQuotEquivDualAnnihilator W.dualCoannihilator).symm
  have hsec_dual : sec.dualMap ∘ₗ W.subtype = jEquiv.toLinearMap := by
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro qv
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W.dualCoannihilator qv
    have hmk : W.dualCoannihilator.mkQ (sec (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v :=
      LinearMap.congr_fun hsec (Submodule.Quotient.mk v)
    have hsub : sec (Submodule.Quotient.mk v) - v ∈ W.dualCoannihilator :=
      (Submodule.Quotient.eq _).mp hmk
    have hw0 : w.1 (sec (Submodule.Quotient.mk v) - v) = 0 :=
      (Submodule.mem_dualCoannihilator _).mp hsub w.1 w.2
    have hjw : jEquiv w (Submodule.Quotient.mk v) = w.1 v := rfl
    change w.1 (sec (Submodule.Quotient.mk v)) = jEquiv w (Submodule.Quotient.mk v)
    rw [hjw, ← sub_eq_zero, ← map_sub]
    exact hw0
  have hmap_eq : (PiTensorProduct.congr (fun _ : Fin n ↦ jEquiv)) u =
      PiTensorProduct.map (fun _ : Fin n ↦ sec.dualMap)
        (PiTensorProduct.mapIncl (fun _ : Fin n ↦ W) u) := by
    have hcongr : (PiTensorProduct.congr (fun _ : Fin n ↦ jEquiv)).toLinearMap =
        PiTensorProduct.map (fun _ : Fin n ↦ jEquiv.toLinearMap) := by
      ext f
      simp
    rw [← LinearEquiv.coe_toLinearMap, hcongr]
    simp only [PiTensorProduct.mapIncl]
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp_rw [hsec_dual]
  have hzero : pairingDual K (V ⧸ W.dualCoannihilator) n
      ((PiTensorProduct.congr (fun _ : Fin n ↦ jEquiv)) u) = 0 := by
    rw [hmap_eq, pairingDual_map_dualMap, hx, LinearMap.zero_comp]
  have hu0 : u = 0 := by
    apply (PiTensorProduct.congr (fun _ : Fin n ↦ jEquiv)).injective
    apply (pairingDual_bijective n).1
    rw [hzero, map_zero, map_zero]
  simp [hu0]

end FieldInjective

end TensorPower

/-! ### 2. Graded dual pairing `T_R(M^*) → (T^c_R(M))^*` -/

namespace TauCeti.TensorWords

section DualPairing

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Graded dual pairing `R`-linear map
`TensorAlgebra R (Module.Dual R M) →ₗ[R] Module.Dual R (TensorWords R M)` assembling
`TensorPower.pairingDual R M n ∘ TensorAlgebra.tensorPowerProjection n` across all lengths `n`. -/
@[expose]
noncomputable def dualPairingLinearMap :
    TensorAlgebra R (Module.Dual R M) →ₗ[R] Module.Dual R (TensorWords R M) where
  toFun X := DirectSum.toModule R ℕ R fun n ↦
    TensorPower.pairingDual R M n (TensorAlgebra.tensorPowerProjection n X)
  map_add' _ _ := by
    apply linearMap_ext R M
    intro n x
    simp
  map_smul' _ _ := by
    apply linearMap_ext R M
    intro n x
    simp

variable {R M}

/-- Definitional action of `dualPairingLinearMap R M X` via `DirectSum.toModule`. -/
theorem dualPairingLinearMap_def (X : TensorAlgebra R (Module.Dual R M)) :
    dualPairingLinearMap R M X =
      DirectSum.toModule R ℕ R fun n ↦
        TensorPower.pairingDual R M n (TensorAlgebra.tensorPowerProjection n X) :=
  rfl

/-- Evaluating `dualPairingLinearMap R M X` on an included degree-`n` tensor `of R M n w` pairs
`TensorAlgebra.tensorPowerProjection n X` with `w` via `TensorPower.pairingDual R M n`. -/
@[simp, grind =]
theorem dualPairingLinearMap_apply_of (X : TensorAlgebra R (Module.Dual R M)) (n : ℕ)
    (w : TensorPower R n M) :
    dualPairingLinearMap R M X (of R M n w) =
      TensorPower.pairingDual R M n (TensorAlgebra.tensorPowerProjection n X) w :=
  toModule_of R M _ n w

/-- Evaluating `dualPairingLinearMap R M 1` on `z : TensorWords R M` returns the tensor-coalgebra
counit `counit R M z`. -/
@[simp, grind =]
theorem dualPairingLinearMap_one_apply (z : TensorWords R M) :
    dualPairingLinearMap R M 1 z = counit R M z := by
  have hext : dualPairingLinearMap R M 1 = counit R M := by
    apply linearMap_ext R M
    intro n x
    rw [dualPairingLinearMap_apply_of]
    have h1 : (1 : TensorAlgebra R (Module.Dual R M)) =
        TensorAlgebra.tprod R (Module.Dual R M) 0 Fin.elim0 := by
      simp [TensorAlgebra.tprod_apply]
    rw [h1, TensorAlgebra.tensorPowerProjection_tprod]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [dite_eq_left rfl, TensorPower.cast_refl, LinearEquiv.refl_apply,
        TensorPower.pairingDual_tprod_tprod, Fin.prod_univ_zero, counit_of_zero]
      have hx : PiTensorProduct.tprod R x = TensorPower.algebraMap₀ (R := R) (M := M) 1 := by
        rw [TensorPower.algebraMap₀_one, TensorPower.gOne_def]
        exact congrArg (PiTensorProduct.tprod R) (funext fun i ↦ i.elim0)
      rw [hx, LinearEquiv.symm_apply_apply]
    · simp [hn.ne, hn.ne']
  exact LinearMap.congr_fun hext z

/-- `dualPairingLinearMap R M 1` equals the coalgebra counit `counit R M`. -/
theorem dualPairingLinearMap_one :
    dualPairingLinearMap R M 1 = counit R M :=
  LinearMap.ext dualPairingLinearMap_one_apply

/-- Evaluating `dualPairingLinearMap R M` on a pure dual generator word `tprod R (Dual R M) d g`
and a pure primal word `of R M n (tprod R x)` yields `∏ i, g i (x i)` when `d = n` and `0`
otherwise. -/
theorem dualPairingLinearMap_tprod_apply_of_tprod (d n : ℕ) (g : Fin d → Module.Dual R M)
    (x : Fin n → M) :
    dualPairingLinearMap R M (TensorAlgebra.tprod R (Module.Dual R M) d g)
        (of R M n (PiTensorProduct.tprod R x)) =
      if h : d = n then ∏ i : Fin d, g i (x (Fin.cast h i)) else 0 := by
  rw [dualPairingLinearMap_apply_of, TensorAlgebra.tensorPowerProjection_tprod]
  split_ifs with h
  · rw [TensorPower.cast_tprod, TensorPower.pairingDual_tprod_tprod, ← Fin.prod_congr' _ h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  · simp

/-- Same-length evaluation of `dualPairingLinearMap R M` on `tprod R (Dual R M) n g` and
`of R M n (tprod R x)`. -/
@[simp↓, grind =]
theorem dualPairingLinearMap_tprod_apply_of_tprod_self (n : ℕ) (g : Fin n → Module.Dual R M)
    (x : Fin n → M) :
    dualPairingLinearMap R M (TensorAlgebra.tprod R (Module.Dual R M) n g)
        (of R M n (PiTensorProduct.tprod R x)) =
      ∏ i : Fin n, g i (x i) := by
  rw [dualPairingLinearMap_tprod_apply_of_tprod, dite_eq_left rfl]
  rfl

/-- Evaluating `dualPairingLinearMap R M (TensorAlgebra.ι R f)` on `of R M n (tprod R x)` selects
`f (x 0)` in degree `n = 1` and vanishes otherwise. -/
theorem dualPairingLinearMap_ι_apply_of_tprod (f : Module.Dual R M) (n : ℕ) (x : Fin n → M) :
    dualPairingLinearMap R M (TensorAlgebra.ι R f) (of R M n (PiTensorProduct.tprod R x)) =
      if h : n = 1 then f (x ⟨0, by omega⟩) else 0 := by
  have hι : TensorAlgebra.ι R f = TensorAlgebra.tprod R (Module.Dual R M) 1 (fun _ ↦ f) := by
    simp [TensorAlgebra.tprod_apply]
  rw [hι, dualPairingLinearMap_tprod_apply_of_tprod]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · rw [dite_eq_right hn.symm, dite_eq_right hn]

/-- Evaluating `dualPairingLinearMap R M (TensorAlgebra.ι R f)` on a length-`1` pure word
`of R M 1 (tprod R x)` equals `f (x 0)`. -/
@[simp↓, grind =]
theorem dualPairingLinearMap_ι_apply_of_one_tprod (f : Module.Dual R M) (x : Fin 1 → M) :
    dualPairingLinearMap R M (TensorAlgebra.ι R f) (of R M 1 (PiTensorProduct.tprod R x)) =
      f (x 0) := by
  rw [dualPairingLinearMap_ι_apply_of_tprod, dite_eq_left rfl]
  rfl

private theorem linearMap_ext_tprod {S N E : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
    [AddCommMonoid E] [Module S E] {F G : TensorAlgebra S N →ₗ[S] E}
    (htprod : ∀ (q : ℕ) (g : Fin q → N),
      F (TensorAlgebra.tprod S N q g) = G (TensorAlgebra.tprod S N q g)) : F = G := by
  apply LinearMap.ext
  intro z
  rw [← TensorAlgebra.ofDirectSum_toDirectSum z]
  generalize TensorAlgebra.toDirectSum z = y
  induction y using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | of d v =>
    induction v using PiTensorProduct.induction_on with
    | add u v hu hv => simp only [map_add, hu, hv]
    | smul_tprod r g =>
      rw [DirectSum.of_smul, map_smul, map_smul, map_smul, TensorAlgebra.ofDirectSum_of_tprod,
        htprod]

private theorem toConv_dualPairingLinearMap_ι_mul (f : Module.Dual R M)
    (Y : TensorAlgebra R (Module.Dual R M)) :
    toConv (dualPairingLinearMap R M (TensorAlgebra.ι R f * Y)) =
      toConv (dualPairingLinearMap R M (TensorAlgebra.ι R f)) *
        toConv (dualPairingLinearMap R M Y) := by
  let L : TensorAlgebra R (Module.Dual R M) →ₗ[R] WithConv (Module.Dual R (TensorWords R M)) :=
    (WithConv.linearEquiv R (Module.Dual R (TensorWords R M))).symm.toLinearMap ∘ₗ
      dualPairingLinearMap R M ∘ₗ LinearMap.mulLeft R (TensorAlgebra.ι R f)
  let R' : TensorAlgebra R (Module.Dual R M) →ₗ[R] WithConv (Module.Dual R (TensorWords R M)) :=
    LinearMap.mulLeft R (toConv (dualPairingLinearMap R M (TensorAlgebra.ι R f))) ∘ₗ
      (WithConv.linearEquiv R (Module.Dual R (TensorWords R M))).symm.toLinearMap ∘ₗ
        dualPairingLinearMap R M
  suffices h : L = R' from LinearMap.congr_fun h Y
  refine linearMap_ext_tprod fun q g ↦ ?_
  apply WithConv.ext
  apply linearMap_ext R M
  intro n x
  change dualPairingLinearMap R M (TensorAlgebra.ι R f * TensorAlgebra.tprod R _ q g)
      (of R M n (PiTensorProduct.tprod R x)) =
    LinearMap.mul' R R
      (TensorProduct.map (dualPairingLinearMap R M (TensorAlgebra.ι R f))
        (dualPairingLinearMap R M (TensorAlgebra.tprod R _ q g))
        (deconcatenation R M (of R M n (PiTensorProduct.tprod R x))))
  have hmul :
      TensorAlgebra.ι R f * TensorAlgebra.tprod R (Module.Dual R M) q g =
        TensorAlgebra.tprod R (Module.Dual R M) (1 + q)
          (Fin.append (fun _ : Fin 1 ↦ f) g) := by
    have hι : TensorAlgebra.ι R f = TensorAlgebra.tprod R (Module.Dual R M) 1 (fun _ ↦ f) := by
      simp [TensorAlgebra.tprod_apply]
    rw [hι, ← TensorAlgebra.ofDirectSum_of_tprod, ← TensorAlgebra.ofDirectSum_of_tprod,
      ← TensorAlgebra.ofDirectSum_of_tprod, ← map_mul, DirectSum.of_mul_of,
      TensorPower.tprod_mul_tprod]
  rw [hmul, dualPairingLinearMap_tprod_apply_of_tprod, deconcatenation_of,
    deconcatenationComponent_tprod, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
  by_cases hn : 1 + q = n
  · subst n
    rw [dite_eq_left rfl, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (1 + q + 1))]
    · rw [dualPairingLinearMap_ι_apply_of_tprod, dite_eq_left rfl,
        dualPairingLinearMap_tprod_apply_of_tprod, dite_eq_left (Nat.add_sub_cancel_left 1 q).symm,
        Fin.prod_univ_add, Fin.prod_univ_one]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [Fin.cast_refl, id_eq, Fin.append_right]
        exact congrArg (g j) (congrArg x (Fin.ext (by simp)))
    · intro i _ hi
      have hi1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
      rw [dualPairingLinearMap_ι_apply_of_tprod, dite_eq_right hi1, zero_mul]
    · simp
  · rw [dite_eq_right hn]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi1 : i.1 = 1
    · have hiq : q ≠ n - i.1 := by have := i.isLt; omega
      rw [dualPairingLinearMap_tprod_apply_of_tprod q (n - i.1), dite_eq_right hiq, mul_zero]
    · rw [dualPairingLinearMap_ι_apply_of_tprod, dite_eq_right hi1, zero_mul]

/-- `dualPairingLinearMap` intertwines concatenation multiplication on
`TensorAlgebra R (Module.Dual R M)` with deconcatenation convolution on
`WithConv (Module.Dual R (TensorWords R M))`. -/
theorem toConv_dualPairingLinearMap_mul (X Y : TensorAlgebra R (Module.Dual R M)) :
    toConv (dualPairingLinearMap R M (X * Y)) =
      toConv (dualPairingLinearMap R M X) * toConv (dualPairingLinearMap R M Y) := by
  induction X using TensorAlgebra.induction generalizing Y with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul, toConv_smul,
      toConv_smul, smul_mul_assoc]
    have h1 : toConv (dualPairingLinearMap R M 1) = 1 :=
      WithConv.ext dualPairingLinearMap_one
    rw [h1, one_mul]
  | ι f => exact toConv_dualPairingLinearMap_ι_mul f Y
  | mul a b ha hb =>
    rw [mul_assoc, ha (b * Y), hb Y, ha b, mul_assoc]
  | add a b ha hb =>
    rw [add_mul, map_add, map_add, toConv_add, toConv_add, ha Y, hb Y, add_mul]

variable (R M) in
/-- Canonical graded dual pairing `R`-algebra homomorphism from
`TensorAlgebra R (Module.Dual R M)` into the convolution dual
`WithConv (Module.Dual R (TensorWords R M))` of the deconcatenation tensor coalgebra. -/
@[expose]
noncomputable def dualPairingAlgHom :
    TensorAlgebra R (Module.Dual R M) →ₐ[R] WithConv (Module.Dual R (TensorWords R M)) where
  toFun X := toConv (dualPairingLinearMap R M X)
  map_one' := WithConv.ext dualPairingLinearMap_one
  map_mul' X Y := toConv_dualPairingLinearMap_mul X Y
  map_zero' := by simp
  map_add' X Y := by simp
  commutes' r := by
    apply WithConv.ext
    apply LinearMap.ext
    intro z
    change dualPairingLinearMap R M (algebraMap R (TensorAlgebra R (Module.Dual R M)) r) z =
      (algebraMap R (WithConv (Module.Dual R (TensorWords R M))) r) z
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      dualPairingLinearMap_one_apply, LinearMap.convAlgebraMap_apply, counit_eq_counit]
    simp

/-- Definitional underlying linear map of `dualPairingAlgHom R M`. -/
@[simp, grind =]
theorem ofConv_dualPairingAlgHom (X : TensorAlgebra R (Module.Dual R M)) :
    (dualPairingAlgHom R M X).ofConv = dualPairingLinearMap R M X :=
  rfl

/-- Evaluating `(dualPairingAlgHom R M X).ofConv` on `of R M n w` applies
`TensorPower.pairingDual R M n` to `TensorAlgebra.tensorPowerProjection n X` and `w`. -/
theorem dualPairingAlgHom_apply_of (X : TensorAlgebra R (Module.Dual R M)) (n : ℕ)
    (w : TensorPower R n M) :
    (dualPairingAlgHom R M X).ofConv (of R M n w) =
      TensorPower.pairingDual R M n (TensorAlgebra.tensorPowerProjection n X) w :=
  dualPairingLinearMap_apply_of X n w

/-- Evaluating `dualPairingLinearMap R M X` at the empty word `1 : TensorWords R M` recovers the
primitive counit `Coalgebra.counit X` on `TensorAlgebra R (Module.Dual R M)`. -/
@[simp, grind =]
theorem dualPairingLinearMap_apply_one (X : TensorAlgebra R (Module.Dual R M)) :
    dualPairingLinearMap R M X 1 = Coalgebra.counit (R := R) X := by
  induction X using TensorAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      dualPairingLinearMap_one_apply, counit_one, smul_eq_mul, mul_one,
      map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]
  | ι f =>
    rw [one_eq_of_zero, dualPairingLinearMap_ι_apply_of_tprod, dite_eq_right (by omega),
      TensorAlgebra.counit_ι]
  | mul a b ha hb =>
    have hmul := DFunLike.congr_fun
      (congrArg WithConv.ofConv (toConv_dualPairingLinearMap_mul a b)) (1 : TensorWords R M)
    change dualPairingLinearMap R M (a * b) 1 =
      LinearMap.mul' R R
        (TensorProduct.map (dualPairingLinearMap R M a) (dualPairingLinearMap R M b)
          (deconcatenation R M 1)) at hmul
    rw [deconcatenation_one, TensorProduct.map_tmul, LinearMap.mul'_apply, ha, hb] at hmul
    rw [hmul, Bialgebra.counit_mul]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]

/-- Evaluating `(dualPairingAlgHom R M X).ofConv` at `1 : TensorWords R M` recovers the primitive
counit `Coalgebra.counit X` on `TensorAlgebra R (Module.Dual R M)`. -/
theorem dualPairingAlgHom_apply_one (X : TensorAlgebra R (Module.Dual R M)) :
    (dualPairingAlgHom R M X).ofConv 1 = Coalgebra.counit (R := R) X :=
  dualPairingLinearMap_apply_one X

private theorem component_toDirectSum_eq_tensorPowerProjection {S N : Type*} [CommSemiring S]
    [AddCommMonoid N] [Module S N] (X : TensorAlgebra S N) (n : ℕ) :
    DirectSum.component S ℕ (fun d ↦ TensorPower S d N) n (TensorAlgebra.toDirectSum X) =
      TensorAlgebra.tensorPowerProjection n X := by
  have hext :
      DirectSum.component S ℕ (fun d ↦ TensorPower S d N) n ∘ₗ
          TensorAlgebra.toDirectSum.toLinearMap =
        TensorAlgebra.tensorPowerProjection n :=
    linearMap_ext_tprod fun d g ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        TensorAlgebra.toDirectSum_tensorPower_tprod, TensorAlgebra.tensorPowerProjection_tprod,
        ← DirectSum.lof_eq_of S, DirectSum.component.of]
      split_ifs with h
      · subst d; simp
      · simp
  exact LinearMap.congr_fun hext X

private theorem dualPairingAlgHom_injective_of_pairingDual_injective
    (hinj : ∀ n : ℕ, Function.Injective (TensorPower.pairingDual R M n)) :
    Function.Injective (dualPairingAlgHom R M) := by
  intro X Y hXY
  apply TensorAlgebra.equivDirectSum.injective
  apply DirectSum.ext_component R
  intro n
  change DirectSum.component R ℕ (fun d ↦ TensorPower R d (Module.Dual R M)) n
      (TensorAlgebra.toDirectSum X) =
    DirectSum.component R ℕ (fun d ↦ TensorPower R d (Module.Dual R M)) n
      (TensorAlgebra.toDirectSum Y)
  rw [component_toDirectSum_eq_tensorPowerProjection,
    component_toDirectSum_eq_tensorPowerProjection]
  apply hinj n
  apply LinearMap.ext
  intro w
  have hw := DFunLike.congr_fun (congrArg WithConv.ofConv hXY) (of R M n w)
  simpa only [ofConv_dualPairingAlgHom, dualPairingLinearMap_apply_of] using hw

/-- When `M` is finitely generated projective over `R`, the graded dual pairing algebra
homomorphism `dualPairingAlgHom R M` is injective. -/
theorem dualPairingAlgHom_injective_of_projective_of_finite
    [Module.Projective R M] [Module.Finite R M] :
    Function.Injective (dualPairingAlgHom R M) :=
  dualPairingAlgHom_injective_of_pairingDual_injective fun n ↦
    (TensorPower.pairingDual_bijective (R := R) (M := M) n).1

end DualPairing

section FieldDualPairing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over any field `K` and any `K`-vector space `V` (of arbitrary, possibly infinite dimension),
the graded dual pairing algebra homomorphism `dualPairingAlgHom K V` is injective. -/
theorem dualPairingAlgHom_injective_of_field :
    Function.Injective (dualPairingAlgHom K V) :=
  dualPairingAlgHom_injective_of_pairingDual_injective
    TensorPower.pairingDual_injective_of_field

end FieldDualPairing

section Witness

/-- Non-commutativity of the image of `dualPairingAlgHom R (Fin 2 → R)` in the convolution dual
`WithConv (Module.Dual R (TensorWords R (Fin 2 → R)))` over any nontrivial commutative semiring `R`,
witnessed by two coordinate functionals. -/
theorem exists_dualPairingAlgHom_mul_ne_comm (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ X Y : TensorAlgebra R (Module.Dual R (Fin 2 → R)),
      dualPairingAlgHom R (Fin 2 → R) X * dualPairingAlgHom R (Fin 2 → R) Y ≠
        dualPairingAlgHom R (Fin 2 → R) Y * dualPairingAlgHom R (Fin 2 → R) X := by
  let φ₀ : Module.Dual R (Fin 2 → R) := LinearMap.proj 0
  let ψ₁ : Module.Dual R (Fin 2 → R) := LinearMap.proj 1
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  refine ⟨TensorAlgebra.ι R φ₀, TensorAlgebra.ι R ψ₁, fun h ↦ ?_⟩
  rw [← map_mul (dualPairingAlgHom R (Fin 2 → R)),
    ← map_mul (dualPairingAlgHom R (Fin 2 → R))] at h
  have hw := DFunLike.congr_fun (congrArg WithConv.ofConv h)
    (of R (Fin 2 → R) 2 (PiTensorProduct.tprod R ![e₀, e₁]))
  have hm01 :
      TensorAlgebra.ι R φ₀ * TensorAlgebra.ι R ψ₁ =
        TensorAlgebra.tprod R (Module.Dual R (Fin 2 → R)) 2 ![φ₀, ψ₁] := by
    simp [TensorAlgebra.tprod_apply]
  have hm10 :
      TensorAlgebra.ι R ψ₁ * TensorAlgebra.ι R φ₀ =
        TensorAlgebra.tprod R (Module.Dual R (Fin 2 → R)) 2 ![ψ₁, φ₀] := by
    simp [TensorAlgebra.tprod_apply]
  rw [ofConv_dualPairingAlgHom, ofConv_dualPairingAlgHom, hm01, hm10,
    dualPairingLinearMap_tprod_apply_of_tprod_self,
    dualPairingLinearMap_tprod_apply_of_tprod_self,
    Fin.prod_univ_two, Fin.prod_univ_two] at hw
  simp [φ₀, ψ₁, e₀, e₁] at hw

/-- Concrete non-vacuity and non-commutativity witness on `TensorWords ℤ (Fin 2 → ℤ)`: the
convolution dual `WithConv (Module.Dual ℤ (TensorWords ℤ (Fin 2 → ℤ)))` is non-commutative,
witnessed by the image under `dualPairingAlgHom ℤ (Fin 2 → ℤ)` of two coordinate functionals. -/
theorem exists_dualPairingAlgHom_mul_ne_comm_int :
    ∃ X Y : TensorAlgebra ℤ (Module.Dual ℤ (Fin 2 → ℤ)),
      dualPairingAlgHom ℤ (Fin 2 → ℤ) X * dualPairingAlgHom ℤ (Fin 2 → ℤ) Y ≠
        dualPairingAlgHom ℤ (Fin 2 → ℤ) Y * dualPairingAlgHom ℤ (Fin 2 → ℤ) X :=
  exists_dualPairingAlgHom_mul_ne_comm ℤ

end Witness

end TauCeti.TensorWords
