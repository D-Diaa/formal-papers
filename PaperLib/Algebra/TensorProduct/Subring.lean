/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.TensorProduct.MulSemiringAction
public import TauCeti.Algebra.TensorProduct.Subring

import TauCeti.Algebra.TensorProduct.Galois

/-!
# Factorwise Product Actions, Bigalois Invariants, and Subring Tensor Squares

This module extends `TauCeti.Algebra.TensorProduct.MulSemiringAction`,
`TauCeti.Algebra.TensorProduct.Galois`, and `TauCeti.Algebra.TensorProduct.Subring` to establish,
unconditionally under standard Lean axioms:

1. **Factorwise product monoid actions**: compatibility of
   `Algebra.TensorProduct.prodMulSemiringAction` with the canonical factor inclusions `includeLeft`
   and `includeRight`, and equivariance under the tensor-product flip `Algebra.TensorProduct.comm`.
2. **Bigalois fixed subalgebra**: for arbitrary (possibly infinite) Galois extensions `L₁ / k` and
   `L₂ / k`, the tensors in `L₁ ⊗[k] L₂` fixed by every `Algebra.TensorProduct.congr σ τ`
   (`σ ∈ Gal(L₁/k)`, `τ ∈ Gal(L₂/k)`) are precisely the scalars from `k`.
3. **Integral tensor squares of subrings**: monotonicity of `Subring.tensorSquareRange R S` in `S`,
   surjectivity at `S = ⊤` over `R = ℤ`, flip invariance along `Algebra.TensorProduct.comm`,
   functorial pushforward under `Algebra.TensorProduct.map f f`, and strict properness witnesses for
   `ℤ[X] ≤ ℚ[X]` inside `ℚ[X] ⊗[ℚ] ℚ[X]`.

## Main definitions

* `PaperLib.Subring.intPolySubring`: the subring `ℤ[X]` of integer-coefficient polynomials inside
  `ℚ[X]`.

## Main results

* `PaperLib.Algebra.TensorProduct.prodMulSemiringAction_smul_includeLeft`,
  `PaperLib.Algebra.TensorProduct.prodMulSemiringAction_smul_includeRight`,
  `PaperLib.Algebra.TensorProduct.comm_prodMulSemiringAction_smul`: factorwise product monoid
  action laws on inclusions and under the tensor flip.
* `PaperLib.GaloisDescent.tensorProduct_forall_congr_eq_self_iff`: Bigalois fixed subalgebra
  characterization in `L₁ ⊗[k] L₂`.
* `PaperLib.Subring.tensorSquareRange_mono`, `PaperLib.Subring.tensorSquareRange_top_int`,
  `PaperLib.Subring.comm_comp_tensorSquareMap`, `PaperLib.Subring.comm_mem_tensorSquareRange_iff`,
  `PaperLib.Subring.map_tensorSquareRange`: structural laws for integral tensor squares of
  subrings.
* `PaperLib.Subring.intPolySubring_def`, `PaperLib.Subring.mem_intPolySubring_iff`,
  `PaperLib.Subring.bot_lt_tensorSquareRange_intPolySubring`,
  `PaperLib.Subring.tensorSquareRange_intPolySubring_lt_top`: membership characterization and strict
  intermediate tensor-square properness on `ℚ[X]`.

## References

* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Springer-Verlag, Berlin, Ch. V,
  §10, ISBN 3-540-19375-8, MR1080964.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §3 and Ch. III, §§1, 4, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. VI, §14 and
  Ch. XVI, §§1–6, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

tensor product, product action, Galois descent, subring, integral tensor square
-/

public section

open scoped TensorProduct Polynomial

namespace PaperLib

/-! ### Factorwise product monoid actions and Bigalois invariants -/

namespace Algebra.TensorProduct

section ProdAction

variable {R A B G H : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [Monoid G] [Monoid H] [MulSemiringAction G A] [SMulCommClass G R A]
  [MulSemiringAction H B] [SMulCommClass H R B]

attribute [local instance] _root_.Algebra.TensorProduct.prodMulSemiringAction

/-- Under the factorwise action `prodMulSemiringAction` of `G × H` on `A ⊗[R] B`, `(g, h)` acts on
the left algebra inclusion `includeLeft a` via `g` alone. -/
@[scoped grind =]
theorem prodMulSemiringAction_smul_includeLeft (p : G × H) (a : A) :
    p • (_root_.Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B) a) =
      _root_.Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B) (p.1 • a) := by
  simp only [_root_.Algebra.TensorProduct.includeLeft_apply,
    _root_.Algebra.TensorProduct.prodMulSemiringAction_smul_tmul, smul_one]

/-- Under the factorwise action `prodMulSemiringAction` of `G × H` on `A ⊗[R] B`, `(g, h)` acts on
the right algebra inclusion `includeRight b` via `h` alone. -/
@[scoped grind =]
theorem prodMulSemiringAction_smul_includeRight (p : G × H) (b : B) :
    p • (_root_.Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) b) =
      _root_.Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) (p.2 • b) := by
  simp only [_root_.Algebra.TensorProduct.includeRight_apply,
    _root_.Algebra.TensorProduct.prodMulSemiringAction_smul_tmul, smul_one]

/-- The canonical tensor flip `Algebra.TensorProduct.comm` intertwines the factorwise action of
`p : G × H` on `A ⊗[R] B` with the swapped action of `p.swap : H × G` on `B ⊗[R] A`. -/
theorem comm_prodMulSemiringAction_smul (p : G × H) (z : A ⊗[R] B) :
    _root_.Algebra.TensorProduct.comm R A B (p • z) =
      p.swap • _root_.Algebra.TensorProduct.comm R A B z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

end ProdAction

end Algebra.TensorProduct

namespace GaloisDescent

section Bigalois

variable {k L₁ L₂ : Type*} [Field k] [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
  [IsGalois k L₁] [IsGalois k L₂]

/-- **Bigalois fixed subalgebra.** Given Galois field extensions `L₁ / k` and `L₂ / k`, an element
`z : L₁ ⊗[k] L₂` is fixed by `Algebra.TensorProduct.congr σ τ` for all `σ : L₁ ≃ₐ[k] L₁` and
`τ : L₂ ≃ₐ[k] L₂` if and only if `z` lies in the image of `algebraMap k (L₁ ⊗[k] L₂)`. -/
theorem tensorProduct_forall_congr_eq_self_iff (z : L₁ ⊗[k] L₂) :
    (∀ (σ : L₁ ≃ₐ[k] L₁) (τ : L₂ ≃ₐ[k] L₂), _root_.Algebra.TensorProduct.congr σ τ z = z) ↔
      ∃ c : k, algebraMap k (L₁ ⊗[k] L₂) c = z := by
  constructor
  · intro hz
    have hz₁ : ∀ σ : L₁ ≃ₐ[k] L₁, TensorProduct.map σ.toLinearMap LinearMap.id z = z :=
      fun σ ↦ hz σ AlgEquiv.refl
    obtain ⟨x, rfl⟩ :=
      (TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq z).mp hz₁
    have hx : x ∈ Set.range (algebraMap k L₂) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      apply _root_.Algebra.TensorProduct.includeRight_injective (A := L₁)
        (algebraMap k L₁).injective
      simpa using hz AlgEquiv.refl τ
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, by
      rw [_root_.Algebra.TensorProduct.algebraMap_apply,
        _root_.Algebra.TensorProduct.tmul_one_eq_one_tmul, hc]⟩
  · rintro ⟨c, rfl⟩ σ τ
    exact AlgHomClass.commutes (_root_.Algebra.TensorProduct.congr σ τ) c

end Bigalois

end GaloisDescent

/-! ### Integral tensor squares of subrings and rational polynomial witnesses -/

namespace Subring

section TensorSquare

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Integral tensor-square ranges of subrings in `A ⊗[R] A` are monotone with respect to subring
inclusion. -/
@[scoped gcongr]
theorem tensorSquareRange_mono {S₁ S₂ : _root_.Subring A} (h : S₁ ≤ S₂) :
    _root_.Subring.tensorSquareRange R S₁ ≤ _root_.Subring.tensorSquareRange R S₂ := by
  rintro z hz
  rw [_root_.Subring.mem_tensorSquareRange_iff] at hz ⊢
  obtain ⟨t, rfl⟩ := hz
  let j : S₁ →ₐ[ℤ] S₂ := (_root_.Subring.inclusion h).toIntAlgHom
  refine ⟨_root_.Algebra.TensorProduct.map j j t, ?_⟩
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [j]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- For any `ℤ`-algebra `A`, the integral tensor-square range of the full subring `⊤ : Subring A`
is the entire tensor square `⊤ : Subring (A ⊗[ℤ] A)`. -/
@[scoped simp, scoped grind =]
theorem tensorSquareRange_top_int [Algebra ℤ A] :
    _root_.Subring.tensorSquareRange ℤ (⊤ : _root_.Subring A) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    exact _root_.Subring.tmul_mem_tensorSquareRange ℤ (⊤ : _root_.Subring A)
      (_root_.Subring.mem_top a) (_root_.Subring.mem_top b)
  | add x y hx hy => exact _root_.Subring.add_mem _ hx hy

/-- The canonical integral tensor-square map `Subring.tensorSquareMap R S` commutes with the
tensor-product flip `Algebra.TensorProduct.comm`. -/
theorem comm_comp_tensorSquareMap (S : _root_.Subring A) :
    ((_root_.Algebra.TensorProduct.comm R A A).toAlgHom.restrictScalars ℤ).comp
        (_root_.Subring.tensorSquareMap R S) =
      (_root_.Subring.tensorSquareMap R S).comp
        (_root_.Algebra.TensorProduct.comm ℤ S S).toAlgHom := by
  apply _root_.Algebra.TensorProduct.ext'
  intro x y
  simp

/-- Membership in `Subring.tensorSquareRange R S` is invariant under the tensor flip
`Algebra.TensorProduct.comm R A A`. -/
@[scoped grind =]
theorem comm_mem_tensorSquareRange_iff (S : _root_.Subring A) (z : A ⊗[R] A) :
    _root_.Algebra.TensorProduct.comm R A A z ∈ _root_.Subring.tensorSquareRange R S ↔
      z ∈ _root_.Subring.tensorSquareRange R S := by
  have hfwd : ∀ w : A ⊗[R] A, w ∈ _root_.Subring.tensorSquareRange R S →
      _root_.Algebra.TensorProduct.comm R A A w ∈ _root_.Subring.tensorSquareRange R S :=
    fun w hw ↦ by
      rw [_root_.Subring.mem_tensorSquareRange_iff] at hw ⊢
      obtain ⟨t, rfl⟩ := hw
      exact ⟨_root_.Algebra.TensorProduct.comm ℤ S S t,
        (DFunLike.congr_fun (comm_comp_tensorSquareMap (R := R) S) t).symm⟩
  refine ⟨fun hz ↦ ?_, hfwd z⟩
  have hzz := (_root_.Algebra.TensorProduct.comm R A A).apply_symm_apply z
  rw [_root_.Algebra.TensorProduct.comm_symm] at hzz
  rw [← hzz]
  exact hfwd _ hz

section Functoriality

variable {B : Type*} [Ring B] [Algebra R B]

/-- Pushing `Subring.tensorSquareRange R S` forward along `Algebra.TensorProduct.map f f` for an
`R`-algebra homomorphism `f : A →ₐ[R] B` yields the integral tensor-square range of `S.map f`. -/
theorem map_tensorSquareRange (f : A →ₐ[R] B) (S : _root_.Subring A) :
    _root_.Subring.map (_root_.Algebra.TensorProduct.map f f).toRingHom
        (_root_.Subring.tensorSquareRange R S) =
      _root_.Subring.tensorSquareRange R (_root_.Subring.map f.toRingHom S) := by
  let g : S →ₐ[ℤ] _root_.Subring.map f.toRingHom S :=
    ((f.toRingHom.comp S.subtype).codRestrict (_root_.Subring.map f.toRingHom S)
      fun x ↦ _root_.Subring.mem_map.mpr ⟨x, x.2, rfl⟩).toIntAlgHom
  have hsurj : Function.Surjective g := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  have hcomp :
      ((_root_.Algebra.TensorProduct.map f f).restrictScalars ℤ).comp
          (_root_.Subring.tensorSquareMap R S) =
        (_root_.Subring.tensorSquareMap R (_root_.Subring.map f.toRingHom S)).comp
          (_root_.Algebra.TensorProduct.map g g) :=
    _root_.Algebra.TensorProduct.ext' fun x y ↦ by
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        _root_.Subring.tensorSquareMap_tmul, _root_.Algebra.TensorProduct.map_tmul]
      rfl
  ext z
  simp only [_root_.Subring.mem_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    _root_.Subring.mem_tensorSquareRange_iff]
  constructor
  · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
    exact ⟨_root_.Algebra.TensorProduct.map g g t, (DFunLike.congr_fun hcomp t).symm⟩
  · rintro ⟨u, rfl⟩
    have hsurj_lin : Function.Surjective g.toLinearMap := hsurj
    obtain ⟨t, ht⟩ := TensorProduct.map_surjective hsurj_lin hsurj_lin u
    have ht' : _root_.Algebra.TensorProduct.map g g t = u := ht
    rw [← ht']
    exact ⟨_root_.Subring.tensorSquareMap R S t, ⟨t, rfl⟩, DFunLike.congr_fun hcomp t⟩

end Functoriality

end TensorSquare

section IntPolyWitness

/-- The subring `ℤ[X]` of integer-coefficient polynomials inside the rational polynomial ring
`ℚ[X]`. -/
noncomputable def intPolySubring : _root_.Subring ℚ[X] :=
  (Polynomial.mapRingHom (Int.castRingHom ℚ)).range

/-- Explicit unfolding of `PaperLib.Subring.intPolySubring` as the range of
`Polynomial.mapRingHom (Int.castRingHom ℚ)`. -/
theorem intPolySubring_def :
    intPolySubring = (Polynomial.mapRingHom (Int.castRingHom ℚ)).range := by
  rfl

/-- Membership in `PaperLib.Subring.intPolySubring` characterizes rational polynomials with integer
coefficients. -/
@[grind =]
theorem mem_intPolySubring_iff (p : ℚ[X]) :
    p ∈ intPolySubring ↔ ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = p := by
  exact RingHom.mem_range

private noncomputable def evalAtZero : ℚ[X] ⊗[ℚ] ℚ[X] →ₐ[ℚ] ℚ :=
  _root_.Algebra.TensorProduct.productMap (Polynomial.aeval 0) (Polynomial.aeval 0)

private lemma evalAtZero_tensorSquareMap_mem (u : intPolySubring ⊗[ℤ] intPolySubring) :
    evalAtZero (_root_.Subring.tensorSquareMap ℚ intPolySubring u) ∈
      (Int.castRingHom ℚ).range := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨px, hpx⟩ := (mem_intPolySubring_iff _).mp x.2
    obtain ⟨py, hpy⟩ := (mem_intPolySubring_iff _).mp y.2
    have hx : Polynomial.aeval (0 : ℚ) (x : ℚ[X]) = (px.coeff 0 : ℚ) := by
      rw [← Polynomial.coeff_zero_eq_aeval_zero, ← hpx, Polynomial.coeff_map, Int.coe_castRingHom]
    have hy : Polynomial.aeval (0 : ℚ) (y : ℚ[X]) = (py.coeff 0 : ℚ) := by
      rw [← Polynomial.coeff_zero_eq_aeval_zero, ← hpy, Polynomial.coeff_map, Int.coe_castRingHom]
    refine ⟨px.coeff 0 * py.coeff 0, ?_⟩
    simp [evalAtZero, hx, hy]
  | add u v hu hv =>
    rw [map_add, map_add]
    exact _root_.Subring.add_mem _ hu hv

/-- In `ℚ[X] ⊗[ℚ] ℚ[X]`, the integral tensor-square range of `ℤ[X]` strictly contains the prime
subring `⊥`. -/
theorem bot_lt_tensorSquareRange_intPolySubring :
    ⊥ < _root_.Subring.tensorSquareRange ℚ intPolySubring := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hX : (Polynomial.X : ℚ[X]) ∈ intPolySubring :=
    (mem_intPolySubring_iff _).mpr ⟨Polynomial.X, by simp⟩
  have hmem : (Polynomial.X : ℚ[X]) ⊗ₜ[ℚ] (Polynomial.X : ℚ[X]) ∈
      _root_.Subring.tensorSquareRange ℚ intPolySubring :=
    _root_.Subring.tmul_mem_tensorSquareRange ℚ intPolySubring hX hX
  rw [← h, _root_.Subring.mem_bot] at hmem
  obtain ⟨n, hn⟩ := hmem
  let ev₁ : ℚ[X] ⊗[ℚ] ℚ[X] →ₐ[ℚ] ℚ :=
    _root_.Algebra.TensorProduct.productMap (Polynomial.aeval 1) (Polynomial.aeval 1)
  have h1 := congrArg ev₁ hn
  have h0 := congrArg evalAtZero hn
  simp only [ev₁, evalAtZero, map_intCast, _root_.Algebra.TensorProduct.productMap_apply_tmul,
    Polynomial.aeval_X, mul_one, mul_zero] at h1 h0
  linarith

/-- In `ℚ[X] ⊗[ℚ] ℚ[X]`, the integral tensor-square range of `ℤ[X]` is strictly smaller than the
ambient rational tensor square `⊤`. -/
theorem tensorSquareRange_intPolySubring_lt_top :
    _root_.Subring.tensorSquareRange ℚ intPolySubring < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmem : (Polynomial.C (1 / 2 : ℚ) : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X]) ∈
      (⊤ : _root_.Subring (ℚ[X] ⊗[ℚ] ℚ[X])) := _root_.Subring.mem_top _
  rw [← h, _root_.Subring.mem_tensorSquareRange_iff] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hval := evalAtZero_tensorSquareMap_mem t
  rw [ht] at hval
  obtain ⟨m, hm⟩ := hval
  simp only [Int.coe_castRingHom, evalAtZero, _root_.Algebra.TensorProduct.productMap_apply_tmul,
    Polynomial.aeval_C, _root_.Algebra.algebraMap_self, RingHom.id_apply, map_one, mul_one] at hm
  have hm2 := congrArg (· * 2) hm
  norm_num at hm2
  norm_cast at hm2
  omega

end IntPolyWitness

end Subring

end PaperLib

end
