module

public import PaperLib.RepresentationTheory.Tilting.TorsionPair.CrawleyBoevey
public import PaperLib.RingTheory.Flat.PureInjective

import PaperLib.RepresentationTheory.Tilting.TorsionPair.TauTiltingFinite
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Purity, Sam Dean's Lemma, and Torsion-Finiteness of Finite-Dimensional Algebras

Building on `PaperLib.RepresentationTheory.Tilting.TorsionPair.CrawleyBoevey`,
`PaperLib.RepresentationTheory.Tilting.TorsionPair.TauTiltingFinite`, and
`PaperLib.RingTheory.Flat.PureInjective`, this module establishes:

1. **Pure embedding into finite-dimensional quotients**: for any left module `X` over a
   finite-dimensional `k`-algebra `Λ`, the canonical evaluation homomorphism into the product of
   all finite-dimensional quotients of `X` is a pure monomorphism
   (`PaperLib.ModuleCat.isPureMono_evalCofiniteQuotient`).
2. **Pure submodules and product closure of `limClosure U`**: for any finite-dimensional torsion
   class `U` in `mod(Λ)`, `limClosure U` is closed under pure submodules
   (`PaperLib.ModuleCat.limClosure_of_isPureMono`), and `limClosure U` is closed under `u`-small
   products if and only if `U = isFinitelyGeneratedByObj M ⊓ finDimProp k Λ` for some
   finite-dimensional `Λ`-module `M` (`PaperLib.ModuleCat.isClosedUnderProducts_limClosure_iff`).
3. **Sam Dean's Lemma**: for any class `V ≤ finDimProp k Λ` of finite-dimensional left `Λ`-modules,
   its left Hom-orthogonal `V.leftOrthogonal` is closed under `u`-small products
   (`PaperLib.ModuleCat.isClosedUnderProducts_leftOrthogonal_of_le_finDim`).
4. **Characterization of `(Gen(M), M^⊥)`**: for a Dickson torsion pair `(T, F)` in
   `ModuleCat.{u} Λ`, equivalence of:
   - `T ⊓ finDimProp k Λ = isFinitelyGeneratedByObj M ⊓ finDimProp k Λ` for finite-dimensional `M`;
   - `(T, F) = (isGeneratedByObj M, {M}^⊥)` for finite-dimensional `M`;
   - `T` is closed under `u`-small products and `F` is closed under direct limits.
5. **Torsion-finiteness `(TF1)`–`(TF4)`**: definitions of
   `PaperLib.Algebra.SatisfiesTF1`–`SatisfiesTF4`, unconditional equivalences (`TF1 ↔ TF2`,
   `TF2 ↔ TF3`, `TF4 → TF3`, `TF2 ∧ TF3 → TF4`), the unconditional 4-way TFAE
   `PaperLib.Algebra.tfae_tf` (combining Sam Dean's lemma, Crawley–Boevey, and
   Demonet–Iyama–Jasso), the field base case `Λ = k`, and negative `[Nontrivial]` witnesses
   refuting all four conditions over `ℚ[X]` (and `(TF4)` over `ℤ`).

## Main declarations

* `PaperLib.ModuleCat.evalCofiniteQuotient`,
  `PaperLib.ModuleCat.isPureMono_evalCofiniteQuotient`: canonical map into the product of
  finite-dimensional quotients and proof that it is a pure monomorphism.
* `PaperLib.ModuleCat.limClosure_of_isPureMono`,
  `PaperLib.ModuleCat.isClosedUnderProducts_limClosure_iff`: closure of `limClosure U` under pure
  submodules and product-closure characterization.
* `PaperLib.ModuleCat.isClosedUnderProducts_leftOrthogonal_of_le_finDim`: Sam Dean's lemma.
* `PaperLib.ModuleCat.tfae_finDimGen_genByObj_closedUnderProducts_directLimits`: three-way
  equivalence characterizing Dickson torsion pairs of the form `(isGeneratedByObj M, {M}^⊥)`.
* `PaperLib.Algebra.SatisfiesTF1`, `PaperLib.Algebra.SatisfiesTF2`,
  `PaperLib.Algebra.SatisfiesTF3`, `PaperLib.Algebra.SatisfiesTF4`,
  `PaperLib.Algebra.satisfiesTF1_iff_satisfiesTF2`,
  `PaperLib.Algebra.satisfiesTF2_iff_forall_isFinDimTorsionClass_eq_gen`,
  `PaperLib.Algebra.satisfiesTF2_iff_satisfiesTF3`, `PaperLib.Algebra.SatisfiesTF4.satisfiesTF3`,
  `PaperLib.Algebra.satisfiesTF4_of_satisfiesTF2_of_satisfiesTF3`, `PaperLib.Algebra.tfae_tf`:
  torsion-finiteness conditions and unconditional four-way equivalence.
* `PaperLib.Algebra.satisfiesTF1_self`, `PaperLib.Algebra.satisfiesTF2_self`,
  `PaperLib.Algebra.satisfiesTF3_self`, `PaperLib.Algebra.satisfiesTF4_self`,
  `PaperLib.Algebra.tfae_tf_self`:
  verification of `(TF1)`–`(TF4)` for any field `Λ = k`.
* `PaperLib.Algebra.not_satisfiesTF1_polynomial_rat`,
  `PaperLib.Algebra.not_satisfiesTF2_polynomial_rat`,
  `PaperLib.Algebra.not_satisfiesTF3_polynomial_rat`,
  `PaperLib.Algebra.not_satisfiesTF4_polynomial_rat`, `PaperLib.Algebra.not_satisfiesTF4_int`:
  negative witnesses refuting `(TF1)`–`(TF4)`.

## References

* William Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra (1994),
  DOI: 10.1080/00927879408824927.
* Maurice Auslander, Idun Reiten, and Sverre O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press (1995),
  ISBN: 978-0-521-41134-9, DOI: 10.1017/cbo9780511623608.
* Ibrahim Assem, Daniel Simson, and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras*, London Mathematical Society Student Texts **65**, Cambridge University
  Press (2006), DOI: 10.1017/cbo9780511614309.
* Mike Prest, *Purity, Spectra and Localisation*, Encyclopedia of Mathematics and its Applications
  **121**, Cambridge University Press (2009), DOI: 10.1017/cbo9781139644242.
* Takahide Adachi, Osamu Iyama, and Idun Reiten, *$\tau$-tilting theory*, Compositio Math.
  (2014), DOI: 10.1112/s0010437x13007422.
* Laurent Demonet, Osamu Iyama, and Gustavo Jasso, *$\tau$-Tilting Finite Algebras, Bricks, and
  $g$-Vectors*, Int. Math. Res. Not. (2019), DOI: 10.1093/imrn/rnx135.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open _root_.ModuleCat (piIsoPi piIsoPi_inv_kernel_ι coprodIsoDirectSum ofHom
  lof_coprodIsoDirectSum_inv)
open scoped _root_.ModuleCat ZeroObject

universe u

/-! ### 1. Pure Embedding into the Product of Finite-Dimensional Quotients -/

namespace PaperLib.ModuleCat

section EvalCofiniteQuotient

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

/-- Canonical `Λ`-linear evaluation homomorphism from a left `Λ`-module `X` into the product of
all its quotients `X ⧸ N` that are finite-dimensional over `k`. -/
@[expose] def evalCofiniteQuotient (X : ModuleCat.{u} Λ) :
    X →ₗ[Λ] ∀ N : {N : Submodule Λ X // FiniteDimensional k (X ⧸ N)}, X ⧸ N.1 :=
  LinearMap.pi fun N ↦ N.1.mkQ

/-- Definitional formula for `evalCofiniteQuotient`. -/
lemma evalCofiniteQuotient_def (X : ModuleCat.{u} Λ) :
    evalCofiniteQuotient k X = LinearMap.pi fun N ↦ N.1.mkQ := rfl

/-- Coordinate evaluation of `evalCofiniteQuotient`. -/
@[simp, grind =]
lemma evalCofiniteQuotient_apply (X : ModuleCat.{u} Λ) (x : X)
    (N : {N : Submodule Λ X // FiniteDimensional k (X ⧸ N)}) :
    evalCofiniteQuotient k X x N = Submodule.Quotient.mk x := rfl

end EvalCofiniteQuotient

section PureCofiniteProduct

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

private lemma evalCofiniteQuotient_injective (X : ModuleCat.{u} Λ) :
    Function.Injective (evalCofiniteQuotient k X) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hne : x ∉ (⊥ : Submodule k X) := by simpa using hx0
  obtain ⟨φ, _, hφx⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule k X) →ₗ[k] k) hne 1
  let ψ : X →ₗ[k] (Λ →ₗ[k] k) :=
    { toFun := fun y ↦
        { toFun := fun a ↦ φ (a • y)
          map_add' := fun a b ↦ by rw [add_smul, map_add]
          map_smul' := fun c a ↦ by
            simp only [RingHom.id_apply, smul_assoc, map_smul, smul_eq_mul] }
      map_add' := fun y z ↦ by ext a; simp [smul_add]
      map_smul' := fun c y ↦ by ext a; simp [smul_comm a c y] }
  let N : Submodule Λ X :=
    { carrier := {y : X | ∀ a : Λ, φ (a • y) = 0}
      zero_mem' := fun a ↦ by simp
      add_mem' := fun {y z} hy hz a ↦ by rw [smul_add, map_add, hy a, hz a, add_zero]
      smul_mem' := fun r {y} hy a ↦ by rw [smul_smul]; exact hy (a * r) }
  have hNker : N.restrictScalars k = LinearMap.ker ψ := by
    ext y
    change (∀ a : Λ, φ (a • y) = 0) ↔ ψ y = 0
    exact ⟨fun h ↦ LinearMap.ext h, fun h a ↦ LinearMap.congr_fun h a⟩
  have hNfin : FiniteDimensional k (X ⧸ N) := by
    let ψq : (X ⧸ N) →ₗ[k] (Λ →ₗ[k] k) := (N.restrictScalars k).liftQ ψ (by rw [hNker])
    have hψq_inj : Function.Injective ψq := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with | _ y =>
      have hy : y ∈ LinearMap.ker ψ := hq
      rw [← hNker] at hy
      exact (Submodule.Quotient.mk_eq_zero N).mpr hy
    exact FiniteDimensional.of_injective ψq hψq_inj
  have hxN : x ∈ N := (Submodule.Quotient.mk_eq_zero N).mp (congrFun hx ⟨N, hNfin⟩)
  have h10 : (1 : k) = 0 := by
    have := hxN 1
    rwa [one_smul, hφx] at this
  exact one_ne_zero h10

private def dualOpSMul (X : Type u) [AddCommGroup X] [Module Λ X] [Module k X]
    [IsScalarTower k Λ X] (a : Λᵐᵒᵖ) (φ : Module.Dual k X) : Module.Dual k X where
  toFun x := φ (a.unop • x)
  map_add' x y := by rw [smul_add, map_add]
  map_smul' c x := by rw [smul_comm a.unop c x, map_smul]; rfl

@[instance_reducible]
private def instModuleOpDual (X : Type u) [AddCommGroup X] [Module Λ X] [Module k X]
    [IsScalarTower k Λ X] : Module Λᵐᵒᵖ (Module.Dual k X) where
  smul := dualOpSMul (k := k) (Λ := Λ) X
  one_smul φ := by ext x; change φ ((1 : Λ) • x) = φ x; rw [one_smul]
  mul_smul a b φ := by
    ext x
    change φ ((b.unop * a.unop) • x) = φ (b.unop • (a.unop • x))
    rw [mul_smul]
  smul_zero _ := by ext; rfl
  smul_add _ _ _ := by ext; rfl
  add_smul a b φ := by
    ext x
    change φ ((a.unop + b.unop) • x) = φ (a.unop • x) + φ (b.unop • x)
    rw [add_smul, map_add]
  zero_smul φ := by ext x; change φ ((0 : Λ) • x) = 0; rw [zero_smul, map_zero]

private lemma finiteDimensional_quotient_annihilator_finset (X : ModuleCat.{u} Λ)
    {ι : Type*} [Finite ι] (φ : ι → Module.Dual k X) :
    let N : Submodule Λ X :=
      { carrier := {x : X | ∀ (i : ι) (a : Λ), φ i (a • x) = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun {x y} hx hy i a ↦ by rw [smul_add, map_add, hx i a, hy i a, add_zero]
        smul_mem' := fun r {x} hx i a ↦ by rw [smul_smul]; exact hx i (a * r) }
    FiniteDimensional k (X ⧸ N) := by
  intro N
  let ev : X →ₗ[k] (ι → (Λ →ₗ[k] k)) :=
    { toFun := fun x i ↦
        { toFun := fun a ↦ φ i (a • x)
          map_add' := fun a b ↦ by rw [add_smul, map_add]
          map_smul' := fun c a ↦ by simp [smul_assoc, map_smul] }
      map_add' := fun x y ↦ by ext i a; simp [smul_add]
      map_smul' := fun c x ↦ by ext i a; simp [smul_comm a c x] }
  have hker : N.restrictScalars k = LinearMap.ker ev := by
    ext x
    change (∀ i a, φ i (a • x) = 0) ↔ ev x = 0
    exact ⟨fun hx ↦ funext fun i ↦ LinearMap.ext fun a ↦ hx i a,
      fun hx i a ↦ LinearMap.congr_fun (congrFun hx i) a⟩
  let evq : (X ⧸ N) →ₗ[k] (ι → (Λ →ₗ[k] k)) := (N.restrictScalars k).liftQ ev (by rw [hker])
  have hinj : Function.Injective evq := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with | _ x =>
    have hx : x ∈ LinearMap.ker ev := hq
    rw [← hker] at hx
    exact (Submodule.Quotient.mk_eq_zero N).mpr hx
  exact FiniteDimensional.of_injective evq hinj

/-- Over a finite-dimensional `k`-algebra `Λ`, every left `Λ`-module `X` embeds as a pure
submodule into the product of all its finite-dimensional quotients. -/
theorem isPureMono_evalCofiniteQuotient (X : ModuleCat.{u} Λ) :
    (evalCofiniteQuotient k X).IsPureMono := by
  refine ⟨evalCofiniteQuotient_injective X, fun {P Q} _ _ _ _ _ _ f g ⟨h, hfg⟩ ↦ ?_⟩
  classical
  let _ : Module k P := Module.restrictScalars k Λ P
  let _ : Module k Q := Module.restrictScalars k Λ Q
  have : IsScalarTower k Λ P := IsScalarTower.restrictScalars k Λ P
  have : IsScalarTower k Λ Q := IsScalarTower.restrictScalars k Λ Q
  have hPfin : FiniteDimensional k P := Module.Finite.trans Λ P
  have hQfin : FiniteDimensional k Q := Module.Finite.trans Λ Q
  let bP := Module.finBasis k P
  let bQ := Module.finBasis k Q
  let bΛ := Module.finBasis k Λ
  let nP := Module.finrank k P
  let nQ := Module.finrank k Q
  let nΛ := Module.finrank k Λ
  let ι := (Fin nΛ × Fin nQ) ⊕ Fin nP
  let T : (Fin nQ → X) →ₗ[k] (ι → X) :=
    { toFun := fun v ↦ Sum.elim
        (fun p ↦ bΛ p.1 • v p.2 - ∑ j : Fin nQ, bQ.repr (bΛ p.1 • bQ p.2) j • v j)
        (fun i ↦ ∑ j : Fin nQ, bQ.repr (f (bP i)) j • v j)
      map_add' := fun u v ↦ by
        ext (p | i)
        · simp only [Pi.add_apply, Sum.elim_inl, smul_add, Finset.sum_add_distrib]
          abel
        · simp only [Pi.add_apply, Sum.elim_inr, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext (p | i)
        · simp only [Pi.smul_apply, Sum.elim_inl, RingHom.id_apply, smul_sub, Finset.smul_sum,
            smul_comm (bΛ p.1) c, smul_comm (bQ.repr _ _) c]
        · simp only [Pi.smul_apply, Sum.elim_inr, RingHom.id_apply, Finset.smul_sum,
            smul_comm (bQ.repr _ _) c] }
  let target : ι → X := Sum.elim (fun _ ↦ 0) (fun i ↦ g (bP i))
  have hmem : target ∈ LinearMap.range T := by
    by_contra hnot
    obtain ⟨Ψ, hΨ_range, hΨ_tgt⟩ :=
      LinearMap.exists_extend_of_notMem (0 : LinearMap.range T →ₗ[k] k) hnot 1
    let φ (t : ι) : Module.Dual k X :=
      { toFun := fun x ↦ Ψ (Pi.single t x)
        map_add' := fun x y ↦ by rw [Pi.single_add (f := fun _ : ι ↦ (X : Type u)), map_add]
        map_smul' := fun c x ↦ by
          rw [Pi.single_smul' (β := (X : Type u)), map_smul]
          rfl }
    have hΨ_decomp : ∀ w : ι → X, Ψ w = ∑ t : ι, φ t (w t) := fun w ↦ by
      have hw : w = ∑ t : ι, Pi.single t (w t) := by ext t; simp
      conv_lhs => rw [hw]
      rw [map_sum]
      rfl
    let N : Submodule Λ X :=
      { carrier := {x : X | ∀ (t : ι) (a : Λ), φ t (a • x) = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun {x y} hx hy t a ↦ by rw [smul_add, map_add, hx t a, hy t a, add_zero]
        smul_mem' := fun r {x} hx t a ↦ by rw [smul_smul]; exact hx t (a * r) }
    have hNfin : FiniteDimensional k (X ⧸ N) :=
      finiteDimensional_quotient_annihilator_finset (k := k) X φ
    let hN : Q →ₗ[Λ] (X ⧸ N) :=
      (LinearMap.proj (R := Λ) (φ := fun M : {M : Submodule Λ X // FiniteDimensional k (X ⧸ M)} ↦
        X ⧸ M.1) ⟨N, hNfin⟩).comp h
    have hv_ex : ∀ j : Fin nQ, ∃ x : X, N.mkQ x = hN (bQ j) :=
      fun j ↦ N.mkQ_surjective (hN (bQ j))
    choose v hv using hv_ex
    have hTv_diff : ∀ t : ι, T v t - target t ∈ N := fun t ↦ by
      rw [← Submodule.Quotient.mk_eq_zero N]
      rcases t with p | i
      · change N.mkQ ((bΛ p.1 • v p.2 - ∑ j : Fin nQ, bQ.repr (bΛ p.1 • bQ p.2) j • v j) - 0) = 0
        rw [sub_zero, map_sub, map_smul, map_sum, sub_eq_zero]
        have h1 : N.mkQ (v p.2) = hN (bQ p.2) := hv p.2
        rw [h1, ← map_smul]
        have h2 : ∑ j : Fin nQ, N.mkQ (bQ.repr (bΛ p.1 • bQ p.2) j • v j) =
            hN (∑ j : Fin nQ, bQ.repr (bΛ p.1 • bQ p.2) j • bQ j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hv j]
        rw [h2, bQ.sum_repr]
      · change N.mkQ ((∑ j : Fin nQ, bQ.repr (f (bP i)) j • v j) - g (bP i)) = 0
        rw [map_sub, map_sum, sub_eq_zero]
        have h2 : ∑ j : Fin nQ, N.mkQ (bQ.repr (f (bP i)) j • v j) =
            hN (∑ j : Fin nQ, bQ.repr (f (bP i)) j • bQ j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hv j]
        rw [h2, bQ.sum_repr]
        exact congrFun (LinearMap.congr_fun hfg (bP i)) ⟨N, hNfin⟩
    have hΨTv : Ψ (T v) = 0 := LinearMap.congr_fun hΨ_range ⟨T v, ⟨v, rfl⟩⟩
    have hΨdiff : Ψ (T v) = Ψ target := by
      rw [hΨ_decomp (T v), hΨ_decomp target]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht := hTv_diff t t 1
      rw [one_smul, map_sub, sub_eq_zero] at ht
      exact ht
    exact one_ne_zero (hΨ_tgt.symm.trans (hΨdiff.symm.trans hΨTv))
  obtain ⟨v, hv⟩ := hmem
  let h₀k : Q →ₗ[k] X := bQ.constr k v
  have hsmul : ∀ (a : Λ) (q : Q), h₀k (a • q) = a • h₀k q := by
    intro a q
    have ha : ∀ j : Fin nQ, h₀k (a • bQ j) = a • h₀k (bQ j) := fun j ↦ by
      rw [← bΛ.sum_repr a]
      simp only [Finset.sum_smul, map_sum, smul_assoc]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [h₀k.map_smul]
      congr 1
      have h1 : T v (.inl (s, j)) = 0 := congrFun hv (.inl (s, j))
      have h2 : bΛ s • v j = ∑ l : Fin nQ, bQ.repr (bΛ s • bQ j) l • v l :=
        sub_eq_zero.mp h1
      rw [← bQ.sum_repr (bΛ s • bQ j), map_sum]
      simp only [h₀k, map_smul, Module.Basis.constr_basis]
      exact h2.symm
    rw [← bQ.sum_repr q]
    simp only [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm a (bQ.repr q j) (bQ j), h₀k.map_smul, h₀k.map_smul, ha j, smul_comm]
  let h₀ : Q →ₗ[Λ] X :=
    { toFun := h₀k
      map_add' := h₀k.map_add
      map_smul' := hsmul }
  refine ⟨h₀, LinearMap.ext fun p ↦ ?_⟩
  rw [← bP.sum_repr p]
  simp only [LinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul_of_tower f, LinearMap.map_smul_of_tower h₀, LinearMap.map_smul_of_tower g]
  congr 1
  have hi : T v (.inr i) = g (bP i) := congrFun hv (.inr i)
  change h₀k (f (bP i)) = g (bP i)
  rw [← bQ.sum_repr (f (bP i)), map_sum]
  simp only [h₀k, map_smul, Module.Basis.constr_basis]
  exact hi

end PureCofiniteProduct

/-! ### 2. Pure Submodules and Product Closure of `limClosure U` -/

section PureSubmodulesAndProducts

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- For any finite-dimensional torsion class `U` in `mod(Λ)` and any pure monomorphism
`u : K →ₗ[Λ] M`, if `M ∈ limClosure U`, then `K ∈ limClosure U`. -/
theorem limClosure_of_isPureMono {U : ObjectProperty (ModuleCat.{u} Λ)}
    (hU : IsFinDimTorsionClass k Λ U) {K M : ModuleCat.{u} Λ} (u : K →ₗ[Λ] M)
    (hu : u.IsPureMono) (hM : limClosure U M) : limClosure U K := by
  obtain ⟨V, hUV⟩ := hU
  have hUeq := (crawleyBoevey_limClosure_eq hUV).1
  rw [hUeq] at hM ⊢
  intro Y g hg
  have hex_x : ∃ x : K, g.hom x ≠ 0 := by
    by_contra! hall
    exact hg (by ext x; exact hall x)
  obtain ⟨x, hgx⟩ := hex_x
  -- Let P = Λ · x ≤ K (finite-dimensional over k)
  let P : Submodule Λ K := Submodule.span Λ {x}
  have hPfg : Module.Finite Λ P := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
  have hPfin : FiniteDimensional k P := Module.Finite.trans Λ P
  have : Module.FinitePresentation Λ P := finitePresentation_of_finiteDimensional (k := k) P
  -- Since M ∈ limClosure U, M ≅ colimit D for a filtered diagram D in U
  rw [← hUeq] at hM
  obtain ⟨I, _, _, D, hD, ⟨e⟩⟩ := hM
  let φ : ModuleCat.of Λ P ⟶ colimit D := ModuleCat.ofHom (u.comp P.subtype) ≫ e.inv
  obtain ⟨i, ψ, hψ⟩ := exists_factor_of_finiteDimensional_colimit D hPfin φ
  let Q : ModuleCat.{u} Λ := D.obj i
  have hQfin : FiniteDimensional k Q := hUV.1 Q (hD i)
  have : Module.FinitePresentation Λ Q := finitePresentation_of_finiteDimensional (k := k) Q
  have hfac : ((colimit.ι D i ≫ e.hom).hom).comp ψ.hom = u.comp P.subtype := by
    have hcomp : ψ ≫ colimit.ι D i ≫ e.hom = ModuleCat.ofHom (u.comp P.subtype) := by
      rw [← Category.assoc, hψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg ModuleCat.Hom.hom hcomp
  obtain ⟨h₀, hh₀⟩ := hu.2 ψ.hom P.subtype ⟨(colimit.ι D i ≫ e.hom).hom, hfac⟩
  refine ⟨Q, hD i, ModuleCat.ofHom h₀, fun h0 ↦ hgx ?_⟩
  have hxP : x ∈ P := Submodule.subset_span rfl
  have h1 : h₀ (ψ.hom ⟨x, hxP⟩) = x := LinearMap.congr_fun hh₀ ⟨x, hxP⟩
  have h2 : (ModuleCat.ofHom h₀ ≫ g).hom (ψ.hom ⟨x, hxP⟩) = 0 := by rw [h0]; rfl
  change g.hom (h₀ (ψ.hom ⟨x, hxP⟩)) = 0 at h2
  rwa [h1] at h2

omit [FiniteDimensional k Λ] in
private lemma exists_finDim_gen_of_isClosedUnderProducts_limClosure
    {U V : ObjectProperty (ModuleCat.{u} Λ)} (hUV : IsFinDimTorsionPair k Λ U V)
    (hProd : ∀ J : Type u, (limClosure U).IsClosedUnderLimitsOfShape (Discrete J)) :
    ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧
      U = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ := by
  classical
  have hUiso := hUV.2.2.1
  obtain ⟨hUzero, hUquot, _, _⟩ := (isFinDimTorsionClass_iff_closed U hUV.1).mp ⟨V, hUV⟩
  let UMod := Σ (d : ℕ) (m : Module Λ (Fin d → k)),
    { _h : IsScalarTower k Λ (Fin d → k) // U (@ModuleCat.of Λ _ (Fin d → k) _ m) }
  let carrier (c : UMod) : ModuleCat.{u} Λ := @ModuleCat.of Λ _ (Fin c.1 → k) _ c.2.1
  let J : Type u := Σ c : UMod, carrier c
  let F : J → ModuleCat.{u} Λ := fun j ↦ carrier j.1
  have hProdLim : limClosure U (∏ᶜ F) :=
    (limClosure U).prop_limit (Discrete.functor F) fun j ↦ le_limClosure U _ j.as.1.2.2.2
  obtain ⟨I, _, _, D, hD, ⟨e⟩⟩ := (limClosure U).prop_of_iso (piIsoPi F) hProdLim
  let x₀ : ∀ j : J, F j := fun j ↦ j.2
  obtain ⟨i, y, hy⟩ := Concrete.colimit_exists_rep D (e.inv.hom x₀)
  let M : ModuleCat.{u} Λ := D.obj i
  refine ⟨M, hUV.1 M (hD i), le_antisymm ?_ ?_⟩
  · intro X hUX
    refine ⟨?_, hUV.1 X hUX⟩
    have hXfin : FiniteDimensional k X := hUV.1 X hUX
    let d := Module.finrank k X
    let bX := Module.finBasis k X
    let eX : X ≃ₗ[k] (Fin d → k) := bX.equivFun
    let mX : Module Λ (Fin d → k) :=
      { smul := fun a v ↦ eX (a • eX.symm v)
        one_smul := fun v ↦ by change eX ((1 : Λ) • eX.symm v) = v; simp
        mul_smul := fun a b v ↦ by
          change eX ((a * b) • eX.symm v) = eX (a • eX.symm (eX (b • eX.symm v)))
          simp [mul_smul]
        smul_zero := fun a ↦ by change eX (a • eX.symm 0) = 0; simp
        smul_add := fun a v w ↦ by
          change eX (a • eX.symm (v + w)) = eX (a • eX.symm v) + eX (a • eX.symm w)
          simp [smul_add]
        add_smul := fun a b v ↦ by
          change eX ((a + b) • eX.symm v) = eX (a • eX.symm v) + eX (b • eX.symm v)
          simp [add_smul]
        zero_smul := fun v ↦ by change eX ((0 : Λ) • eX.symm v) = 0; simp }
    have hTower : @IsScalarTower k Λ (Fin d → k) (Algebra.toSMul) mX.toSMul inferInstance :=
      ⟨fun r a v ↦ by
        change eX ((r • a) • eX.symm v) = r • eX (a • eX.symm v)
        rw [smul_assoc, map_smul]⟩
    let eMod : X ≅ @ModuleCat.of Λ _ (Fin d → k) _ mX :=
      (@LinearEquiv.toModuleIso Λ _ X (@ModuleCat.of Λ _ (Fin d → k) _ mX) _ _ _ _
        { toFun := eX, invFun := eX.symm, left_inv := eX.left_inv, right_inv := eX.right_inv,
          map_add' := eX.map_add,
          map_smul' := fun a x ↦ by
            change eX (a • x) = eX (a • eX.symm (eX x)); rw [eX.symm_apply_apply] })
    let c : UMod := ⟨d, mX, ⟨hTower, U.prop_of_iso eMod hUX⟩⟩
    let proj (r : Fin d) : M ⟶ X :=
      colimit.ι D i ≫ e.hom ≫ (piIsoPi F).inv ≫ Pi.π F (⟨c, eX (bX r)⟩ : J) ≫ eMod.inv
    let π : (⨁ fun _ : Fin d ↦ M) ⟶ X := biproduct.desc proj
    refine ⟨d, π, (ModuleCat.epi_iff_surjective π).mpr fun x ↦ ?_⟩
    rw [← bX.sum_repr x]
    refine Submodule.sum_mem (LinearMap.range π.hom) fun r _ ↦
      Submodule.smul_mem _ (algebraMap k Λ (bX.repr x r))
        ⟨biproduct.ι (fun _ : Fin d ↦ M) r y, ?_⟩
    have hb : π.hom ((biproduct.ι (fun _ : Fin d ↦ M) r).hom y) = (proj r).hom y :=
      ConcreteCategory.congr_hom (biproduct.ι_desc proj r) y
    rw [hb]
    have hy' : (colimit.ι D i ≫ e.hom).hom y = x₀ := by
      change e.hom.hom ((colimit.ι D i).hom y) = x₀
      rw [hy]; exact ConcreteCategory.congr_hom e.inv_hom_id x₀
    have hproj_eq : ((piIsoPi F).inv ≫ Pi.π F (⟨c, eX (bX r)⟩ : J)).hom x₀ = eX (bX r) := by
      rw [piIsoPi_inv_kernel_ι]; rfl
    change eMod.inv.hom
      (((piIsoPi F).inv ≫ Pi.π F (⟨c, eX (bX r)⟩ : J)).hom ((colimit.ι D i ≫ e.hom).hom y)) =
      bX r
    rw [hy', hproj_eq]; exact eX.symm_apply_apply (bX r)
  · rintro X ⟨⟨m, π, _⟩, _⟩
    have hbp : ∀ r : ℕ, U (⨁ fun _ : Fin r ↦ M) := fun r ↦ by
      induction r with
      | zero => exact U.prop_of_isZero (TauCeti.isZero_biproduct_of_isEmpty (fun _ : Fin 0 ↦ M))
      | succ r ih =>
        let e₁ : (⨁ fun _ : Fin (r + 1) ↦ M) ≅
            (⨁ fun _ : Fin r ↦ M) ⊞ (⨁ fun _ : Fin 1 ↦ M) :=
          (biproduct.whiskerEquiv finSumFinEquiv fun
            | .inl _ => Iso.refl M | .inr _ => Iso.refl M).symm ≪≫
            TauCeti.biproductSumIso (fun _ : Fin r ↦ M) (fun _ : Fin 1 ↦ M)
        let e₂ : (⨁ fun _ : Fin 1 ↦ M) ≅ M :=
          { hom := biproduct.π (fun _ : Fin 1 ↦ M) 0
            inv := biproduct.ι (fun _ : Fin 1 ↦ M) 0
            hom_inv_id := biproduct.hom_ext' _ _ fun a ↦ biproduct.hom_ext _ _ fun b ↦ by
              fin_cases a; fin_cases b; simp
            inv_hom_id := by simp }
        exact U.prop_of_iso e₁.symm (U.prop_biprod ih (U.prop_of_iso e₂.symm (hD i)))
    exact U.prop_of_epi π (hbp m)

private noncomputable def discreteProductIso {J : Type u} (F : Discrete J ⥤ ModuleCat.{u} Λ) :
    ModuleCat.of Λ (∀ j : J, (F.obj ⟨j⟩ : Type u)) ≅ limit F := by
  let P := ModuleCat.of Λ (∀ j : J, (F.obj ⟨j⟩ : Type u))
  let cone : Cone F :=
    { pt := P
      π :=
        { app := fun ⟨j⟩ ↦
            ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun i : J ↦ (F.obj ⟨i⟩ : Type u)) j)
          naturality := fun ⟨j₁⟩ ⟨j₂⟩ f ↦ by
            rcases Discrete.eq_of_hom f with rfl
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf; simp } }
  have hLim : IsLimit cone :=
    { lift := fun s ↦ ModuleCat.ofHom (LinearMap.pi fun j ↦ (s.π.app ⟨j⟩).hom)
      fac := fun _ _ ↦ by ext x; rfl
      uniq := fun _ _ hm ↦ by ext x j; exact ConcreteCategory.congr_hom (hm ⟨j⟩) x }
  exact IsLimit.conePointUniqueUpToIso hLim (limit.isLimit F)

omit [FiniteDimensional k Λ] in
private lemma isClosedUnderProducts_isGeneratedByObj_of_finiteDimensional
    (M : ModuleCat.{u} Λ) (hMfin : FiniteDimensional k M) (J : Type u) :
    (ObjectProperty.isGeneratedByObj M).IsClosedUnderLimitsOfShape (Discrete J) := by
  classical
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  let P := ModuleCat.of Λ (∀ j : J, (F.obj ⟨j⟩ : Type u))
  refine (ObjectProperty.isGeneratedByObj M).prop_of_iso (discreteProductIso F) ?_
  rw [ObjectProperty.isGeneratedByObj_iff_epi_evalSigmaDesc, ModuleCat.epi_iff_surjective]
  intro x
  let bM := Module.finBasis k M
  let n := Module.finrank k M
  have hCoord : ∀ j : J, ∃ ψ : Fin n → (M ⟶ F.obj ⟨j⟩),
      ∑ l : Fin n, (ψ l).hom (bM l) = x j := fun j ↦ by
    have : Epi (ObjectProperty.evalSigmaDesc M (F.obj ⟨j⟩)) :=
      (ObjectProperty.isGeneratedByObj_iff_epi_evalSigmaDesc M (F.obj ⟨j⟩)).mp (hF ⟨j⟩)
    obtain ⟨v, hv⟩ := ((ModuleCat.epi_iff_surjective _).mp
      (epi_comp (coprodIsoDirectSum (fun _ : (M ⟶ F.obj ⟨j⟩) ↦ M)).inv
        (ObjectProperty.evalSigmaDesc M (F.obj ⟨j⟩)))) (x j)
    have hsum : x j = ∑ f ∈ v.support, f.hom (v f) := by
      rw [← hv]
      have hvsum : v = ∑ f ∈ v.support, DirectSum.lof Λ (M ⟶ F.obj ⟨j⟩) (fun _ ↦ M) f (v f) :=
        (DFinsupp.sum_single (f := v)).symm
      conv_lhs => rw [hvsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hcomp : ofHom (DirectSum.lof Λ (M ⟶ F.obj ⟨j⟩) (fun _ ↦ M) f) ≫
          (coprodIsoDirectSum (fun _ : (M ⟶ F.obj ⟨j⟩) ↦ M)).inv ≫
          ObjectProperty.evalSigmaDesc M (F.obj ⟨j⟩) = f := by
        rw [← Category.assoc, lof_coprodIsoDirectSum_inv, ObjectProperty.ι_evalSigmaDesc]
      exact ConcreteCategory.congr_hom hcomp (v f)
    refine ⟨fun l ↦ ∑ f ∈ v.support, bM.repr (v f) l • f, ?_⟩
    rw [hsum]
    trans ∑ f ∈ v.support, ∑ l : Fin n, bM.repr (v f) l • f.hom (bM l)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ModuleCat.hom_sum]; simp only [LinearMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    · refine Finset.sum_congr rfl fun f _ ↦ ?_
      conv_rhs => rw [← bM.sum_repr (v f)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ (LinearMap.map_smul_of_tower f.hom _ _).symm
  choose ψ hψ using hCoord
  let Φ (l : Fin n) : M ⟶ P := ModuleCat.ofHom (LinearMap.pi fun j ↦ (ψ j l).hom)
  refine ⟨∑ l : Fin n, (Sigma.ι (fun _ : (M ⟶ P) ↦ M) (Φ l)).hom (bM l), ?_⟩
  change (ObjectProperty.evalSigmaDesc M P).hom
    (∑ l : Fin n, (Sigma.ι (fun _ : (M ⟶ P) ↦ M) (Φ l)).hom (bM l)) = x
  rw [map_sum]; funext j; rw [Finset.sum_apply]
  trans ∑ l : Fin n, (ψ j l).hom (bM l)
  · exact Finset.sum_congr rfl fun l _ ↦
      congrFun (ConcreteCategory.congr_hom (ObjectProperty.ι_evalSigmaDesc M P (Φ l)) (bM l)) j
  · exact hψ j

/-- **Product-closure characterization for `limClosure U`**: for any finite-dimensional torsion
class `U` in `mod(Λ)`, `limClosure U` is closed under `u`-small products if and only if
`U = isFinitelyGeneratedByObj M ⊓ finDimProp k Λ` for some finite-dimensional `Λ`-module `M`. -/
theorem isClosedUnderProducts_limClosure_iff {U : ObjectProperty (ModuleCat.{u} Λ)}
    (hU : IsFinDimTorsionClass k Λ U) :
    (∀ J : Type u, (limClosure U).IsClosedUnderLimitsOfShape (Discrete J)) ↔
      ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧
        U = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ := by
  obtain ⟨V, hUV⟩ := hU
  refine ⟨exists_finDim_gen_of_isClosedUnderProducts_limClosure hUV, ?_⟩
  rintro ⟨M, hMfin, rfl⟩
  have hT : IsDicksonTorsionClass (ObjectProperty.isGeneratedByObj M) :=
    (isFinDimTorsionClass_isFinitelyGeneratedByObj_iff_isDicksonTorsionClass M hMfin).mp ⟨V, hUV⟩
  rw [← isGeneratedByObj_eq_limClosure_isFinitelyGeneratedByObj M hMfin hT]
  exact isClosedUnderProducts_isGeneratedByObj_of_finiteDimensional M hMfin

end PureSubmodulesAndProducts

/-! ### 3. Sam Dean's Lemma -/

section SamDean

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

omit [FiniteDimensional k Λ] in
private lemma surj_relMap_of_hom_eq_zero {Y : ModuleCat.{u} Λ} (hYfin : FiniteDimensional k Y)
    {n m : ℕ} (s : Fin n → Module.Dual k Y)
    (t : Fin m → (Fin n → Λᵐᵒᵖ))
    (hs : ∀ ψ : Module.Dual k Y, ∃ c : Fin n → Λᵐᵒᵖ,
      (let _ := instModuleOpDual (k := k) (Λ := Λ) Y; ∑ l : Fin n, c l • s l) = ψ)
    (ht : ∀ c : Fin n → Λᵐᵒᵖ,
      (let _ := instModuleOpDual (k := k) (Λ := Λ) Y; ∑ l : Fin n, c l • s l) = 0 →
      ∃ d : Fin m → Λᵐᵒᵖ, c = ∑ r : Fin m, d r • t r)
    (X : ModuleCat.{u} Λ) (hX0 : ∀ f : X ⟶ Y, f = 0) :
    Function.Surjective
      ({ toFun := fun (u : Fin m → X) l ↦ ∑ r : Fin m, (t r l).unop • u r
         map_add' := fun _ _ ↦ by ext l; simp [smul_add, Finset.sum_add_distrib]
         map_smul' := fun c _ ↦ by ext l; simp [Finset.smul_sum, smul_comm (t _ l).unop c] } :
        (Fin m → X) →ₗ[k] (Fin n → X)) := by
  classical
  let _ : Module Λᵐᵒᵖ (Module.Dual k Y) := instModuleOpDual (k := k) (Λ := Λ) Y
  have _ : IsScalarTower k Λᵐᵒᵖ (Module.Dual k Y) :=
    ⟨fun c a ψ ↦ by
      ext y; change ψ ((c • a.unop) • y) = c * ψ (a.unop • y); rw [smul_assoc, map_smul]; rfl⟩
  let a (r : Fin m) (l : Fin n) : Λ := (t r l).unop
  let πZ : (Fin n → Λᵐᵒᵖ) →ₗ[Λᵐᵒᵖ] Module.Dual k Y :=
    { toFun := fun c ↦ ∑ l : Fin n, c l • s l
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  let TMap : (Fin m → X) →ₗ[k] (Fin n → X) :=
    { toFun := fun u l ↦ ∑ r : Fin m, a r l • u r
      map_add' := fun _ _ ↦ by ext l; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by ext l; simp [Finset.smul_sum, smul_comm (a _ l) c] }
  by_contra hnot
  have hne : LinearMap.range TMap ≠ ⊤ := fun htop ↦ hnot (LinearMap.range_eq_top.mp htop)
  obtain ⟨w, hw⟩ : ∃ w : Fin n → X, w ∉ LinearMap.range TMap := by
    by_contra! hall; exact hne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨Ψ, hΨ_range, hΨ_w⟩ :=
    LinearMap.exists_extend_of_notMem (0 : LinearMap.range TMap →ₗ[k] k) hw 1
  let ψ (l : Fin n) : Module.Dual k X :=
    { toFun := fun x ↦ Ψ (Pi.single l x)
      map_add' := fun _ _ ↦ by rw [Pi.single_add, map_add]
      map_smul' := fun _ _ ↦ by rw [Pi.single_smul, map_smul]; rfl }
  have hΨ_sum : ∀ v : Fin n → X, Ψ v = ∑ l : Fin n, ψ l (v l) := fun v ↦ by
    have hv : v = ∑ l : Fin n, Pi.single l (v l) := by ext l; simp
    conv_lhs => rw [hv]
    rw [map_sum]; rfl
  let _ : Module Λᵐᵒᵖ (Module.Dual k X) := instModuleOpDual (k := k) (Λ := Λ) X
  let Φ_free : (Fin n → Λᵐᵒᵖ) →ₗ[Λᵐᵒᵖ] Module.Dual k X :=
    { toFun := fun c ↦ ∑ l : Fin n, c l • ψ l
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hKer_le : LinearMap.ker πZ ≤ LinearMap.ker Φ_free := by
    have hgen : ∀ r : Fin m, t r ∈ LinearMap.ker Φ_free := fun r ↦ by
      rw [LinearMap.mem_ker]; ext x
      have hΦ : Φ_free (t r) x = ∑ l : Fin n, ψ l (a r l • x) := by
        simp only [Φ_free, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply]
        rfl
      rw [hΦ]
      have h1 : Ψ (TMap (Pi.single r x)) = 0 :=
        LinearMap.congr_fun hΨ_range ⟨_, ⟨Pi.single r x, rfl⟩⟩
      rw [hΨ_sum] at h1
      have h2 : ∀ l : Fin n, TMap (Pi.single r x) l = a r l • x := fun l ↦ by
        change ∑ r' : Fin m, a r' l • Pi.single r x r' = a r l • x
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      simpa [h2] using h1
    intro c hc
    obtain ⟨d, rfl⟩ := ht c hc
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ (d r) (hgen r)
  let eQ : ((Fin n → Λᵐᵒᵖ) ⧸ LinearMap.ker πZ) ≃ₗ[Λᵐᵒᵖ] Module.Dual k Y :=
    LinearMap.quotKerEquivOfSurjective πZ hs
  let ΦZ : Module.Dual k Y →ₗ[Λᵐᵒᵖ] Module.Dual k X :=
    ((LinearMap.ker πZ).liftQ Φ_free hKer_le).comp eQ.symm.toLinearMap
  let evY : Y ≃ₗ[k] Module.Dual k (Module.Dual k Y) := Module.evalEquiv k Y
  let evalΦ (x : X) : Module.Dual k (Module.Dual k Y) :=
    { toFun := fun α ↦ ΦZ α x
      map_add' := fun _ _ ↦ by rw [map_add]; rfl
      map_smul' := fun c α ↦ by
        rw [(algebraMap_smul Λᵐᵒᵖ c α).symm, map_smul]
        change ΦZ α ((algebraMap k Λᵐᵒᵖ c).unop • x) = c • ΦZ α x
        have hcu : (algebraMap k Λᵐᵒᵖ c).unop = algebraMap k Λ c := rfl
        rw [hcu, algebraMap_smul, map_smul] }
  let evalΦ_lin : X →ₗ[k] Module.Dual k (Module.Dual k Y) :=
    { toFun := evalΦ
      map_add' := fun x₁ x₂ ↦ by ext α; exact map_add (ΦZ α) x₁ x₂
      map_smul' := fun c x ↦ by ext α; exact map_smul (ΦZ α) c x }
  let fk : X →ₗ[k] Y := evY.symm.toLinearMap.comp evalΦ_lin
  have hfk_eval : ∀ (x : X) (α : Module.Dual k Y), evY (fk x) α = ΦZ α x := fun x α ↦
    LinearMap.congr_fun (evY.apply_symm_apply (evalΦ x)) α
  have hfsmul : ∀ (b : Λ) (x : X), fk (b • x) = b • fk x := fun b x ↦ by
    apply evY.injective; ext α; rw [hfk_eval (b • x) α]
    have h2 : evY (b • fk x) α = evY (fk x) (MulOpposite.op b • α) := rfl
    rw [h2, hfk_eval x (MulOpposite.op b • α), ΦZ.map_smul]; rfl
  have hf0 : (ModuleCat.ofHom { toFun := fk, map_add' := fk.map_add, map_smul' := hfsmul } :
      X ⟶ Y) = 0 := hX0 _
  have hΦZ0 : ∀ α : Module.Dual k Y, ΦZ α = 0 := fun α ↦ by
    ext x
    have hfx : fk x = 0 := ConcreteCategory.congr_hom hf0 x
    rw [(hfk_eval x α).symm, hfx, map_zero]; rfl
  have hψ0 : ∀ l : Fin n, ψ l = 0 := fun l ↦ by
    have h2 : πZ (Pi.single l 1) = s l := by simp [πZ]
    have hq : eQ.symm (s l) = Submodule.Quotient.mk (Pi.single l 1) :=
      eQ.injective (by rw [eQ.apply_symm_apply]; exact h2.symm)
    have h3 : ΦZ (s l) = Φ_free (Pi.single l 1) := by
      change (LinearMap.ker πZ).liftQ Φ_free hKer_le (eQ.symm (s l)) = Φ_free (Pi.single l 1)
      rw [hq]; rfl
    have h4 : Φ_free (Pi.single l 1) = ψ l := by simp [Φ_free]
    rw [← h4, ← h3, hΦZ0 (s l)]
  have hΨw0 : Ψ w = 0 := by
    rw [hΨ_sum]; exact Finset.sum_eq_zero fun l _ ↦ by rw [hψ0 l]; rfl
  exact one_ne_zero (hΨ_w.symm.trans hΨw0)

/-- **Sam Dean's Lemma**: over a finite-dimensional `k`-algebra `Λ`, for any class
`V ≤ finDimProp k Λ` of finite-dimensional left `Λ`-modules, the left Hom-orthogonal
`V.leftOrthogonal` is closed under arbitrary `u`-small products. -/
theorem isClosedUnderProducts_leftOrthogonal_of_le_finDim
    {V : ObjectProperty (ModuleCat.{u} Λ)} (hV : V ≤ finDimProp k Λ) (J : Type u) :
    V.leftOrthogonal.IsClosedUnderLimitsOfShape (Discrete J) := by
  classical
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  let P := ModuleCat.of Λ (∀ j : J, (F.obj ⟨j⟩ : Type u))
  refine V.leftOrthogonal.prop_of_iso (discreteProductIso F) ?_
  rw [ObjectProperty.leftOrthogonal_iff]
  intro Y φ hVY
  have hYfin : FiniteDimensional k Y := hV Y hVY
  let _ : Module Λᵐᵒᵖ (Module.Dual k Y) := instModuleOpDual (k := k) (Λ := Λ) Y
  have _ : IsScalarTower k Λᵐᵒᵖ (Module.Dual k Y) :=
    ⟨fun c a ψ ↦ by
      ext y; change ψ ((c • a.unop) • y) = c * ψ (a.unop • y); rw [smul_assoc, map_smul]; rfl⟩
  have _ : FiniteDimensional k Λᵐᵒᵖ :=
    (MulOpposite.opLinearEquiv k : Λ ≃ₗ[k] Λᵐᵒᵖ).finiteDimensional
  have _ : Module.Finite Λᵐᵒᵖ (Module.Dual k Y) :=
    Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ (Module.Dual k Y)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Λᵐᵒᵖ) (M := Module.Dual k Y)
  let πZ : (Fin n → Λᵐᵒᵖ) →ₗ[Λᵐᵒᵖ] Module.Dual k Y :=
    { toFun := fun v ↦ ∑ l : Fin n, v l • s l
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hπZ_surj : Function.Surjective πZ := fun ψ ↦ by
    have hmem : ψ ∈ Submodule.span Λᵐᵒᵖ (Set.range s) := hs.symm ▸ Submodule.mem_top
    rw [← Finsupp.range_linearCombination] at hmem
    obtain ⟨c, rfl⟩ := hmem
    exact ⟨fun l ↦ c l, by simp [πZ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]⟩
  have _ : FiniteDimensional k (LinearMap.ker πZ) :=
    FiniteDimensional.of_injective ((LinearMap.ker πZ).subtype.restrictScalars k)
      (LinearMap.ker πZ).injective_subtype
  have _ : Module.Finite Λᵐᵒᵖ (LinearMap.ker πZ) :=
    Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ (LinearMap.ker πZ)
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := Λᵐᵒᵖ) (M := LinearMap.ker πZ)
  have ht_gen : ∀ c : Fin n → Λᵐᵒᵖ, (∑ l : Fin n, c l • s l) = 0 →
      ∃ d : Fin m → Λᵐᵒᵖ, c = ∑ r : Fin m, d r • (t r).1 := fun c hc ↦ by
    have hmem : (⟨c, hc⟩ : LinearMap.ker πZ) ∈ Submodule.span Λᵐᵒᵖ (Set.range t) :=
      ht.symm ▸ Submodule.mem_top
    rw [← Finsupp.range_linearCombination] at hmem
    obtain ⟨d, hd⟩ := hmem
    exact ⟨fun r ↦ d r, by
      have := congrArg Subtype.val hd
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using this.symm⟩
  let a (r : Fin m) (l : Fin n) : Λ := ((t r).1 l).unop
  let TMap (X : ModuleCat.{u} Λ) : (Fin m → X) →ₗ[k] (Fin n → X) :=
    { toFun := fun u l ↦ ∑ r : Fin m, a r l • u r
      map_add' := fun _ _ ↦ by ext l; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by ext l; simp [Finset.smul_sum, smul_comm (a _ l) c] }
  have hT_surj_j : ∀ j : J, Function.Surjective (TMap (F.obj ⟨j⟩)) := fun j ↦
    surj_relMap_of_hom_eq_zero hYfin s (fun r ↦ (t r).1) hπZ_surj ht_gen
      (F.obj ⟨j⟩) fun f ↦ (V.leftOrthogonal_iff _).mp (hF ⟨j⟩) f hVY
  have hT_surj_P : Function.Surjective (TMap P) := fun v ↦ by
    choose u hu using fun j : J ↦ hT_surj_j j (fun l ↦ v l j)
    refine ⟨fun r j ↦ u j r, ?_⟩
    ext l j
    change (∑ r : Fin m, a r l • fun j' : J ↦ u j' r) j = v l j
    rw [Finset.sum_apply]; simpa [TMap] using congrFun (hu j) l
  ext x
  by_contra hφx
  have hne : φ.hom x ∉ (⊥ : Submodule k Y) := by simpa using hφx
  obtain ⟨α, _, hα⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule k Y) →ₗ[k] k) hne 1
  obtain ⟨c, hc⟩ := hπZ_surj α
  obtain ⟨u, hu⟩ := hT_surj_P (fun l ↦ (c l).unop • x)
  have hval : α (φ.hom x) = 0 := by
    rw [← hc]
    have hπZ_eval : πZ c (φ.hom x) = ∑ l : Fin n, s l ((c l).unop • φ.hom x) := by
      simp only [πZ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply]; rfl
    rw [hπZ_eval]
    have hstep1 : ∀ l : Fin n, s l ((c l).unop • φ.hom x) =
        ∑ r : Fin m, s l (a r l • φ.hom (u r)) := fun l ↦ by
      rw [← map_smul, ← congrFun hu l]
      change s l (φ.hom (∑ r : Fin m, a r l • u r)) = _
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul]
    simp_rw [hstep1]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have htr_app : (πZ (t r).1) (φ.hom (u r)) = 0 := by rw [(t r).2]; rfl
    have htr_expand : (πZ (t r).1) (φ.hom (u r)) = ∑ l : Fin n, s l (a r l • φ.hom (u r)) := by
      simp only [πZ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply]; rfl
    exact htr_expand.symm.trans htr_app
  exact one_ne_zero (hα.symm.trans hval)

end SamDean

/-! ### 4. Product Closure and Direct-Limit Equivalence for Finitely Generated Torsion Classes -/

section PropGenChar

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- **Characterization of `(Gen(M), M^⊥)`**: for a finite-dimensional `k`-algebra `Λ` and any
Dickson torsion pair `(T, F)` in `ModuleCat.{u} Λ`, the following are equivalent:
1. `T ⊓ finDimProp k Λ = isFinitelyGeneratedByObj M ⊓ finDimProp k Λ` for some finite-dimensional
   `Λ`-module `M`;
2. `T = isGeneratedByObj M` and `F = (singleton M).rightOrthogonal` for some finite-dimensional
   `Λ`-module `M`;
3. `T` is closed under `u`-small products and `F` is closed under direct limits. -/
theorem tfae_finDimGen_genByObj_closedUnderProducts_directLimits
    {T F : ObjectProperty (ModuleCat.{u} Λ)} (hTF : IsDicksonTorsionPair T F) :
    List.TFAE
      [∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧
         T ⊓ finDimProp k Λ = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ,
       ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧
         T = ObjectProperty.isGeneratedByObj M ∧
         F = (ObjectProperty.singleton M).rightOrthogonal,
       (∀ J : Type u, T.IsClosedUnderLimitsOfShape (Discrete J)) ∧
         IsClosedUnderDirectLimits F] := by
  have hFinUV : IsFinDimTorsionPair k Λ (T ⊓ finDimProp k Λ) (F ⊓ finDimProp k Λ) :=
    isFinDimTorsionPair_inf_of_isDicksonTorsionPair (k := k) hTF
  have hTT := hTF.isTorsionClass
  tfae_have 1 → 2 := by
    rintro ⟨M, hMfin, hUeq⟩
    have hUclass : IsFinDimTorsionClass k Λ
        (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :=
      hUeq ▸ ⟨F ⊓ finDimProp k Λ, hFinUV⟩
    have hGenClass : IsDicksonTorsionClass (ObjectProperty.isGeneratedByObj M) :=
      (isFinDimTorsionClass_isFinitelyGeneratedByObj_iff_isDicksonTorsionClass M hMfin).mp hUclass
    have hGenLim : ObjectProperty.isGeneratedByObj M =
        limClosure (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :=
      isGeneratedByObj_eq_limClosure_isFinitelyGeneratedByObj M hMfin hGenClass
    have hGenLeT : ObjectProperty.isGeneratedByObj M ≤ T := by
      rw [hGenLim, ← hUeq]
      exact limClosure_le_of_isClosedUnderDirectLimits inf_le_left
        (PaperLib.CategoryTheory.Abelian.IsDicksonTorsionClass.isClosedUnderDirectLimits
          hTF.isDicksonTorsionClass)
    have hTLeGen : T ≤ ObjectProperty.isGeneratedByObj M := by
      intro X hTX
      rw [hGenLim]
      let Ugen := ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ
      have hProd : ∀ J : Type u, (limClosure Ugen).IsClosedUnderLimitsOfShape (Discrete J) :=
        (isClosedUnderProducts_limClosure_iff hUclass).mpr ⟨M, hMfin, rfl⟩
      let Idx := {N : Submodule Λ X // FiniteDimensional k (X ⧸ N)}
      let Q : Idx → ModuleCat.{u} Λ := fun N ↦ ModuleCat.of Λ (X ⧸ N.1)
      have hQmem : ∀ N : Idx, limClosure Ugen (Q N) := fun N ↦ by
        apply le_limClosure
        change (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) (Q N)
        rw [← hUeq]
        have hEpi : Epi (ModuleCat.ofHom N.1.mkQ : X ⟶ Q N) :=
          (ModuleCat.epi_iff_surjective _).mpr N.1.mkQ_surjective
        exact ⟨T.prop_of_epi (ModuleCat.ofHom N.1.mkQ) hTX, N.2⟩
      have hProdQ : limClosure Ugen (∏ᶜ Q) :=
        (limClosure Ugen).prop_limit (Discrete.functor Q) fun j ↦ hQmem j.as
      have hPiQ : limClosure Ugen (ModuleCat.of Λ (∀ N : Idx, Q N)) :=
        (limClosure Ugen).prop_of_iso (piIsoPi Q) hProdQ
      exact limClosure_of_isPureMono hUclass (evalCofiniteQuotient k X)
        (isPureMono_evalCofiniteQuotient X) hPiQ
    have hTeq : T = ObjectProperty.isGeneratedByObj M := le_antisymm hTLeGen hGenLeT
    have hFeq : F = (ObjectProperty.singleton M).rightOrthogonal := by
      rw [← hTF.rightOrthogonal_eq, hTeq, rightOrthogonal_isGeneratedByObj]
    exact ⟨M, hMfin, hTeq, hFeq⟩
  tfae_have 2 → 3 := by
    rintro ⟨M, hMfin, hTeq, hFeq⟩
    have hUclass : IsFinDimTorsionClass k Λ
        (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :=
      (isFinDimTorsionClass_isFinitelyGeneratedByObj_iff_isDicksonTorsionClass M hMfin).mpr
        (hTeq ▸ hTF.isDicksonTorsionClass)
    have hGenLim : T = limClosure (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :=
      hTeq.trans (isGeneratedByObj_eq_limClosure_isFinitelyGeneratedByObj M hMfin
        (hTeq ▸ hTF.isDicksonTorsionClass))
    refine ⟨?_, ?_⟩
    · rw [hGenLim]
      exact (isClosedUnderProducts_limClosure_iff hUclass).mpr ⟨M, hMfin, rfl⟩
    · rw [hFeq]
      exact isClosedUnderDirectLimits_rightOrthogonal_of_le_finDim
        (ObjectProperty.singleton_le_iff.mpr hMfin)
  tfae_have 3 → 1 := by
    rintro ⟨hTprod, hFlim⟩
    obtain ⟨U, V, hUV, hTeq, _⟩ := (crawleyBoevey_mem_image_iff (k := k) hTF).mpr hFlim
    have hinf := (crawleyBoevey_inf_finDim hUV).1
    have hTprod' : ∀ J : Type u, (limClosure U).IsClosedUnderLimitsOfShape (Discrete J) :=
      hTeq ▸ hTprod
    obtain ⟨M, hMfin, hUeq⟩ := (isClosedUnderProducts_limClosure_iff ⟨V, hUV⟩).mp hTprod'
    exact ⟨M, hMfin, by rw [hTeq, hinf, hUeq]⟩
  tfae_finish

end PropGenChar

end PaperLib.ModuleCat

/-! ### 5. Torsion-Finiteness Conditions `(TF1)`–`(TF4)` -/

namespace PaperLib.Algebra

section TorsionFiniteRingDef

variable (Λ : Type u) [Ring Λ]

/-- Property `(TF4)`: there are only finitely many Dickson torsion classes in `ModuleCat.{u} Λ`. -/
@[expose] def SatisfiesTF4 : Prop :=
  Finite {T : ObjectProperty (ModuleCat.{u} Λ) // IsDicksonTorsionClass T}

/-- Definitional formula for `SatisfiesTF4`. -/
lemma satisfiesTF4_def :
    SatisfiesTF4 Λ =
      Finite {T : ObjectProperty (ModuleCat.{u} Λ) // IsDicksonTorsionClass T} := rfl

/-- Characterization of `SatisfiesTF4`. -/
@[simp, grind =]
theorem satisfiesTF4_iff :
    SatisfiesTF4 Λ ↔
      Finite {T : ObjectProperty (ModuleCat.{u} Λ) // IsDicksonTorsionClass T} := Iff.rfl

end TorsionFiniteRingDef

section TorsionFiniteDefs

variable (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ]

/-- Property `(TF1)`: every Dickson torsion pair `(T, F)` in `ModuleCat.{u} Λ` is of the form
`(limClosure U, limClosure V)` for a finite-dimensional torsion pair `(U, V)` in `mod(Λ)`. -/
@[expose] def SatisfiesTF1 : Prop :=
  ∀ T F : ObjectProperty (ModuleCat.{u} Λ), IsDicksonTorsionPair T F →
    ∃ U V, ModuleCat.IsFinDimTorsionPair k Λ U V ∧
      T = ModuleCat.limClosure U ∧ F = ModuleCat.limClosure V

/-- Definitional formula for `SatisfiesTF1`. -/
lemma satisfiesTF1_def :
    SatisfiesTF1 k Λ =
      (∀ T F : ObjectProperty (ModuleCat.{u} Λ), IsDicksonTorsionPair T F →
        ∃ U V, ModuleCat.IsFinDimTorsionPair k Λ U V ∧
          T = ModuleCat.limClosure U ∧ F = ModuleCat.limClosure V) := rfl

/-- Characterization of `SatisfiesTF1`. -/
@[grind =]
theorem satisfiesTF1_iff :
    SatisfiesTF1 k Λ ↔
      ∀ T F : ObjectProperty (ModuleCat.{u} Λ), IsDicksonTorsionPair T F →
        ∃ U V, ModuleCat.IsFinDimTorsionPair k Λ U V ∧
          T = ModuleCat.limClosure U ∧ F = ModuleCat.limClosure V := Iff.rfl

/-- Property `(TF2)`: every Dickson torsion class `T` in `ModuleCat.{u} Λ` is of the form
`isGeneratedByObj M` for some finite-dimensional left `Λ`-module `M`. -/
@[expose] def SatisfiesTF2 : Prop :=
  ∀ T : ObjectProperty (ModuleCat.{u} Λ), IsDicksonTorsionClass T →
    ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧ T = ObjectProperty.isGeneratedByObj M

/-- Definitional formula for `SatisfiesTF2`. -/
lemma satisfiesTF2_def :
    SatisfiesTF2 k Λ =
      (∀ T : ObjectProperty (ModuleCat.{u} Λ), IsDicksonTorsionClass T →
        ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧ T = ObjectProperty.isGeneratedByObj M) :=
  rfl

/-- Characterization of `SatisfiesTF2`. -/
@[grind =]
theorem satisfiesTF2_iff :
    SatisfiesTF2 k Λ ↔
      ∀ T : ObjectProperty (ModuleCat.{u} Λ), IsDicksonTorsionClass T →
        ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧ T = ObjectProperty.isGeneratedByObj M :=
  Iff.rfl

/-- Property `(TF3)`: there are only finitely many finite-dimensional torsion classes in `mod(Λ)`.
-/
@[expose] def SatisfiesTF3 : Prop :=
  Finite {U : ObjectProperty (ModuleCat.{u} Λ) // ModuleCat.IsFinDimTorsionClass k Λ U}

/-- Definitional formula for `SatisfiesTF3`. -/
lemma satisfiesTF3_def :
    SatisfiesTF3 k Λ =
      Finite {U : ObjectProperty (ModuleCat.{u} Λ) // ModuleCat.IsFinDimTorsionClass k Λ U} := rfl

/-- Characterization of `SatisfiesTF3`. -/
@[simp, grind =]
theorem satisfiesTF3_iff :
    SatisfiesTF3 k Λ ↔
      Finite {U : ObjectProperty (ModuleCat.{u} Λ) // ModuleCat.IsFinDimTorsionClass k Λ U} :=
  Iff.rfl

end TorsionFiniteDefs

section TorsionFiniteEquivalences

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- Unconditional equivalence `(TF1) ↔ (TF2)` for any finite-dimensional `k`-algebra `Λ`. -/
theorem satisfiesTF1_iff_satisfiesTF2 : SatisfiesTF1 k Λ ↔ SatisfiesTF2 k Λ := by
  constructor
  · intro h1 T ⟨F, hTF⟩
    obtain ⟨U, V, hUV, hTeq, hFeq⟩ := h1 T F hTF
    -- Show T = V.leftOrthogonal
    have hVleft_pair : IsDicksonTorsionPair V.leftOrthogonal V.leftOrthogonal.rightOrthogonal := by
      have hTT : TorsionTheory V.leftOrthogonal V.leftOrthogonal.rightOrthogonal :=
        ⟨ObjectProperty.leftOrthogonal_rightOrthogonal_leftOrthogonal V, rfl⟩
      exact (isDicksonTorsionPair_iff_torsionTheory_of_wellPowered.{u} V.leftOrthogonal).mpr hTT
    have hUle : U ≤ V.leftOrthogonal :=
      (hUV.leftOrthogonal_inf_finDim ▸ inf_le_left)
    have hTle : T ≤ V.leftOrthogonal := by
      rw [hTeq]
      exact ModuleCat.limClosure_le_of_isClosedUnderDirectLimits hUle
        (PaperLib.CategoryTheory.Abelian.IsDicksonTorsionClass.isClosedUnderDirectLimits
          hVleft_pair.isDicksonTorsionClass)
    have hVle : V ≤ V.leftOrthogonal.rightOrthogonal := V.le_rightOrthogonal_leftOrthogonal
    -- Use TF1 on (V.leftOrthogonal, V.leftOrthogonal.rightOrthogonal) to get direct-limit closure!
    obtain ⟨U', V', hU'V', _, hF'eq⟩ := h1 V.leftOrthogonal V.leftOrthogonal.rightOrthogonal
      hVleft_pair
    have hF'lim : ModuleCat.IsClosedUnderDirectLimits V.leftOrthogonal.rightOrthogonal := by
      rw [hF'eq, (ModuleCat.crawleyBoevey_limClosure_eq hU'V').2.2]
      exact ModuleCat.isClosedUnderDirectLimits_rightOrthogonal_of_le_finDim hU'V'.1
    have hFle : F ≤ V.leftOrthogonal.rightOrthogonal := by
      rw [hFeq]
      exact ModuleCat.limClosure_le_of_isClosedUnderDirectLimits hVle hF'lim
    have hVleft_le_T : V.leftOrthogonal ≤ T := by
      calc V.leftOrthogonal
          = V.leftOrthogonal.rightOrthogonal.leftOrthogonal :=
            (ObjectProperty.leftOrthogonal_rightOrthogonal_leftOrthogonal V).symm
        _ ≤ F.leftOrthogonal := ObjectProperty.antitone_leftOrthogonal hFle
        _ = T := hTF.leftOrthogonal_eq
    have hTV : T = V.leftOrthogonal := le_antisymm hTle hVleft_le_T
    have hTprod : ∀ J : Type u, T.IsClosedUnderLimitsOfShape (Discrete J) := by
      rw [hTV]
      exact ModuleCat.isClosedUnderProducts_leftOrthogonal_of_le_finDim hUV.2.1
    have hFlim : ModuleCat.IsClosedUnderDirectLimits F :=
      (ModuleCat.crawleyBoevey_mem_image_iff (k := k) hTF).mp ⟨U, V, hUV, hTeq, hFeq⟩
    have hTfae :=
      (ModuleCat.tfae_finDimGen_genByObj_closedUnderProducts_directLimits (k := k) hTF).out 3 2
    obtain ⟨M, hMfin, hTeq', _⟩ := hTfae.mp ⟨hTprod, hFlim⟩
    exact ⟨M, hMfin, hTeq'⟩
  · intro h2 T F hTF
    obtain ⟨M, hMfin, hTeq⟩ := h2 T hTF.isDicksonTorsionClass
    have hFeq : F = (ObjectProperty.singleton M).rightOrthogonal := by
      rw [← hTF.rightOrthogonal_eq, hTeq, ModuleCat.rightOrthogonal_isGeneratedByObj]
    have hTfae :=
      (ModuleCat.tfae_finDimGen_genByObj_closedUnderProducts_directLimits (k := k) hTF).out 2 3
    have hFlim : ModuleCat.IsClosedUnderDirectLimits F :=
      (hTfae.mp ⟨M, hMfin, hTeq, hFeq⟩).2
    exact (ModuleCat.crawleyBoevey_mem_image_iff (k := k) hTF).mpr hFlim

/-- Unconditional equivalence between `(TF2)` and the condition that every finite-dimensional
torsion class in `mod(Λ)` is of the form `gen(M)` for finite-dimensional `M`. -/
theorem satisfiesTF2_iff_forall_isFinDimTorsionClass_eq_gen :
    SatisfiesTF2 k Λ ↔
      ∀ U : ObjectProperty (ModuleCat.{u} Λ), ModuleCat.IsFinDimTorsionClass k Λ U →
        ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧
          U = ObjectProperty.isFinitelyGeneratedByObj M ⊓ ModuleCat.finDimProp k Λ := by
  constructor
  · intro h2 U ⟨V, hUV⟩
    have hCB := ModuleCat.crawleyBoevey_isDicksonTorsionPair hUV
    obtain ⟨M, hMfin, hTeq⟩ := h2 (ModuleCat.limClosure U) hCB.isDicksonTorsionClass
    refine ⟨M, hMfin, ?_⟩
    rw [← (ModuleCat.crawleyBoevey_inf_finDim hUV).1, hTeq,
      ModuleCat.isGeneratedByObj_inf_finDim_eq_isFinitelyGeneratedByObj_inf_finDim (k := k) M]
  · intro hgen T ⟨F, hTF⟩
    have hFin := ModuleCat.isFinDimTorsionPair_inf_of_isDicksonTorsionPair (k := k) hTF
    obtain ⟨M, hMfin, hUeq⟩ := hgen (T ⊓ ModuleCat.finDimProp k Λ) ⟨_, hFin⟩
    have hTfae :=
      (ModuleCat.tfae_finDimGen_genByObj_closedUnderProducts_directLimits (k := k) hTF).out 1 2
    obtain ⟨M', hM'fin, hTeq, _⟩ := hTfae.mp ⟨M, hMfin, hUeq⟩
    exact ⟨M', hM'fin, hTeq⟩

/-- Unconditional equivalence `(TF2) ↔ (TF3)` for any finite-dimensional `k`-algebra `Λ`, obtained
by combining `satisfiesTF2_iff_forall_isFinDimTorsionClass_eq_gen` with Demonet–Iyama–Jasso's
theorem (`PaperLib.ModuleCat.finite_isFinDimTorsionClass_iff_forall_eq_fac`). -/
theorem satisfiesTF2_iff_satisfiesTF3 : SatisfiesTF2 k Λ ↔ SatisfiesTF3 k Λ :=
  satisfiesTF2_iff_forall_isFinDimTorsionClass_eq_gen.trans
    (ModuleCat.finite_isFinDimTorsionClass_iff_forall_eq_fac (k := k) (Λ := Λ)).symm

/-- Unconditional implication `(TF4) → (TF3)`. -/
theorem SatisfiesTF4.satisfiesTF3 (h4 : SatisfiesTF4 Λ) : SatisfiesTF3 k Λ := by
  rw [satisfiesTF4_iff] at h4
  rw [satisfiesTF3_iff]
  let f : {U : ObjectProperty (ModuleCat.{u} Λ) // ModuleCat.IsFinDimTorsionClass k Λ U} →
      {T : ObjectProperty (ModuleCat.{u} Λ) // IsDicksonTorsionClass T} :=
    fun U ↦ ⟨ModuleCat.limClosure U.1,
      let ⟨V, hUV⟩ := U.2
      (ModuleCat.crawleyBoevey_isDicksonTorsionPair hUV).isDicksonTorsionClass⟩
  refine Finite.of_injective f fun U₁ U₂ h ↦ Subtype.ext ?_
  have h1 : ModuleCat.limClosure U₁.1 = ModuleCat.limClosure U₂.1 := congrArg Subtype.val h
  obtain ⟨V₁, hUV₁⟩ := U₁.2
  obtain ⟨V₂, hUV₂⟩ := U₂.2
  rw [← (ModuleCat.crawleyBoevey_inf_finDim hUV₁).1,
    ← (ModuleCat.crawleyBoevey_inf_finDim hUV₂).1, h1]

/-- Unconditional implication `(TF2) ∧ (TF3) → (TF4)`. -/
theorem satisfiesTF4_of_satisfiesTF2_of_satisfiesTF3 (h2 : SatisfiesTF2 k Λ)
    (h3 : SatisfiesTF3 k Λ) : SatisfiesTF4 Λ := by
  rw [satisfiesTF3_iff] at h3
  rw [satisfiesTF4_iff]
  have h1 : SatisfiesTF1 k Λ := satisfiesTF1_iff_satisfiesTF2.mpr h2
  let g : {T : ObjectProperty (ModuleCat.{u} Λ) // IsDicksonTorsionClass T} →
      {U : ObjectProperty (ModuleCat.{u} Λ) // ModuleCat.IsFinDimTorsionClass k Λ U} :=
    fun T ↦ ⟨T.1 ⊓ ModuleCat.finDimProp k Λ,
      let ⟨F, hTF⟩ := T.2
      ⟨F ⊓ ModuleCat.finDimProp k Λ,
        ModuleCat.isFinDimTorsionPair_inf_of_isDicksonTorsionPair (k := k) hTF⟩⟩
  refine Finite.of_injective g fun T₁ T₂ h ↦ Subtype.ext ?_
  have hinf : T₁.1 ⊓ ModuleCat.finDimProp k Λ = T₂.1 ⊓ ModuleCat.finDimProp k Λ :=
    congrArg Subtype.val h
  obtain ⟨F₁, hTF₁⟩ := T₁.2
  obtain ⟨F₂, hTF₂⟩ := T₂.2
  obtain ⟨U₁, V₁, hUV₁, hT₁, _⟩ := h1 T₁.1 F₁ hTF₁
  obtain ⟨U₂, V₂, hUV₂, hT₂, _⟩ := h1 T₂.1 F₂ hTF₂
  have hUeq : U₁ = U₂ := by
    rw [← (ModuleCat.crawleyBoevey_inf_finDim hUV₁).1,
      ← (ModuleCat.crawleyBoevey_inf_finDim hUV₂).1, ← hT₁, ← hT₂, hinf]
  rw [hT₁, hT₂, hUeq]

end TorsionFiniteEquivalences

/-- **Unconditional equivalence of `(TF1)`–`(TF4)`** (Demonet–Iyama–Jasso /
Angeleri Hügel–Marks–Vitória): for any finite-dimensional `k`-algebra `Λ`, the four
torsion-finiteness conditions
- `(TF1)` `Algebra.SatisfiesTF1 k Λ` (every Dickson torsion pair in `Mod(Λ)` is of the form
  `(limClosure U, limClosure V)` for a finite-dimensional torsion pair `(U, V)`),
- `(TF2)` `Algebra.SatisfiesTF2 k Λ` (every Dickson torsion class in `Mod(Λ)` is of the form
  `Gen(M)` for a finite-dimensional module `M`),
- `(TF3)` `Algebra.SatisfiesTF3 k Λ` (finitely many finite-dimensional torsion classes in `mod(Λ)`),
- `(TF4)` `Algebra.SatisfiesTF4 Λ` (finitely many Dickson torsion classes in `Mod(Λ)`)
are pairwise equivalent. -/
theorem tfae_tf (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ] :
    List.TFAE [SatisfiesTF1 k Λ, SatisfiesTF2 k Λ, SatisfiesTF3 k Λ, SatisfiesTF4 Λ] := by
  tfae_have 1 ↔ 2 := satisfiesTF1_iff_satisfiesTF2
  tfae_have 2 ↔ 3 := satisfiesTF2_iff_satisfiesTF3
  tfae_have 4 → 3 := SatisfiesTF4.satisfiesTF3 (k := k)
  tfae_have 2 → 4 := fun h2 ↦
    satisfiesTF4_of_satisfiesTF2_of_satisfiesTF3 h2 (satisfiesTF2_iff_satisfiesTF3.mp h2)
  tfae_finish

/-! ### 6. Unconditional Base Case: Any Field `Λ = k` -/

section FieldBaseCase

variable (k : Type u) [Field k]

private lemma isGeneratedByObj_self_eq_top :
    ObjectProperty.isGeneratedByObj (ModuleCat.of k k) =
      (⊤ : ObjectProperty (ModuleCat.{u} k)) := by
  refine le_antisymm le_top fun X _ ↦ ?_
  intro Y g hg
  have hex : ∃ x : X, g.hom x ≠ 0 := by
    by_contra! hall
    exact hg (by ext x; exact hall x)
  obtain ⟨x, hgx⟩ := hex
  let f : ModuleCat.of k k ⟶ X :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  refine ⟨f, fun h0 ↦ hgx ?_⟩
  have h1 : (f ≫ g).hom 1 = 0 := by rw [h0]; rfl
  simpa [f] using h1

private lemma isDicksonTorsionClass_eq_isZero_or_top_field
    {T : ObjectProperty (ModuleCat.{u} k)} (hT : IsDicksonTorsionClass T) :
    T = IsZero ∨ T = ⊤ := by
  obtain ⟨F, hTF⟩ := hT
  have := hTF.isTorsionClass
  by_cases hk : T (ModuleCat.of k k)
  · right
    refine le_antisymm le_top fun X _ ↦ ?_
    have hEpi : Epi (ObjectProperty.evalSigmaDesc (ModuleCat.of k k) X) :=
      (ObjectProperty.isGeneratedByObj_iff_epi_evalSigmaDesc (ModuleCat.of k k) X).mp
        (isGeneratedByObj_self_eq_top k ▸ trivial)
    have hCop : T (∐ fun _ : (ModuleCat.of k k ⟶ X) ↦ ModuleCat.of k k) :=
      T.prop_colimit (Discrete.functor fun _ : (ModuleCat.of k k ⟶ X) ↦ ModuleCat.of k k)
        fun _ ↦ hk
    exact T.prop_of_epi (ObjectProperty.evalSigmaDesc (ModuleCat.of k k) X) hCop
  · left
    ext X
    refine ⟨fun hTX ↦ ?_, fun hX0 ↦ T.prop_of_isZero hX0⟩
    rw [ModuleCat.isZero_iff_subsingleton, subsingleton_iff_forall_eq 0]
    intro x
    by_contra hx0
    have hne : x ∉ (⊥ : Submodule k X) := by simpa using hx0
    obtain ⟨φ, _, hφx⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule k X) →ₗ[k] k) hne 1
    let p : X ⟶ ModuleCat.of k k := ModuleCat.ofHom φ
    have hp : Epi p := (ModuleCat.epi_iff_surjective p).mpr fun c ↦
      ⟨c • x, by change φ (c • x) = c; rw [map_smul, hφx, smul_eq_mul, mul_one]⟩
    exact hk (T.prop_of_epi p hTX)

private lemma isFinDimTorsionClass_eq_isZero_or_finDim_field
    {U : ObjectProperty (ModuleCat.{u} k)} (hU : ModuleCat.IsFinDimTorsionClass k k U) :
    U = IsZero ∨ U = ModuleCat.finDimProp k k := by
  obtain ⟨V, hUV⟩ := hU
  have hCB := ModuleCat.crawleyBoevey_isDicksonTorsionPair hUV
  have hinf := (ModuleCat.crawleyBoevey_inf_finDim hUV).1
  rcases isDicksonTorsionClass_eq_isZero_or_top_field k hCB.isDicksonTorsionClass with h0 | htop
  · left
    rw [← hinf, h0]
    ext X
    simp only [ObjectProperty.prop_inf_iff, ModuleCat.finDimProp_iff, and_iff_left_iff_imp]
    intro hX
    have := ModuleCat.isZero_iff_subsingleton.mp hX
    infer_instance
  · right
    rw [← hinf, htop, top_inf_eq]

/-- Any field `k` viewed as a `k`-algebra satisfies `(TF2)`. -/
theorem satisfiesTF2_self : SatisfiesTF2 k k := by
  intro T hT
  rcases isDicksonTorsionClass_eq_isZero_or_top_field k hT with rfl | rfl
  · have hzeroFin : FiniteDimensional k (0 : ModuleCat.{u} k) := by
      have : Subsingleton (0 : ModuleCat.{u} k) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      infer_instance
    refine ⟨0, hzeroFin, ?_⟩
    ext X
    simp only [ObjectProperty.isGeneratedByObj_iff]
    constructor
    · intro hX Y g hg
      exact (hg (hX.eq_of_src g 0)).elim
    · intro hX
      rw [IsZero.iff_id_eq_zero]
      by_contra h1
      obtain ⟨f, hf⟩ := hX (𝟙 X) h1
      exact hf (by rw [(isZero_zero _).eq_of_src f 0, zero_comp])
  · exact ⟨ModuleCat.of k k, inferInstance, (isGeneratedByObj_self_eq_top k).symm⟩

/-- Any field `k` viewed as a `k`-algebra satisfies `(TF1)`. -/
theorem satisfiesTF1_self : SatisfiesTF1 k k :=
  satisfiesTF1_iff_satisfiesTF2.mpr (satisfiesTF2_self k)

/-- Any field `k` viewed as a `k`-algebra satisfies `(TF3)`. -/
theorem satisfiesTF3_self : SatisfiesTF3 k k := by
  classical
  rw [satisfiesTF3_iff]
  refine Finite.of_injective
    (fun U : {U : ObjectProperty (ModuleCat.{u} k) // ModuleCat.IsFinDimTorsionClass k k U} ↦
      decide (U.1 = ModuleCat.finDimProp k k)) ?_
  intro U₁ U₂ h
  apply Subtype.ext
  have hne : (IsZero (C := ModuleCat.{u} k)) ≠ ModuleCat.finDimProp k k := fun heq ↦ by
    have hk0 : IsZero (ModuleCat.of k k) := heq.symm ▸ (inferInstance : FiniteDimensional k k)
    exact not_subsingleton k (ModuleCat.isZero_iff_subsingleton.mp hk0)
  rcases isFinDimTorsionClass_eq_isZero_or_finDim_field k U₁.2 with h₁ | h₁ <;>
    rcases isFinDimTorsionClass_eq_isZero_or_finDim_field k U₂.2 with h₂ | h₂ <;>
    simp [h₁, h₂, hne] at h ⊢

/-- Any field `k` viewed as a `k`-algebra satisfies `(TF4)`. -/
theorem satisfiesTF4_self : SatisfiesTF4 k :=
  satisfiesTF4_of_satisfiesTF2_of_satisfiesTF3 (satisfiesTF2_self k) (satisfiesTF3_self k)

/-- Unconditional four-way equivalence of `(TF1)`–`(TF4)` for any field `k`. -/
theorem tfae_tf_self :
    List.TFAE [SatisfiesTF1 k k, SatisfiesTF2 k k, SatisfiesTF3 k k, SatisfiesTF4 k] :=
  tfae_tf k k

end FieldBaseCase

/-! ### 7. Negative Witnesses -/

section NegativeWitnesses

open Polynomial

private noncomputable def evalRatMod (a : ℚ) : ModuleCat.{0} ℚ[X] :=
  @ModuleCat.of ℚ[X] _ ℚ _
    { smul := fun p x ↦ p.eval a * x
      one_smul := fun x ↦ by change (1 : ℚ[X]).eval a * x = x; rw [Polynomial.eval_one, one_mul]
      mul_smul := fun p q x ↦ by
        change (p * q).eval a * x = p.eval a * (q.eval a * x)
        rw [Polynomial.eval_mul, mul_assoc]
      smul_zero := fun p ↦ by change p.eval a * 0 = 0; exact mul_zero _
      smul_add := fun p x y ↦ by
        change p.eval a * (x + y) = p.eval a * x + p.eval a * y; exact mul_add ..
      add_smul := fun p q x ↦ by
        change (p + q).eval a * x = p.eval a * x + q.eval a * x
        rw [Polynomial.eval_add, add_mul]
      zero_smul := fun x ↦ by
        change (0 : ℚ[X]).eval a * x = 0; rw [Polynomial.eval_zero, zero_mul] }

private lemma evalRatMod_finDim (a : ℚ) : FiniteDimensional ℚ (evalRatMod a) := by
  let _ : Module ℚ (evalRatMod a) := Module.restrictScalars ℚ ℚ[X] (evalRatMod a)
  let toRat : evalRatMod a →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        change (Polynomial.C c).eval a * (show ℚ from x) = c * (show ℚ from x)
        rw [Polynomial.eval_C] }
  exact FiniteDimensional.of_injective toRat Function.injective_id

private lemma evalRatMod_hom_eq_zero_of_ne {a b : ℚ} (hab : a ≠ b)
    (f : evalRatMod a ⟶ evalRatMod b) : f = 0 := by
  ext x
  let qx : ℚ := x
  let qfx : ℚ := f.hom x
  have hX : b * qfx = (show ℚ from f.hom (show evalRatMod a from a * qx)) := by
    have h := f.hom.map_smul (Polynomial.X : ℚ[X]) x
    change (show ℚ from f.hom (show evalRatMod a from (Polynomial.X : ℚ[X]).eval a * qx)) =
      (Polynomial.X : ℚ[X]).eval b * qfx at h
    simpa [Polynomial.eval_X] using h.symm
  have hC : a * qfx = (show ℚ from f.hom (show evalRatMod a from a * qx)) := by
    have h := f.hom.map_smul (Polynomial.C a) x
    change (show ℚ from f.hom (show evalRatMod a from (Polynomial.C a).eval a * qx)) =
      (Polynomial.C a).eval b * qfx at h
    simpa [Polynomial.eval_C] using h.symm
  have h0 : (b - a) * qfx = 0 := by linarith
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hab.symm)

private lemma evalRatMod_mem_leftOrthogonal_iff (a b : ℚ) :
    (ObjectProperty.singleton (evalRatMod a)).rightOrthogonal.leftOrthogonal (evalRatMod b) ↔
      b = a := by
  constructor
  · intro hb
    by_contra hba
    have hmem : (ObjectProperty.singleton (evalRatMod a)).rightOrthogonal (evalRatMod b) := by
      rw [ObjectProperty.rightOrthogonal_iff]
      intro Z f hZ
      rw [ObjectProperty.singleton_iff] at hZ; subst hZ
      exact evalRatMod_hom_eq_zero_of_ne (Ne.symm hba) f
    have h1 : (𝟙 (evalRatMod b)) = 0 :=
      (ObjectProperty.leftOrthogonal_iff _ _).mp hb (𝟙 (evalRatMod b)) hmem
    have h10 : (1 : ℚ) = 0 := ConcreteCategory.congr_hom h1 (show evalRatMod b from (1 : ℚ))
    exact one_ne_zero h10
  · rintro rfl
    exact ObjectProperty.le_leftOrthogonal_rightOrthogonal _ _
      ((ObjectProperty.singleton_iff _ _).mpr rfl)

private lemma hom_finDim_to_polynomial_rat_eq_zero {M : ModuleCat.{0} ℚ[X]}
    (hMfin : FiniteDimensional ℚ M) (f : M ⟶ ModuleCat.of ℚ[X] ℚ[X]) : f = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  by_contra hfx
  let r := Module.finrank ℚ M + 1
  have hlin : LinearIndependent ℚ (fun i : Fin r ↦ f.hom ((Polynomial.X : ℚ[X]) ^ i.1 • x)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpoly : (∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ j.1) * f.hom x = 0 := by
      calc (∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ j.1) * f.hom x
          = ∑ j : Fin r, (Polynomial.C (c j) * Polynomial.X ^ j.1) * f.hom x := Finset.sum_mul ..
        _ = ∑ j : Fin r, c j • f.hom ((Polynomial.X : ℚ[X]) ^ j.1 • x) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [f.hom.map_smul, Polynomial.smul_eq_C_mul, smul_eq_mul, mul_assoc]
        _ = 0 := hc
    have hsum0 : (∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ j.1) = 0 :=
      (mul_eq_zero.mp hpoly).resolve_right hfx
    have hcoeff : (Polynomial.lcoeff ℚ i.1) (∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ j.1)
        = 0 := by rw [hsum0, map_zero]
    rw [map_sum] at hcoeff
    simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ← Fin.ext_iff] using hcoeff
  have hle : Fintype.card (Fin r) ≤ Module.finrank ℚ M :=
    (LinearIndependent.of_comp (f.hom.restrictScalars ℚ) hlin).fintype_card_le_finrank
  simp only [Fintype.card_fin, r] at hle; omega

/-- Over `ℚ[X]`, there are infinitely many Dickson torsion classes, refuting `SatisfiesTF4 ℚ[X]`.
-/
theorem not_satisfiesTF4_polynomial_rat : ¬ SatisfiesTF4 ℚ[X] := by
  rw [satisfiesTF4_iff]
  intro hFin
  let Φ : ℚ → {T : ObjectProperty (ModuleCat.{0} ℚ[X]) // IsDicksonTorsionClass T} :=
    fun a ↦ ⟨(ObjectProperty.singleton (evalRatMod a)).rightOrthogonal.leftOrthogonal,
      (ModuleCat.isDicksonTorsionPair_leftOrthogonal_rightOrthogonalObj
        (evalRatMod a)).isDicksonTorsionClass⟩
  have hInj : Function.Injective Φ := fun a b hab ↦ by
    have hEq : (ObjectProperty.singleton (evalRatMod a)).rightOrthogonal.leftOrthogonal =
        (ObjectProperty.singleton (evalRatMod b)).rightOrthogonal.leftOrthogonal :=
      congrArg Subtype.val hab
    have ha := (evalRatMod_mem_leftOrthogonal_iff a a).mpr rfl
    exact (evalRatMod_mem_leftOrthogonal_iff b a).mp (hEq ▸ ha)
  have _ : Finite ℚ := Finite.of_injective Φ hInj
  exact _root_.not_finite ℚ

/-- Over `ℚ[X]`, there are infinitely many finite-dimensional torsion classes, refuting
`SatisfiesTF3 ℚ ℚ[X]`. -/
theorem not_satisfiesTF3_polynomial_rat : ¬ SatisfiesTF3 ℚ ℚ[X] := by
  rw [satisfiesTF3_iff]
  intro hFin
  let Φ : ℚ →
      {U : ObjectProperty (ModuleCat.{0} ℚ[X]) // ModuleCat.IsFinDimTorsionClass ℚ ℚ[X] U} :=
    fun a ↦ ⟨(ObjectProperty.singleton (evalRatMod a)).rightOrthogonal.leftOrthogonal ⊓
        ModuleCat.finDimProp ℚ ℚ[X],
      ⟨_, ModuleCat.isFinDimTorsionPair_inf_of_isDicksonTorsionPair (k := ℚ)
        (ModuleCat.isDicksonTorsionPair_leftOrthogonal_rightOrthogonalObj (evalRatMod a))⟩⟩
  have hInj : Function.Injective Φ := fun a b hab ↦ by
    have hEq : (ObjectProperty.singleton (evalRatMod a)).rightOrthogonal.leftOrthogonal ⊓
          ModuleCat.finDimProp ℚ ℚ[X] =
        (ObjectProperty.singleton (evalRatMod b)).rightOrthogonal.leftOrthogonal ⊓
          ModuleCat.finDimProp ℚ ℚ[X] := congrArg Subtype.val hab
    have ha : ((ObjectProperty.singleton (evalRatMod a)).rightOrthogonal.leftOrthogonal ⊓
        ModuleCat.finDimProp ℚ ℚ[X]) (evalRatMod a) :=
      ⟨(evalRatMod_mem_leftOrthogonal_iff a a).mpr rfl, evalRatMod_finDim a⟩
    exact (evalRatMod_mem_leftOrthogonal_iff b a).mp (hEq ▸ ha).1
  have _ : Finite ℚ := Finite.of_injective Φ hInj
  exact _root_.not_finite ℚ

/-- Over `ℚ[X]`, the class `⊤` of all `ℚ[X]`-modules is a Dickson torsion class that is not
generated by any finite-dimensional `ℚ[X]`-module, refuting `SatisfiesTF2 ℚ ℚ[X]`. -/
theorem not_satisfiesTF2_polynomial_rat : ¬ SatisfiesTF2 ℚ ℚ[X] := by
  intro h2
  obtain ⟨M, hMfin, hTop⟩ := h2 ⊤ (isDicksonTorsionPair_top_isZero).isDicksonTorsionClass
  have hgen : ObjectProperty.isGeneratedByObj M (ModuleCat.of ℚ[X] ℚ[X]) := hTop ▸ trivial
  have h1ne : (𝟙 (ModuleCat.of ℚ[X] ℚ[X])) ≠ 0 := fun h0 ↦
    one_ne_zero (ConcreteCategory.congr_hom h0 (1 : ℚ[X]))
  obtain ⟨f, hf⟩ := hgen (𝟙 (ModuleCat.of ℚ[X] ℚ[X])) h1ne
  exact hf (by rw [hom_finDim_to_polynomial_rat_eq_zero hMfin f, Limits.zero_comp])

/-- Over `ℚ[X]`, the trivial Dickson torsion pair `(⊤, IsZero)` is not of the form
`(limClosure U, limClosure V)` for a finite-dimensional torsion pair `(U, V)` because every
morphism from a finite-dimensional `ℚ[X]`-module to `ℚ[X]` vanishes, refuting `SatisfiesTF1 ℚ ℚ[X]`.
-/
theorem not_satisfiesTF1_polynomial_rat : ¬ SatisfiesTF1 ℚ ℚ[X] := by
  intro h1
  obtain ⟨U, V, hUV, hTop, _⟩ := h1 ⊤ IsZero isDicksonTorsionPair_top_isZero
  have hlim : ModuleCat.limClosure U (ModuleCat.of ℚ[X] ℚ[X]) := hTop ▸ trivial
  obtain ⟨I, _, _, D, hD, ⟨e⟩⟩ := hlim
  obtain ⟨i, y, hy⟩ := Concrete.colimit_exists_rep D (e.inv.hom (1 : ℚ[X]))
  let φ : D.obj i ⟶ ModuleCat.of ℚ[X] ℚ[X] := colimit.ι D i ≫ e.hom
  have hφ0 : φ = 0 := hom_finDim_to_polynomial_rat_eq_zero (hUV.1 (D.obj i) (hD i)) φ
  have h10 : (1 : ℚ[X]) = 0 := by
    have h1 : φ.hom y = 1 := by
      change e.hom.hom ((colimit.ι D i).hom y) = 1
      rw [hy]; exact ConcreteCategory.congr_hom e.inv_hom_id 1
    rw [← h1, hφ0]; rfl
  exact one_ne_zero h10

/-- Over `ℤ`, distinct primes `p` generate distinct Dickson torsion classes `^⊥((ZMod p)^⊥)`,
refuting `SatisfiesTF4 ℤ`. -/
theorem not_satisfiesTF4_int : ¬ SatisfiesTF4 ℤ := by
  rw [satisfiesTF4_iff]
  intro hFin
  let Φ : {p : ℕ // Nat.Prime p} →
      {T : ObjectProperty (ModuleCat.{0} ℤ) // IsDicksonTorsionClass T} :=
    fun p ↦ ⟨(ObjectProperty.singleton (ModuleCat.of ℤ (ZMod p.1))).rightOrthogonal.leftOrthogonal,
      (ModuleCat.isDicksonTorsionPair_leftOrthogonal_rightOrthogonalObj
        (ModuleCat.of ℤ (ZMod p.1))).isDicksonTorsionClass⟩
  have hHom0 : ∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → p ≠ q →
      ∀ f : ModuleCat.of ℤ (ZMod p) ⟶ ModuleCat.of ℤ (ZMod q), f = 0 := fun p q hp hq hpq f ↦ by
    ext x
    have hpx : (p : ℤ) • x = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have hpf : (p : ZMod q) * f.hom x = 0 := by
      have h1 := f.hom.map_smul (p : ℤ) x
      rw [hpx, map_zero] at h1
      simpa [zsmul_eq_mul] using h1.symm
    have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p q).mpr hcop
    have hfx : f.hom x = 0 := by
      calc f.hom x = (u.inv * u.val) * f.hom x := by rw [u.inv_val, one_mul]
        _ = u.inv * ((p : ZMod q) * f.hom x) := by rw [mul_assoc, hu]
        _ = 0 := by rw [hpf, mul_zero]
    exact hfx
  have hInj : Function.Injective Φ := fun p q hpq ↦ Subtype.ext <| by
    by_contra hne
    have hEq : (ObjectProperty.singleton (ModuleCat.of ℤ (ZMod p.1))).rightOrthogonal.leftOrthogonal
        = (ObjectProperty.singleton (ModuleCat.of ℤ (ZMod q.1))).rightOrthogonal.leftOrthogonal :=
      congrArg Subtype.val hpq
    have hp_in_q :
        (ObjectProperty.singleton (ModuleCat.of ℤ (ZMod q.1))).rightOrthogonal.leftOrthogonal
          (ModuleCat.of ℤ (ZMod p.1)) :=
      hEq ▸ ObjectProperty.le_leftOrthogonal_rightOrthogonal _ _
        ((ObjectProperty.singleton_iff _ _).mpr rfl)
    have hmem : (ObjectProperty.singleton (ModuleCat.of ℤ (ZMod q.1))).rightOrthogonal
        (ModuleCat.of ℤ (ZMod p.1)) := by
      rw [ObjectProperty.rightOrthogonal_iff]
      intro Z f hZ
      rw [ObjectProperty.singleton_iff] at hZ; subst hZ
      exact hHom0 q.1 p.1 q.2 p.2 (Ne.symm hne) f
    have h1 : (𝟙 (ModuleCat.of ℤ (ZMod p.1))) = 0 :=
      (ObjectProperty.leftOrthogonal_iff _ _).mp hp_in_q (𝟙 _) hmem
    have _ : Fact p.1.Prime := ⟨p.2⟩
    exact one_ne_zero (ConcreteCategory.congr_hom h1 (1 : ZMod p.1))
  have hFinP : Finite {p : ℕ // Nat.Prime p} := Finite.of_injective Φ hInj
  have hSetFin : ({p : ℕ | Nat.Prime p}).Finite := Set.finite_coe_iff.mp hFinP
  obtain ⟨N, hN⟩ := hSetFin.bddAbove
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have : p ≤ N := hN hp
  omega

end NegativeWitnesses

end PaperLib.Algebra
