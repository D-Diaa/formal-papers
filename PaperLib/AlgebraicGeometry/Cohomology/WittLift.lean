module

public import PaperLib.AlgebraicGeometry.Cohomology.CartierMap
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Flat.Stability

/-!
# Length-2 Witt Vectors, Division by `p`, and Local Frobenius Lifts

This file develops the `W₂(κ)` arithmetic and deformation-theoretic foundation for
Deligne–Illusie splittings over a perfect field `κ` of prime characteristic `p`.

## Main declarations

* `AlgebraicGeometry.Cohomology.WittLift.W2`, `w2ToRing`, `w2Map`, `w2AlgebraField`,
  `w2FrobEquiv`, `w2MulPMap`: length-`2` Witt vectors `W₂(R)`, reduction modulo `p`, Witt
  Frobenius automorphism, and the exact sequence `0 → κ → W₂(κ) → κ → 0`.
* `AlgebraicGeometry.Cohomology.WittLift.divPEquiv`, `IsW2Lift`, `isW2Lift_def`, `divPB`,
  `kaehlerRed`, `divPΩ`, `divPΩ_symm_apply`, `divPΩ_D`: canonical division-by-`p` equivalences for
  flat `W₂(κ)`-modules, smooth lifts `BW` of `B`, and their Kähler differentials, intertwining the
  exterior derivative `D`.
* `AlgebraicGeometry.Cohomology.WittLift.W2FrobTwist`, `FrobLift`, `nonempty_frobLift`,
  `existsUnique_restrictFrobLift`, `restrictFrobLift`, `nontrivial_w2Lift_and_frobLift_zmod_two`,
  `not_isW2Lift_zmod_two_poly`: the `W₂(κ)`-Frobenius twist, existence and unique étale restriction
  of local Frobenius lifts, and positive/negative non-vacuity witnesses over `ZMod 2`.
-/

@[expose] public section

open scoped TensorProduct
open KaehlerDifferential

namespace AlgebraicGeometry.Cohomology.WittLift

open AlgebraicGeometry.Cohomology.CartierMap

universe u

/-! ### 1. Length-`2` Witt vectors `W₂(κ)` -/

section WittTwo

/-- The ring of length-`2` Witt vectors `W₂(R)` for prime `p`. -/
abbrev W2 (R : Type u) (p : ℕ) := TruncatedWittVector p 2 R

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime]

/-- Reduction modulo `p` from `W2 R p` to `R`, sending a truncated Witt vector to its `0`-th
component. -/
noncomputable def w2ToRing (R : Type u) [CommRing R] : W2 R p →+* R :=
  RingHom.liftOfRightInverse (WittVector.truncate 2) TruncatedWittVector.out
    TruncatedWittVector.truncateFun_out
    ⟨WittVector.constantCoeff, fun x hx ↦ by
      rw [RingHom.mem_ker, WittVector.constantCoeff_apply]
      exact (WittVector.mem_ker_truncate 2 x).mp hx 0 (by omega)⟩

/-- Evaluating `w2ToRing` on a truncated Witt vector recovers its `0`-th coefficient. -/
@[simp] lemma w2ToRing_truncate {R : Type u} [CommRing R] (x : WittVector p R) :
    w2ToRing p R (WittVector.truncate 2 x) = x.coeff 0 := by
  change (WittVector.constantCoeff : WittVector p R →+* R) x = x.coeff 0
  rfl

/-- The reduction map `w2ToRing` sends a length-`2` Witt vector to its `0`-th coefficient. -/
lemma w2ToRing_apply {R : Type u} [CommRing R] (x : W2 R p) :
    w2ToRing p R x = x.coeff 0 := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) 2 R x
  rw [w2ToRing_truncate, WittVector.coeff_truncate]
  rfl

/-- The reduction homomorphism `w2ToRing p R : W2 R p →+* R` is surjective. -/
lemma w2ToRing_surjective {R : Type u} [CommRing R] :
    Function.Surjective (w2ToRing p R) := by
  intro r
  refine ⟨WittVector.truncate 2 (WittVector.mk p fun _ ↦ r), ?_⟩
  rw [w2ToRing_truncate, WittVector.coeff_mk]

/-- Functoriality of `W2 · p` on ring homomorphisms. -/
noncomputable def w2Map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    W2 R p →+* W2 S p :=
  RingHom.liftOfRightInverse (WittVector.truncate 2) TruncatedWittVector.out
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate 2).comp (WittVector.map f), fun x hx ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, (WittVector.mem_ker_truncate 2 x).mp hx i hi, map_zero]⟩

/-- `w2Map p f` commutes with truncation from `WittVector p R` to `W2 R p`. -/
@[simp] lemma w2Map_truncate {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x : WittVector p R) :
    w2Map p f (WittVector.truncate 2 x) = WittVector.truncate 2 (WittVector.map f x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ x

/-- Each Witt coordinate of `w2Map p f x` is the image under `f` of the corresponding coordinate
of `x`. -/
@[simp] lemma w2Map_coeff {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x : W2 R p) (i : Fin 2) :
    (w2Map p f x).coeff i = f (x.coeff i) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) 2 R x
  rw [w2Map_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.coeff_truncate]

/-- Functoriality of `w2Map` with respect to composition of ring homomorphisms. -/
lemma w2Map_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    w2Map p (g.comp f) = (w2Map p g).comp (w2Map p f) := by
  ext x i
  simp [w2Map_coeff]

/-- `w2Map` sends the identity ring homomorphism to the identity on `W2 R p`. -/
lemma w2Map_id (R : Type u) [CommRing R] :
    w2Map p (RingHom.id R) = RingHom.id (W2 R p) := by
  ext x i
  simp [w2Map_coeff]

/-- The `W2 κ p`-algebra structure on `κ` given by reduction modulo `p`. -/
@[instance_reducible]
noncomputable def w2AlgebraField : Algebra (W2 κ p) κ :=
  (w2ToRing p κ).toAlgebra

/-- The Witt Frobenius ring automorphism of `W2 κ p` for a perfect field `κ` of char `p`. -/
noncomputable def w2FrobEquiv [CharP κ p] [PerfectRing κ p] : W2 κ p ≃+* W2 κ p :=
  RingEquiv.ofRingHom
    (w2Map p (frobeniusEquiv κ p).toRingHom)
    (w2Map p (frobeniusEquiv κ p).symm.toRingHom)
    (by
      rw [← w2Map_comp]
      have h : (frobeniusEquiv κ p).toRingHom.comp (frobeniusEquiv κ p).symm.toRingHom =
          RingHom.id κ := RingHom.ext fun c ↦ (frobeniusEquiv κ p).apply_symm_apply c
      rw [h, w2Map_id])
    (by
      rw [← w2Map_comp]
      have h : (frobeniusEquiv κ p).symm.toRingHom.comp (frobeniusEquiv κ p).toRingHom =
          RingHom.id κ := RingHom.ext fun c ↦ (frobeniusEquiv κ p).symm_apply_apply c
      rw [h, w2Map_id])

/-- The Witt Frobenius automorphism `w2FrobEquiv` raises each Witt coordinate to the `p`-th
power. -/
@[simp] lemma w2FrobEquiv_coeff [CharP κ p] [PerfectRing κ p] (x : W2 κ p) (i : Fin 2) :
    (w2FrobEquiv κ p x).coeff i = (x.coeff i) ^ p := by
  rw [w2FrobEquiv]
  change (w2Map p (frobeniusEquiv κ p).toRingHom x).coeff i = (x.coeff i) ^ p
  rw [w2Map_coeff]
  rfl

/-- The inverse Witt Frobenius `(w2FrobEquiv κ p).symm` applies `(frobeniusEquiv κ p).symm`
coordinatewise. -/
@[simp] lemma w2FrobEquiv_symm_coeff [CharP κ p] [PerfectRing κ p] (x : W2 κ p) (i : Fin 2) :
    ((w2FrobEquiv κ p).symm x).coeff i = (frobeniusEquiv κ p).symm (x.coeff i) := by
  rw [w2FrobEquiv]
  change (w2Map p (frobeniusEquiv κ p).symm.toRingHom x).coeff i = _
  rw [w2Map_coeff]
  rfl

/-- Reduction modulo `p` intertwines `w2FrobEquiv` with the `p`-th power Frobenius on `κ`. -/
lemma w2ToRing_w2FrobEquiv [CharP κ p] [PerfectRing κ p] (x : W2 κ p) :
    w2ToRing p κ (w2FrobEquiv κ p x) = (w2ToRing p κ x) ^ p := by
  rw [w2ToRing_apply, w2ToRing_apply, w2FrobEquiv_coeff]

/-- Reduction modulo `p` intertwines `(w2FrobEquiv κ p).symm` with `(frobeniusEquiv κ p).symm`. -/
lemma w2ToRing_w2FrobEquiv_symm [CharP κ p] [PerfectRing κ p] (x : W2 κ p) :
    w2ToRing p κ ((w2FrobEquiv κ p).symm x) = (frobeniusEquiv κ p).symm (w2ToRing p κ x) := by
  rw [w2ToRing_apply, w2ToRing_apply, w2FrobEquiv_symm_coeff]

/-- Multiplication by `p` in `W2 κ p` has `0`-th Witt coordinate `0`. -/
lemma w2_mul_p_coeff_zero [CharP κ p] (x : W2 κ p) :
    (x * (p : W2 κ p)).coeff 0 = 0 := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) 2 κ x
  have hp : (p : W2 κ p) = WittVector.truncate 2 (p : WittVector p κ) := (map_natCast _ p).symm
  rw [hp, ← map_mul, WittVector.coeff_truncate]
  exact WittVector.mul_charP_coeff_zero y

/-- Multiplication by `p` in `W2 κ p` has `1`-st Witt coordinate `(x.coeff 0) ^ p`. -/
lemma w2_mul_p_coeff_one [CharP κ p] (x : W2 κ p) :
    (x * (p : W2 κ p)).coeff 1 = (x.coeff 0) ^ p := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) 2 κ x
  have hp : (p : W2 κ p) = WittVector.truncate 2 (p : WittVector p κ) := (map_natCast _ p).symm
  rw [hp, ← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact WittVector.mul_charP_coeff_succ y 0

/-- The `0`-th Witt coordinate of `p` in `W2 κ p` is `0`. -/
lemma w2_p_coeff_zero [CharP κ p] : ((p : W2 κ p)).coeff 0 = 0 := by
  simpa using w2_mul_p_coeff_zero κ p 1

/-- The `1`-st Witt coordinate of `p` in `W2 κ p` is `1`. -/
lemma w2_p_coeff_one [CharP κ p] : ((p : W2 κ p)).coeff 1 = 1 := by
  have h := w2_mul_p_coeff_one κ p 1
  rw [one_mul] at h
  have h1 : (1 : W2 κ p).coeff 0 = 1 := by
    have htr : (1 : W2 κ p) = WittVector.truncate 2 (1 : WittVector p κ) := (map_one _).symm
    rw [htr, WittVector.coeff_truncate]
    simp [WittVector.one_coeff_zero]
  rw [h1, one_pow] at h
  exact h

/-- In `W2 κ p` over a characteristic-`p` field `κ`, `p ^ 2 = 0`. -/
lemma w2_p_sq_eq_zero [CharP κ p] : (p : W2 κ p) ^ 2 = 0 := by
  rw [sq, TruncatedWittVector.ext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [w2_mul_p_coeff_zero, TruncatedWittVector.coeff_zero]
  · rw [w2_mul_p_coeff_one, w2_p_coeff_zero, zero_pow (Fact.out : p.Prime).ne_zero,
      TruncatedWittVector.coeff_zero]

/-- The Witt Frobenius automorphism `w2FrobEquiv` fixes `p`. -/
lemma w2FrobEquiv_p [CharP κ p] [PerfectRing κ p] :
    w2FrobEquiv κ p (p : W2 κ p) = (p : W2 κ p) :=
  map_natCast (w2FrobEquiv κ p) p

/-- The inverse Witt Frobenius `(w2FrobEquiv κ p).symm` fixes `p`. -/
lemma w2FrobEquiv_symm_p [CharP κ p] [PerfectRing κ p] :
    (w2FrobEquiv κ p).symm (p : W2 κ p) = (p : W2 κ p) :=
  map_natCast (w2FrobEquiv κ p).symm p

/-- An element `x : W2 κ p` is annihilated by `p` if and only if its reduction modulo `p`
vanishes. -/
lemma w2_mul_p_eq_zero_iff [CharP κ p] (x : W2 κ p) :
    x * (p : W2 κ p) = 0 ↔ w2ToRing p κ x = 0 := by
  rw [TruncatedWittVector.ext_iff, Fin.forall_fin_two, w2_mul_p_coeff_zero, w2_mul_p_coeff_one,
    TruncatedWittVector.coeff_zero, TruncatedWittVector.coeff_zero, w2ToRing_apply]
  simp only [true_and, pow_eq_zero_iff (Fact.out : p.Prime).ne_zero]

/-- The kernel of `w2ToRing p κ` is precisely the principal ideal generated by `p`. -/
lemma w2_mem_ker_toRing_iff [CharP κ p] [PerfectRing κ p] (x : W2 κ p) :
    w2ToRing p κ x = 0 ↔ ∃ y : W2 κ p, y * (p : W2 κ p) = x := by
  constructor
  · intro hx
    let c : κ := (frobeniusEquiv κ p).symm (x.coeff 1)
    let y : W2 κ p := WittVector.truncate 2 (WittVector.mk p fun _ ↦ c)
    refine ⟨y, ?_⟩
    rw [TruncatedWittVector.ext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [w2_mul_p_coeff_zero, ← w2ToRing_apply, hx]
    · rw [w2_mul_p_coeff_one]
      have hy0 : y.coeff 0 = c := by simp [y]
      rw [hy0]
      exact frobenius_apply_frobeniusEquiv_symm κ p (x.coeff 1)
  · rintro ⟨y, rfl⟩
    rw [w2ToRing_apply, w2_mul_p_coeff_zero]

end WittTwo

/-! ### 2. Division by `p` on flat `W₂(κ)`-modules -/

section DivP

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- Multiplication by `p` as a `W2 κ p`-linear map `κ →ₗ[W2 κ p] W2 κ p` (with respect
to the standard `w2ToRing` module structure on `κ`), sending `w2ToRing y ↦ y * p`. -/
noncomputable def w2MulPMap :
    let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
    κ →ₗ[W2 κ p] W2 κ p := by
  intro _
  let liftVal : κ → W2 κ p := fun c ↦
    Classical.choose (w2ToRing_surjective p (R := κ) c) * (p : W2 κ p)
  have hlift : ∀ y : W2 κ p, liftVal (w2ToRing p κ y) = y * (p : W2 κ p) := fun y ↦ by
    dsimp only [liftVal]
    have hsub :
        w2ToRing p κ (Classical.choose (w2ToRing_surjective p (w2ToRing p κ y)) - y) = 0 := by
      rw [map_sub, Classical.choose_spec (w2ToRing_surjective p (w2ToRing p κ y)), sub_self]
    have hmul := (w2_mul_p_eq_zero_iff κ p _).mpr hsub
    rw [sub_mul, sub_eq_zero] at hmul
    exact hmul
  exact
    { toFun := liftVal
      map_add' := fun c₁ c₂ ↦ by
        obtain ⟨y₁, rfl⟩ := w2ToRing_surjective p (R := κ) c₁
        obtain ⟨y₂, rfl⟩ := w2ToRing_surjective p (R := κ) c₂
        rw [← map_add, hlift, hlift, hlift, add_mul]
      map_smul' := fun a c ↦ by
        obtain ⟨y, rfl⟩ := w2ToRing_surjective p (R := κ) c
        change liftVal (w2ToRing p κ a * w2ToRing p κ y) = a * liftVal (w2ToRing p κ y)
        rw [← map_mul, hlift, hlift, mul_assoc] }

/-- Evaluating `w2MulPMap` on the reduction `w2ToRing p κ y` returns `y * p`. -/
lemma w2MulPMap_apply (y : W2 κ p) :
    let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
    w2MulPMap κ p (w2ToRing p κ y) = y * (p : W2 κ p) := by
  intro _
  change Classical.choose (w2ToRing_surjective p (w2ToRing p κ y)) * (p : W2 κ p) = _
  have hsub :
      w2ToRing p κ (Classical.choose (w2ToRing_surjective p (w2ToRing p κ y)) - y) = 0 := by
    rw [map_sub, Classical.choose_spec (w2ToRing_surjective p (w2ToRing p κ y)), sub_self]
  have hmul := (w2_mul_p_eq_zero_iff κ p _).mpr hsub
  rw [sub_mul, sub_eq_zero] at hmul
  exact hmul

/-- Multiplication by `p` as a `W2 κ p`-linear map `κ →ₗ[W2 κ p] W2 κ p` is injective. -/
lemma w2MulPMap_injective :
    let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
    Function.Injective (w2MulPMap κ p) := by
  intro _ c₁ c₂ h
  obtain ⟨y₁, rfl⟩ := w2ToRing_surjective p (R := κ) c₁
  obtain ⟨y₂, rfl⟩ := w2ToRing_surjective p (R := κ) c₂
  rw [w2MulPMap_apply, w2MulPMap_apply] at h
  have h0 : (y₁ - y₂) * (p : W2 κ p) = 0 := by rw [sub_mul, sub_eq_zero]; exact h
  have hk := (w2_mul_p_eq_zero_iff κ p _).mp h0
  rw [map_sub, sub_eq_zero] at hk
  exact hk

variable [PerfectRing κ p]

/-- Exactness of `κ → W2 κ p → κ` with multiplication by `p` and reduction modulo `p`. -/
lemma w2MulPMap_exact :
    let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
    Function.Exact (w2MulPMap κ p) (Algebra.linearMap (W2 κ p) κ) := by
  intro _ x
  change w2ToRing p κ x = 0 ↔ x ∈ Set.range (w2MulPMap κ p)
  rw [w2_mem_ker_toRing_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨w2ToRing p κ y, w2MulPMap_apply κ p y⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨y, rfl⟩ := w2ToRing_surjective p (R := κ) c
    exact ⟨y, (w2MulPMap_apply κ p y).symm⟩

/-- Existence of the canonical division-by-`p` equivalence `ker π ≃ₗ[BW] N` for a flat
`W2 κ p`-module `M` with reduction `π : M →ₗ[BW] N`. -/
lemma exists_divPEquiv {BW M N : Type u} [CommRing BW] [Algebra (W2 κ p) BW]
    [AddCommGroup M] [Module (W2 κ p) M] [Module BW M] [IsScalarTower (W2 κ p) BW M]
    [Module.Flat (W2 κ p) M]
    [AddCommGroup N] [Module κ N] [Module BW N]
    (π : M →ₗ[BW] N)
    (hπ_base :
      let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
      ∃ e : κ ⊗[W2 κ p] M ≃ₗ[κ] N, ∀ m : M, e (1 ⊗ₜ[W2 κ p] m) = π m) :
    ∃ d : LinearMap.ker π ≃ₗ[BW] N,
      ∀ m : M, (d.symm (π m)).1 = (p : W2 κ p) • m := by
  let : Algebra (W2 κ p) κ := w2AlgebraField κ p
  obtain ⟨e, he⟩ := hπ_base
  have hπ_surj : Function.Surjective π := by
    intro n
    obtain ⟨z, rfl⟩ := e.surjective n
    induction z using TensorProduct.inductionOn with
    | tmul c m =>
      obtain ⟨w, rfl⟩ := w2ToRing_surjective p (R := κ) c
      refine ⟨w • m, ?_⟩
      have h1 : (w2ToRing p κ w) ⊗ₜ[W2 κ p] m = 1 ⊗ₜ[W2 κ p] (w • m) := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
      rw [h1, he]
    | add x y hx hy =>
      obtain ⟨m₁, hm₁⟩ := hx
      obtain ⟨m₂, hm₂⟩ := hy
      exact ⟨m₁ + m₂, by rw [map_add, hm₁, hm₂, map_add]⟩
  let f : κ ⊗[W2 κ p] M →ₗ[W2 κ p] W2 κ p ⊗[W2 κ p] M := (w2MulPMap κ p).rTensor M
  let g : W2 κ p ⊗[W2 κ p] M →ₗ[W2 κ p] κ ⊗[W2 κ p] M :=
    (Algebra.linearMap (W2 κ p) κ).rTensor M
  have hf_inj : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (w2MulPMap κ p) (w2MulPMap_injective κ p)
  have hfg_ex : Function.Exact f g :=
    Module.Flat.rTensor_exact M (w2MulPMap_exact κ p)
  let lid : W2 κ p ⊗[W2 κ p] M ≃ₗ[W2 κ p] M := TensorProduct.lid (W2 κ p) M
  have h_p_eq : ∀ m : M, lid (f (1 ⊗ₜ[W2 κ p] m)) = (p : W2 κ p) • m := fun m ↦ by
    change lid ((w2MulPMap κ p 1) ⊗ₜ[W2 κ p] m) = (p : W2 κ p) • m
    have h1 : w2MulPMap κ p 1 = (p : W2 κ p) := by
      have := w2MulPMap_apply κ p 1
      simpa using this
    rw [h1]
    exact TensorProduct.lid_tmul _ _
  have h_g_eq : ∀ m : M, e (g (lid.symm m)) = π m := fun m ↦ by
    change e (g (1 ⊗ₜ[W2 κ p] m)) = π m
    change e ((w2ToRing p κ 1) ⊗ₜ[W2 κ p] m) = π m
    rw [map_one, he]
  have hker_iff : ∀ m : M, π m = 0 ↔ ∃ m' : M, (p : W2 κ p) • m' = m := fun m ↦ by
    have h1 : π m = 0 ↔ g (lid.symm m) = 0 := by
      rw [← h_g_eq m]
      exact e.map_eq_zero_iff
    rw [h1, hfg_ex (lid.symm m)]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨m', hm'⟩ := hπ_surj (e z)
      have hz' : z = 1 ⊗ₜ[W2 κ p] m' := e.injective (by rw [he, hm'])
      subst hz'
      refine ⟨m', ?_⟩
      have := congrArg lid hz
      rw [h_p_eq, lid.apply_symm_apply] at this
      exact this
    · rintro ⟨m', rfl⟩
      refine ⟨1 ⊗ₜ[W2 κ p] m', lid.injective ?_⟩
      rw [h_p_eq, lid.apply_symm_apply]
  have hp_zero_iff : ∀ m : M, (p : W2 κ p) • m = 0 ↔ π m = 0 := fun m ↦ by
    rw [← h_p_eq m, lid.map_eq_zero_iff]
    constructor
    · intro h
      have hz : (1 : κ) ⊗ₜ[W2 κ p] m = 0 := hf_inj (h.trans (map_zero f).symm)
      rw [← he, hz, map_zero]
    · intro h
      have hz : (1 : κ) ⊗ₜ[W2 κ p] m = 0 := e.injective (by rw [he, h, map_zero])
      rw [hz, map_zero]
  let mulPFun : N → LinearMap.ker π := fun n ↦
    ⟨(p : W2 κ p) • Classical.choose (hπ_surj n), by
      rw [LinearMap.mem_ker, hker_iff]
      exact ⟨Classical.choose (hπ_surj n), rfl⟩⟩
  have hmulP_π : ∀ m : M, (mulPFun (π m)).1 = (p : W2 κ p) • m := fun m ↦ by
    dsimp only [mulPFun]
    have hsub : π (Classical.choose (hπ_surj (π m)) - m) = 0 := by
      rw [map_sub, Classical.choose_spec (hπ_surj (π m)), sub_self]
    have h0 := (hp_zero_iff _).mpr hsub
    rw [smul_sub, sub_eq_zero] at h0
    exact h0
  let mulP : N →ₗ[BW] LinearMap.ker π :=
    { toFun := mulPFun
      map_add' := fun n₁ n₂ ↦ by
        obtain ⟨m₁, rfl⟩ := hπ_surj n₁
        obtain ⟨m₂, rfl⟩ := hπ_surj n₂
        apply Subtype.ext
        rw [← map_add, hmulP_π, Submodule.coe_add, hmulP_π, hmulP_π, smul_add]
      map_smul' := fun b n ↦ by
        obtain ⟨m, rfl⟩ := hπ_surj n
        apply Subtype.ext
        rw [← map_smul, hmulP_π]
        change (p : W2 κ p) • (b • m) = b • (mulPFun (π m)).1
        rw [hmulP_π, ← algebraMap_smul BW (p : W2 κ p) m,
          ← algebraMap_smul BW (p : W2 κ p) (b • m), smul_comm] }
  have hbij : Function.Bijective mulP := by
    constructor
    · intro n₁ n₂ h
      obtain ⟨m₁, rfl⟩ := hπ_surj n₁
      obtain ⟨m₂, rfl⟩ := hπ_surj n₂
      have hv : (p : W2 κ p) • (m₁ - m₂) = 0 := by
        rw [smul_sub, sub_eq_zero]
        have := congrArg Subtype.val h
        simpa only [mulP, LinearMap.coe_mk, AddHom.coe_mk, hmulP_π] using this
      have hk := (hp_zero_iff _).mp hv
      rw [map_sub, sub_eq_zero] at hk
      exact hk
    · rintro ⟨m, hm⟩
      obtain ⟨m', hm'⟩ := (hker_iff m).mp hm
      refine ⟨π m', Subtype.ext ?_⟩
      change (mulPFun (π m')).1 = m
      rw [hmulP_π, hm']
  exact ⟨(LinearEquiv.ofBijective mulP hbij).symm, fun m ↦ hmulP_π m⟩

/-- For any flat `W2 κ p`-module `M` equipped with a `BW`-linear reduction map
`π : M →ₗ[BW] N` identifying `κ ⊗[W2 κ p] M ≃ₗ[κ] N`, multiplication by `p` induces a
`BW`-linear equivalence `N ≃ₗ[BW] ker π`, whose inverse is canonical division by `p`:
`divPEquiv : ker π ≃ₗ[BW] N`. -/
noncomputable def divPEquiv {BW M N : Type u} [CommRing BW] [Algebra (W2 κ p) BW]
    [AddCommGroup M] [Module (W2 κ p) M] [Module BW M] [IsScalarTower (W2 κ p) BW M]
    [Module.Flat (W2 κ p) M]
    [AddCommGroup N] [Module κ N] [Module BW N]
    (π : M →ₗ[BW] N)
    (hπ_base :
      let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
      ∃ e : κ ⊗[W2 κ p] M ≃ₗ[κ] N, ∀ m : M, e (1 ⊗ₜ[W2 κ p] m) = π m) :
    LinearMap.ker π ≃ₗ[BW] N :=
  Classical.choose (exists_divPEquiv κ p π hπ_base)

/-- The inverse of `divPEquiv` sends `π m` to `p • m`. -/
lemma divPEquiv_symm_apply {BW M N : Type u} [CommRing BW] [Algebra (W2 κ p) BW]
    [AddCommGroup M] [Module (W2 κ p) M] [Module BW M] [IsScalarTower (W2 κ p) BW M]
    [Module.Flat (W2 κ p) M]
    [AddCommGroup N] [Module κ N] [Module BW N]
    (π : M →ₗ[BW] N)
    (hπ_base :
      let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
      ∃ e : κ ⊗[W2 κ p] M ≃ₗ[κ] N, ∀ m : M, e (1 ⊗ₜ[W2 κ p] m) = π m)
    (m : M) :
    ((divPEquiv κ p π hπ_base).symm (π m)).1 = (p : W2 κ p) • m :=
  Classical.choose_spec (exists_divPEquiv κ p π hπ_base) m

/-- Applying `divPEquiv` to `p • m ∈ ker π` recovers `π m`. -/
lemma divPEquiv_apply_p_smul {BW M N : Type u} [CommRing BW] [Algebra (W2 κ p) BW]
    [AddCommGroup M] [Module (W2 κ p) M] [Module BW M] [IsScalarTower (W2 κ p) BW M]
    [Module.Flat (W2 κ p) M]
    [AddCommGroup N] [Module κ N] [Module BW N]
    (π : M →ₗ[BW] N)
    (hπ_base :
      let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
      ∃ e : κ ⊗[W2 κ p] M ≃ₗ[κ] N, ∀ m : M, e (1 ⊗ₜ[W2 κ p] m) = π m)
    (m : M) (hm : (p : W2 κ p) • m ∈ LinearMap.ker π) :
    divPEquiv κ p π hπ_base ⟨(p : W2 κ p) • m, hm⟩ = π m := by
  apply (divPEquiv κ p π hπ_base).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  exact (divPEquiv_symm_apply κ p π hπ_base m).symm

/-- Predicate asserting that `BW` is a `W2 κ p`-lift of the `κ`-algebra `B` via the given
`Algebra BW B` structure, i.e., `κ ⊗[W2 κ p] BW ≃ B` compatibly with `algebraMap BW B`. -/
def IsW2Lift (BW B : Type u) [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] : Prop :=
  let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
  let _ : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
  have _ : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  ∃ _ : IsScalarTower (W2 κ p) BW B, Algebra.IsPushout (W2 κ p) κ BW B

omit [CharP κ p] [PerfectRing κ p] in
/-- Definitional unfolding of `IsW2Lift`. -/
lemma isW2Lift_def (BW B : Type u) [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] :
    IsW2Lift κ p BW B ↔
      let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
      let _ : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
      have _ : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      ∃ _ : IsScalarTower (W2 κ p) BW B, Algebra.IsPushout (W2 κ p) κ BW B :=
  Iff.rfl

omit [CharP κ p] [PerfectRing κ p] in
/-- A `W2 κ p`-lift `BW` of `B` identifies `κ ⊗[W2 κ p] BW ≃ₗ[κ] B` compatibly with
`algebraMap BW B`. -/
lemma isW2Lift_pushout_equiv {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] (hpush : IsW2Lift κ p BW B) :
    let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
    ∃ e : κ ⊗[W2 κ p] BW ≃ₗ[κ] B,
      ∀ m : BW, e (1 ⊗ₜ[W2 κ p] m) = algebraMap BW B m := by
  intro _
  let : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
  have : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, _⟩ := hpush
  exact ⟨(Algebra.IsPushout.equiv (W2 κ p) κ BW B).toLinearEquiv, fun m ↦ by
    change Algebra.IsPushout.equiv (W2 κ p) κ BW B (1 ⊗ₜ[W2 κ p] m) = algebraMap BW B m
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]⟩

/-- For a smooth `W2 κ p`-algebra `BW` lifting `B`, division by `p` on `BW` gives a `BW`-linear
isomorphism `ker (algebraMap BW B) ≃ₗ[BW] B`. -/
noncomputable def divPB {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    [Algebra.Smooth (W2 κ p) BW] (hpush : IsW2Lift κ p BW B) :
    LinearMap.ker (Algebra.linearMap BW B) ≃ₗ[BW] B :=
  have : Module.Flat (W2 κ p) BW := Algebra.Smooth.flat (W2 κ p) BW
  divPEquiv κ p (Algebra.linearMap BW B) (isW2Lift_pushout_equiv κ p hpush)

/-- Applying `divPB` to `p • x ∈ ker (algebraMap BW B)` recovers `algebraMap BW B x`. -/
lemma divPB_apply_p_mul {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    [Algebra.Smooth (W2 κ p) BW] (hpush : IsW2Lift κ p BW B)
    (x : BW) (hx : (p : W2 κ p) • x ∈ LinearMap.ker (Algebra.linearMap BW B)) :
    divPB κ p hpush ⟨(p : W2 κ p) • x, hx⟩ = algebraMap BW B x :=
  have : Module.Flat (W2 κ p) BW := Algebra.Smooth.flat (W2 κ p) BW
  divPEquiv_apply_p_smul κ p (Algebra.linearMap BW B) (isW2Lift_pushout_equiv κ p hpush) x hx

/-- The inverse of `divPB` sends `algebraMap BW B x` to `p • x`. -/
lemma divPB_symm_apply {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    [Algebra.Smooth (W2 κ p) BW] (hpush : IsW2Lift κ p BW B) (x : BW) :
    ((divPB κ p hpush).symm (algebraMap BW B x)).1 = (p : W2 κ p) • x :=
  have : Module.Flat (W2 κ p) BW := Algebra.Smooth.flat (W2 κ p) BW
  divPEquiv_symm_apply κ p (Algebra.linearMap BW B) (isW2Lift_pushout_equiv κ p hpush) x

omit [CharP κ p] [PerfectRing κ p] in
/-- For any `W2 κ p`-lift `BW` of `B`, the reduction map `algebraMap BW B` is surjective. -/
lemma algebraMap_surjective_of_isPushout {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] (hpush : IsW2Lift κ p BW B) :
    Function.Surjective (algebraMap BW B) := by
  let : Algebra (W2 κ p) κ := w2AlgebraField κ p
  let : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
  have : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, _⟩ := hpush
  intro b
  obtain ⟨z, rfl⟩ := (Algebra.IsPushout.equiv (W2 κ p) κ BW B).surjective b
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨w, rfl⟩ := w2ToRing_surjective p (R := κ) c
    refine ⟨w • x, ?_⟩
    rw [Algebra.IsPushout.equiv_tmul, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply (W2 κ p) BW B,
      IsScalarTower.algebraMap_apply (W2 κ p) κ B]
    rfl
  | add x y hx hy =>
    obtain ⟨x₁, hx₁⟩ := hx
    obtain ⟨x₂, hx₂⟩ := hy
    exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂, map_add]⟩

/-- For a smooth `W2 κ p`-lift `BW` of `B`, the kernel of `algebraMap BW B` has square zero. -/
lemma ker_algebraMap_sq_eq_bot {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    [Algebra.Smooth (W2 κ p) BW] (hpush : IsW2Lift κ p BW B) :
    (RingHom.ker (algebraMap BW B)) ^ 2 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [pow_two, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  have hx' : x ∈ LinearMap.ker (Algebra.linearMap BW B) := hx
  have hy' : y ∈ LinearMap.ker (Algebra.linearMap BW B) := hy
  obtain ⟨x₀, hx₀⟩ :=
    algebraMap_surjective_of_isPushout κ p hpush (divPB κ p hpush ⟨x, hx'⟩)
  obtain ⟨y₀, hy₀⟩ :=
    algebraMap_surjective_of_isPushout κ p hpush (divPB κ p hpush ⟨y, hy'⟩)
  have hx_eq : x = (p : W2 κ p) • x₀ := by
    have h1 := congrArg Subtype.val ((divPB κ p hpush).symm_apply_apply ⟨x, hx'⟩)
    rw [← hx₀, divPB_symm_apply] at h1
    exact h1.symm
  have hy_eq : y = (p : W2 κ p) • y₀ := by
    have h1 := congrArg Subtype.val ((divPB κ p hpush).symm_apply_apply ⟨y, hy'⟩)
    rw [← hy₀, divPB_symm_apply] at h1
    exact h1.symm
  rw [hx_eq, hy_eq, Algebra.smul_def, Algebra.smul_def]
  have hmul : algebraMap (W2 κ p) BW (p : W2 κ p) * x₀ *
      (algebraMap (W2 κ p) BW (p : W2 κ p) * y₀) =
      algebraMap (W2 κ p) BW ((p : W2 κ p) ^ 2) * (x₀ * y₀) := by
    rw [map_pow, sq]; ring
  rw [hmul, w2_p_sq_eq_zero, map_zero, zero_mul]

/-- The reduction map on Kähler differentials `Ω[BW⁄W2 κ p] →ₗ[BW] Ω[B⁄κ]`. -/
noncomputable def kaehlerRed {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] (hpush : IsW2Lift κ p BW B) :
    Ω[BW⁄W2 κ p] →ₗ[BW] Ω[B⁄κ] := by
  let : Algebra (W2 κ p) κ := w2AlgebraField κ p
  let : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
  have : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (W2 κ p) BW B := hpush.choose
  exact KaehlerDifferential.map (W2 κ p) κ BW B

omit [CharP κ p] [PerfectRing κ p] in
/-- Reduction of Kähler differentials intertwines the universal derivations `D (W2 κ p) BW` and
`D κ B`. -/
lemma kaehlerRed_D {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] (hpush : IsW2Lift κ p BW B) (x : BW) :
    kaehlerRed κ p hpush (D (W2 κ p) BW x) = D κ B (algebraMap BW B x) := by
  let : Algebra (W2 κ p) κ := w2AlgebraField κ p
  let : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
  have : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (W2 κ p) BW B := hpush.choose
  exact KaehlerDifferential.map_D (W2 κ p) κ BW B x

omit [CharP κ p] [PerfectRing κ p] in
/-- Base change along `W2 κ p → κ` identifies `κ ⊗[W2 κ p] Ω[BW⁄W2 κ p] ≃ₗ[κ] Ω[B⁄κ]`. -/
lemma isW2Lift_kaehler_equiv {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] (hpush : IsW2Lift κ p BW B) :
    let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
    ∃ e : κ ⊗[W2 κ p] Ω[BW⁄W2 κ p] ≃ₗ[κ] Ω[B⁄κ],
      ∀ ω : Ω[BW⁄W2 κ p], e (1 ⊗ₜ[W2 κ p] ω) = kaehlerRed κ p hpush ω := by
  intro _
  let : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
  have : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (W2 κ p) BW B := hpush.choose
  have : Algebra.IsPushout (W2 κ p) κ BW B := hpush.choose_spec
  exact ⟨KaehlerDifferential.tensorKaehlerEquivBase (W2 κ p) κ BW B, fun ω ↦ by
    rw [KaehlerDifferential.tensorKaehlerEquivBase_tmul, one_smul]
    rfl⟩

omit [CharP κ p] [PerfectRing κ p] in
/-- Kähler differentials of a smooth `W2 κ p`-algebra are flat over `W2 κ p`. -/
lemma flat_kaehler_of_smooth {BW : Type u} [CommRing BW] [Algebra (W2 κ p) BW]
    [Algebra.Smooth (W2 κ p) BW] : Module.Flat (W2 κ p) Ω[BW⁄W2 κ p] := by
  have : Module.Flat (W2 κ p) BW := Algebra.Smooth.flat (W2 κ p) BW
  have : Module.Projective BW Ω[BW⁄W2 κ p] :=
    Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.Flat BW Ω[BW⁄W2 κ p] := inferInstance
  exact Module.Flat.trans (W2 κ p) BW Ω[BW⁄W2 κ p]

/-- Division by `p` on Kähler differentials: `ker (kaehlerRed) ≃ₗ[BW] Ω[B⁄κ]`. -/
noncomputable def divPΩ {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    [Algebra.Smooth (W2 κ p) BW] (hpush : IsW2Lift κ p BW B) :
    LinearMap.ker (kaehlerRed κ p hpush) ≃ₗ[BW] Ω[B⁄κ] :=
  have : Module.Flat (W2 κ p) Ω[BW⁄W2 κ p] := flat_kaehler_of_smooth κ p
  divPEquiv κ p (kaehlerRed κ p hpush) (isW2Lift_kaehler_equiv κ p hpush)

/-- Applying `divPΩ` to `p • ω ∈ ker (kaehlerRed κ p hpush)` recovers `kaehlerRed κ p hpush ω`. -/
lemma divPΩ_apply_p_smul {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    [Algebra.Smooth (W2 κ p) BW] (hpush : IsW2Lift κ p BW B)
    (ω : Ω[BW⁄W2 κ p]) (hω : (p : W2 κ p) • ω ∈ LinearMap.ker (kaehlerRed κ p hpush)) :
    divPΩ κ p hpush ⟨(p : W2 κ p) • ω, hω⟩ = kaehlerRed κ p hpush ω :=
  have : Module.Flat (W2 κ p) Ω[BW⁄W2 κ p] := flat_kaehler_of_smooth κ p
  divPEquiv_apply_p_smul κ p (kaehlerRed κ p hpush) (isW2Lift_kaehler_equiv κ p hpush) ω hω

/-- Applying `(divPΩ κ p hpush).symm` to `kaehlerRed κ p hpush ω` yields `p • ω`. -/
lemma divPΩ_symm_apply {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    [Algebra.Smooth (W2 κ p) BW] (hpush : IsW2Lift κ p BW B) (ω : Ω[BW⁄W2 κ p]) :
    ((divPΩ κ p hpush).symm (kaehlerRed κ p hpush ω)).1 = (p : W2 κ p) • ω :=
  have : Module.Flat (W2 κ p) Ω[BW⁄W2 κ p] := flat_kaehler_of_smooth κ p
  divPEquiv_symm_apply κ p (kaehlerRed κ p hpush) (isW2Lift_kaehler_equiv κ p hpush) ω

/-- Commutation of division by `p` with the Kähler exterior derivative `D`:
for `y ∈ ker (algebraMap BW B)`, `(1/p) d(y) = d((1/p) y)`. -/
lemma divPΩ_D {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    [Algebra.Smooth (W2 κ p) BW] (hpush : IsW2Lift κ p BW B)
    (y : LinearMap.ker (Algebra.linearMap BW B))
    (hy : D (W2 κ p) BW y.1 ∈ LinearMap.ker (kaehlerRed κ p hpush)) :
    divPΩ κ p hpush ⟨D (W2 κ p) BW y.1, hy⟩ = D κ B (divPB κ p hpush y) := by
  obtain ⟨x, hx⟩ := algebraMap_surjective_of_isPushout κ p hpush (divPB κ p hpush y)
  have hy_eq : y.1 = (p : W2 κ p) • x := by
    have h1 := congrArg Subtype.val ((divPB κ p hpush).symm_apply_apply y)
    rw [← hx, divPB_symm_apply] at h1
    exact h1.symm
  have hD : D (W2 κ p) BW y.1 = (p : W2 κ p) • D (W2 κ p) BW x := by
    rw [hy_eq]
    exact (D (W2 κ p) BW).map_smul (p : W2 κ p) x
  have hmem :
      (p : W2 κ p) • D (W2 κ p) BW x ∈ LinearMap.ker (kaehlerRed κ p hpush) := hD ▸ hy
  have hsub : (⟨D (W2 κ p) BW y.1, hy⟩ : LinearMap.ker (kaehlerRed κ p hpush)) =
      ⟨(p : W2 κ p) • D (W2 κ p) BW x, hmem⟩ := Subtype.ext hD
  rw [hsub, divPΩ_apply_p_smul, kaehlerRed_D, hx]

end DivP

/-! ### 3. `W2FrobTwist`, existence, and étale restriction of Frobenius lifts -/

private lemma add_pow_prime_of_algebra (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    {B : Type u} [CommRing B] [Algebra κ B] (a b : B) :
    (a + b) ^ p = a ^ p + b ^ p := by
  by_cases hB : Nontrivial B
  · have : CharP B p := charP_of_injective_algebraMap (algebraMap κ B).injective p
    exact (frobenius B p).map_add a b
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hB
    exact Subsingleton.elim _ _

section FrobLift

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

/-- Carrier for the `W2 κ p`-Frobenius twist of a `W2 κ p`-algebra `BW`: identical as a ring
to `BW`, with `W2 κ p`-algebra structure twisted by `(w2FrobEquiv κ p).symm`. -/
@[ext]
structure W2FrobTwist (κ : Type u) (p : ℕ) (BW : Type u) where
  /-- The underlying element of `BW`. -/
  val : BW

namespace W2FrobTwist

variable {κ p} {BW : Type u}

/-- Commutative ring structure on `W2FrobTwist κ p BW`, transported from `BW`. -/
instance instCommRing [CommRing BW] : CommRing (W2FrobTwist κ p BW) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc _ _ _ := W2FrobTwist.ext (add_assoc _ _ _)
  zero_add _ := W2FrobTwist.ext (zero_add _)
  add_zero _ := W2FrobTwist.ext (add_zero _)
  nsmul_zero _ := W2FrobTwist.ext (zero_smul ℕ _)
  nsmul_succ n _ := W2FrobTwist.ext (succ_nsmul _ n)
  neg_add_cancel _ := W2FrobTwist.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := W2FrobTwist.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := W2FrobTwist.ext (zero_smul ℤ _)
  zsmul_succ' n _ := W2FrobTwist.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := W2FrobTwist.ext (SubNegMonoid.zsmul_neg' n _)
  add_comm _ _ := W2FrobTwist.ext (add_comm _ _)
  left_distrib _ _ _ := W2FrobTwist.ext (mul_add _ _ _)
  right_distrib _ _ _ := W2FrobTwist.ext (add_mul _ _ _)
  zero_mul _ := W2FrobTwist.ext (zero_mul _)
  mul_zero _ := W2FrobTwist.ext (mul_zero _)
  mul_assoc _ _ _ := W2FrobTwist.ext (mul_assoc _ _ _)
  one_mul _ := W2FrobTwist.ext (one_mul _)
  mul_one _ := W2FrobTwist.ext (mul_one _)
  mul_comm _ _ := W2FrobTwist.ext (mul_comm _ _)
  npow_zero _ := W2FrobTwist.ext (pow_zero _)
  npow_succ n _ := W2FrobTwist.ext (pow_succ _ n)
  natCast_zero := W2FrobTwist.ext Nat.cast_zero
  natCast_succ n := W2FrobTwist.ext (Nat.cast_succ n)
  intCast_ofNat n := W2FrobTwist.ext (Int.cast_natCast n)
  intCast_negSucc n := W2FrobTwist.ext (Int.cast_negSucc n)

/-- The underlying ring isomorphism `W2FrobTwist κ p BW ≃+* BW`. -/
def toRingEquiv (κ : Type u) (p : ℕ) (BW : Type u) [CommRing BW] :
    W2FrobTwist κ p BW ≃+* BW where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Evaluating `W2FrobTwist.toRingEquiv` returns the underlying element `.val`. -/
@[simp] lemma toRingEquiv_apply (κ : Type u) (p : ℕ) {BW : Type u} [CommRing BW]
    (x : W2FrobTwist κ p BW) :
    toRingEquiv κ p BW x = x.val := rfl

/-- The inverse of `W2FrobTwist.toRingEquiv` wraps an element via `W2FrobTwist.mk`. -/
@[simp] lemma toRingEquiv_symm_apply (κ : Type u) (p : ℕ) {BW : Type u} [CommRing BW] (x : BW) :
    (toRingEquiv κ p BW).symm x = ⟨x⟩ := rfl

/-- `W2 κ p`-algebra structure on `W2FrobTwist κ p BW` twisted by `(w2FrobEquiv κ p).symm`. -/
noncomputable instance instAlgebra [CommRing BW] [Algebra (W2 κ p) BW] :
    Algebra (W2 κ p) (W2FrobTwist κ p BW) :=
  ((toRingEquiv κ p BW).symm.toRingHom.comp
    ((algebraMap (W2 κ p) BW).comp (w2FrobEquiv κ p).symm.toRingHom)).toAlgebra

/-- Underlying `BW`-value of the twisted structure map
`algebraMap (W2 κ p) (W2FrobTwist κ p BW)`. -/
@[simp] lemma val_algebraMap [CommRing BW] [Algebra (W2 κ p) BW] (w : W2 κ p) :
    (algebraMap (W2 κ p) (W2FrobTwist κ p BW) w).val =
      algebraMap (W2 κ p) BW ((w2FrobEquiv κ p).symm w) := rfl

/-- The `W2 κ p`-Frobenius twist of a smooth `W2 κ p`-algebra is smooth over `W2 κ p`. -/
lemma smooth [CommRing BW] [Algebra (W2 κ p) BW] [Algebra.Smooth (W2 κ p) BW] :
    Algebra.Smooth (W2 κ p) (W2FrobTwist κ p BW) := by
  rw [← RingHom.smooth_algebraMap]
  have hB : (algebraMap (W2 κ p) BW).Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  have h1 : ((algebraMap (W2 κ p) BW).comp (w2FrobEquiv κ p).symm.toRingHom).Smooth :=
    RingHom.Smooth.respectsIso.right _ _ hB
  exact RingHom.Smooth.respectsIso.left _ _ h1

/-- Functoriality of `W2FrobTwist` on `W2 κ p`-algebra homomorphisms. -/
def map {BW₁ BW₂ : Type u} [CommRing BW₁] [CommRing BW₂]
    [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂] (ρ : BW₁ →ₐ[W2 κ p] BW₂) :
    W2FrobTwist κ p BW₁ →ₐ[W2 κ p] W2FrobTwist κ p BW₂ where
  toFun x := ⟨ρ x.val⟩
  map_one' := W2FrobTwist.ext (map_one ρ)
  map_mul' _ _ := W2FrobTwist.ext (map_mul ρ _ _)
  map_zero' := W2FrobTwist.ext (map_zero ρ)
  map_add' _ _ := W2FrobTwist.ext (map_add ρ _ _)
  commutes' w := W2FrobTwist.ext (ρ.commutes ((w2FrobEquiv κ p).symm w))

/-- Underlying `BW₂`-value of `W2FrobTwist.map ρ x`. -/
@[simp] lemma map_val {BW₁ BW₂ : Type u} [CommRing BW₁] [CommRing BW₂]
    [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂] (ρ : BW₁ →ₐ[W2 κ p] BW₂)
    (x : W2FrobTwist κ p BW₁) :
    (map ρ x).val = ρ x.val := rfl

/-- `W2FrobTwist.map` sends the identity algebra homomorphism to the identity. -/
@[simp] lemma map_id [CommRing BW] [Algebra (W2 κ p) BW] :
    map (κ := κ) (p := p) (AlgHom.id (W2 κ p) BW) =
      AlgHom.id (W2 κ p) (W2FrobTwist κ p BW) := by
  ext x
  rfl

/-- `W2FrobTwist.map` is functorial with respect to composition of algebra homomorphisms. -/
@[simp] lemma map_comp {BW₁ BW₂ BW₃ : Type u} [CommRing BW₁] [CommRing BW₂] [CommRing BW₃]
    [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂] [Algebra (W2 κ p) BW₃]
    (ρ₂ : BW₂ →ₐ[W2 κ p] BW₃) (ρ₁ : BW₁ →ₐ[W2 κ p] BW₂) :
    map (κ := κ) (p := p) (ρ₂.comp ρ₁) = (map ρ₂).comp (map ρ₁) := by
  ext x
  rfl

/-- `W2FrobTwist.map` preserves étale `W2 κ p`-algebra homomorphisms. -/
lemma map_etale {BW₁ BW₂ : Type u} [CommRing BW₁] [CommRing BW₂]
    [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂] (ρ : BW₁ →ₐ[W2 κ p] BW₂)
    (hρ : ρ.toRingHom.Etale) : (map ρ).toRingHom.Etale := by
  have hcomp : (map ρ).toRingHom =
      (toRingEquiv κ p BW₂).symm.toRingHom.comp
        (ρ.toRingHom.comp (toRingEquiv κ p BW₁).toRingHom) :=
    RingHom.ext fun _ ↦ rfl
  rw [hcomp]
  exact RingHom.Etale.respectsIso.left _ _ (RingHom.Etale.respectsIso.right _ _ hρ)

end W2FrobTwist

/-- A lift of the relative Frobenius morphism `relFrob κ p B : FrobTwist κ p B →ₐ[κ] B`
to a `W2 κ p`-algebra homomorphism `W2FrobTwist κ p BW →ₐ[W2 κ p] BW`. -/
@[ext]
structure FrobLift (BW B : Type u) [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra BW B] where
  /-- The underlying `W2 κ p`-algebra homomorphism. -/
  toAlgHom : W2FrobTwist κ p BW →ₐ[W2 κ p] BW
  /-- Compatibility with the `p`-th power modulo `p`. -/
  mod_p : ∀ x : BW, algebraMap BW B (toAlgHom ⟨x⟩) = (algebraMap BW B x) ^ p

/-- Existence of a Frobenius lift for any smooth `W2 κ p`-algebra `BW` lifting `B`. -/
theorem nonempty_frobLift {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    Nonempty (FrobLift κ p BW B) := by
  let : Algebra (W2 κ p) κ := w2AlgebraField κ p
  let : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
  have : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (W2 κ p) BW B := hpush.choose
  have : Algebra.IsPushout (W2 κ p) κ BW B := hpush.choose_spec
  have : Algebra.Smooth (W2 κ p) (W2FrobTwist κ p BW) := W2FrobTwist.smooth
  have : Algebra.FormallySmooth (W2 κ p) (W2FrobTwist κ p BW) := inferInstance
  let πB : BW →ₐ[W2 κ p] B := IsScalarTower.toAlgHom (W2 κ p) BW B
  let F₀ : W2FrobTwist κ p BW →ₐ[W2 κ p] B :=
    { toFun := fun x ↦ (algebraMap BW B x.val) ^ p
      map_one' := by change (algebraMap BW B 1) ^ p = 1; rw [map_one, one_pow]
      map_mul' := fun x y ↦ by
        change (algebraMap BW B (x.val * y.val)) ^ p = _
        rw [map_mul, mul_pow]
      map_zero' := by
        change (algebraMap BW B 0) ^ p = 0
        rw [map_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' := fun x y ↦ by
        change (algebraMap BW B (x.val + y.val)) ^ p = _
        rw [map_add, add_pow_prime_of_algebra κ p]
      commutes' := fun w ↦ by
        change (algebraMap BW B (algebraMap (W2 κ p) BW ((w2FrobEquiv κ p).symm w))) ^ p =
          algebraMap κ B (w2ToRing p κ w)
        rw [← IsScalarTower.algebraMap_apply (W2 κ p) BW B,
          IsScalarTower.algebraMap_apply (W2 κ p) κ B]
        change (algebraMap κ B (w2ToRing p κ ((w2FrobEquiv κ p).symm w))) ^ p = _
        rw [w2ToRing_w2FrobEquiv_symm, ← map_pow]
        exact congrArg (algebraMap κ B) (frobenius_apply_frobeniusEquiv_symm κ p _) }
  have hsurj : Function.Surjective πB := algebraMap_surjective_of_isPushout κ p hpush
  have hnil : IsNilpotent (RingHom.ker πB.toRingHom) :=
    ⟨2, ker_algebraMap_sq_eq_bot κ p hpush⟩
  let FW := Algebra.FormallySmooth.liftOfSurjective F₀ πB hsurj hnil
  exact ⟨⟨FW, fun x ↦
    Algebra.FormallySmooth.liftOfSurjective_apply F₀ πB hsurj hnil ⟨x⟩⟩⟩

/-- Unique restriction of a Frobenius lift along an étale `W2 κ p`-algebra map
`ρ : BW₁ →ₐ[W2 κ p] BW₂` compatible with `ρ_κ : B₁ →ₐ[κ] B₂`. -/
theorem existsUnique_restrictFrobLift
    {BW₁ BW₂ B₁ B₂ : Type u} [CommRing BW₁] [CommRing BW₂] [CommRing B₁]
    [CommRing B₂] [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂]
    [Algebra κ B₁] [Algebra κ B₂] [Algebra BW₁ B₁] [Algebra BW₂ B₂]
    [Algebra.Smooth (W2 κ p) BW₂] (hpush₂ : IsW2Lift κ p BW₂ B₂)
    (ρ : BW₁ →ₐ[W2 κ p] BW₂) (hρ : ρ.toRingHom.Etale) (ρ_κ : B₁ →ₐ[κ] B₂)
    (hcomm : ∀ x : BW₁, algebraMap BW₂ B₂ (ρ x) = ρ_κ (algebraMap BW₁ B₁ x))
    (FW₁ : FrobLift κ p BW₁ B₁) :
    ∃! FW₂ : FrobLift κ p BW₂ B₂,
      ∀ x : W2FrobTwist κ p BW₁,
        FW₂.toAlgHom (W2FrobTwist.map ρ x) = ρ (FW₁.toAlgHom x) := by
  let : Algebra (W2 κ p) κ := w2AlgebraField κ p
  let : Algebra (W2 κ p) B₂ := ((algebraMap κ B₂).comp (w2ToRing p κ)).toAlgebra
  have : IsScalarTower (W2 κ p) κ B₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (W2 κ p) BW₂ B₂ := hpush₂.choose
  have : Algebra.IsPushout (W2 κ p) κ BW₂ B₂ := hpush₂.choose_spec
  let : Algebra (W2FrobTwist κ p BW₁) (W2FrobTwist κ p BW₂) :=
    (W2FrobTwist.map ρ).toRingHom.toAlgebra
  have : Algebra.Etale (W2FrobTwist κ p BW₁) (W2FrobTwist κ p BW₂) :=
    RingHom.etale_algebraMap.mp (W2FrobTwist.map_etale ρ hρ)
  have : Algebra.FormallySmooth (W2FrobTwist κ p BW₁) (W2FrobTwist κ p BW₂) := inferInstance
  have : Algebra.FormallyUnramified (W2FrobTwist κ p BW₁) (W2FrobTwist κ p BW₂) :=
    inferInstance
  let : Algebra (W2FrobTwist κ p BW₁) BW₂ := (ρ.comp FW₁.toAlgHom).toRingHom.toAlgebra
  let : Algebra (W2FrobTwist κ p BW₁) B₂ :=
    ((algebraMap BW₂ B₂).comp (ρ.comp FW₁.toAlgHom).toRingHom).toAlgebra
  let π₂ : BW₂ →ₐ[W2FrobTwist κ p BW₁] B₂ :=
    { toRingHom := algebraMap BW₂ B₂
      commutes' := fun _ ↦ rfl }
  let F₀₂ : W2FrobTwist κ p BW₂ →ₐ[W2FrobTwist κ p BW₁] B₂ :=
    { toFun := fun x ↦ (algebraMap BW₂ B₂ x.val) ^ p
      map_one' := by change (algebraMap BW₂ B₂ 1) ^ p = 1; rw [map_one, one_pow]
      map_mul' := fun x y ↦ by
        change (algebraMap BW₂ B₂ (x.val * y.val)) ^ p = _
        rw [map_mul, mul_pow]
      map_zero' := by
        change (algebraMap BW₂ B₂ 0) ^ p = 0
        rw [map_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' := fun x y ↦ by
        change (algebraMap BW₂ B₂ (x.val + y.val)) ^ p = _
        rw [map_add, add_pow_prime_of_algebra κ p]
      commutes' := fun x ↦ by
        change (algebraMap BW₂ B₂ (ρ x.val)) ^ p =
          algebraMap BW₂ B₂ (ρ (FW₁.toAlgHom x))
        rw [hcomm, hcomm, FW₁.mod_p, map_pow] }
  have hsurj : Function.Surjective π₂ := algebraMap_surjective_of_isPushout κ p hpush₂
  have hnil : IsNilpotent (RingHom.ker π₂.toRingHom) :=
    ⟨2, ker_algebraMap_sq_eq_bot κ p hpush₂⟩
  let g := Algebra.FormallySmooth.liftOfSurjective F₀₂ π₂ hsurj hnil
  let FW₂Alg : W2FrobTwist κ p BW₂ →ₐ[W2 κ p] BW₂ :=
    { toRingHom := g.toRingHom
      commutes' := fun w ↦ by
        have hw : algebraMap (W2 κ p) (W2FrobTwist κ p BW₂) w =
            W2FrobTwist.map ρ (algebraMap (W2 κ p) (W2FrobTwist κ p BW₁) w) :=
          ((W2FrobTwist.map ρ).commutes w).symm
        rw [hw]
        change g (algebraMap (W2FrobTwist κ p BW₁) (W2FrobTwist κ p BW₂) _) = _
        rw [g.commutes]
        change ρ (FW₁.toAlgHom (algebraMap (W2 κ p) (W2FrobTwist κ p BW₁) w)) = _
        rw [FW₁.toAlgHom.commutes, ρ.commutes] }
  refine ⟨⟨FW₂Alg, fun x ↦
    Algebra.FormallySmooth.liftOfSurjective_apply F₀₂ π₂ hsurj hnil ⟨x⟩⟩,
    fun x ↦ g.commutes x, ?_⟩
  intro FW' hF'
  ext x
  let g' : W2FrobTwist κ p BW₂ →ₐ[W2FrobTwist κ p BW₁] BW₂ :=
    { toRingHom := FW'.toAlgHom.toRingHom
      commutes' := hF' }
  have heq : g' = g :=
    Algebra.FormallyUnramified.ext' (algebraMap BW₂ B₂) hnil g' g fun y ↦ by
      change algebraMap BW₂ B₂ (FW'.toAlgHom y) = π₂ (g y)
      rw [FW'.mod_p]
      exact (Algebra.FormallySmooth.liftOfSurjective_apply F₀₂ π₂ hsurj hnil y).symm
  exact AlgHom.congr_fun heq x

/-- Canonical restricted Frobenius lift along an étale `W2 κ p`-algebra map. -/
noncomputable def restrictFrobLift
    {BW₁ BW₂ B₁ B₂ : Type u} [CommRing BW₁] [CommRing BW₂] [CommRing B₁]
    [CommRing B₂] [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂]
    [Algebra κ B₁] [Algebra κ B₂] [Algebra BW₁ B₁] [Algebra BW₂ B₂]
    [Algebra.Smooth (W2 κ p) BW₂] (hpush₂ : IsW2Lift κ p BW₂ B₂)
    (ρ : BW₁ →ₐ[W2 κ p] BW₂) (hρ : ρ.toRingHom.Etale) (ρ_κ : B₁ →ₐ[κ] B₂)
    (hcomm : ∀ x : BW₁, algebraMap BW₂ B₂ (ρ x) = ρ_κ (algebraMap BW₁ B₁ x))
    (FW₁ : FrobLift κ p BW₁ B₁) : FrobLift κ p BW₂ B₂ :=
  Classical.choose (existsUnique_restrictFrobLift κ p hpush₂ ρ hρ ρ_κ hcomm FW₁)

/-- `restrictFrobLift` commutes with `W2FrobTwist.map ρ` and `ρ`. -/
lemma restrictFrobLift_spec
    {BW₁ BW₂ B₁ B₂ : Type u} [CommRing BW₁] [CommRing BW₂] [CommRing B₁]
    [CommRing B₂] [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂]
    [Algebra κ B₁] [Algebra κ B₂] [Algebra BW₁ B₁] [Algebra BW₂ B₂]
    [Algebra.Smooth (W2 κ p) BW₂] (hpush₂ : IsW2Lift κ p BW₂ B₂)
    (ρ : BW₁ →ₐ[W2 κ p] BW₂) (hρ : ρ.toRingHom.Etale) (ρ_κ : B₁ →ₐ[κ] B₂)
    (hcomm : ∀ x : BW₁, algebraMap BW₂ B₂ (ρ x) = ρ_κ (algebraMap BW₁ B₁ x))
    (FW₁ : FrobLift κ p BW₁ B₁) (x : W2FrobTwist κ p BW₁) :
    (restrictFrobLift κ p hpush₂ ρ hρ ρ_κ hcomm FW₁).toAlgHom (W2FrobTwist.map ρ x) =
      ρ (FW₁.toAlgHom x) :=
  (Classical.choose_spec (existsUnique_restrictFrobLift κ p hpush₂ ρ hρ ρ_κ hcomm FW₁)).1 x

/-- Uniqueness of the restricted Frobenius lift along an étale map `ρ`. -/
lemma restrictFrobLift_unique
    {BW₁ BW₂ B₁ B₂ : Type u} [CommRing BW₁] [CommRing BW₂] [CommRing B₁]
    [CommRing B₂] [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂]
    [Algebra κ B₁] [Algebra κ B₂] [Algebra BW₁ B₁] [Algebra BW₂ B₂]
    [Algebra.Smooth (W2 κ p) BW₂] (hpush₂ : IsW2Lift κ p BW₂ B₂)
    (ρ : BW₁ →ₐ[W2 κ p] BW₂) (hρ : ρ.toRingHom.Etale) (ρ_κ : B₁ →ₐ[κ] B₂)
    (hcomm : ∀ x : BW₁, algebraMap BW₂ B₂ (ρ x) = ρ_κ (algebraMap BW₁ B₁ x))
    (FW₁ : FrobLift κ p BW₁ B₁) (FW₂ : FrobLift κ p BW₂ B₂)
    (hF₂ : ∀ x : W2FrobTwist κ p BW₁,
      FW₂.toAlgHom (W2FrobTwist.map ρ x) = ρ (FW₁.toAlgHom x)) :
    FW₂ = restrictFrobLift κ p hpush₂ ρ hρ ρ_κ hcomm FW₁ :=
  (Classical.choose_spec
    (existsUnique_restrictFrobLift κ p hpush₂ ρ hρ ρ_κ hcomm FW₁)).2 FW₂ hF₂

/-- Non-vacuity witness over `ZMod 2`: `W2 (ZMod 2) 2` and its Witt Frobenius twist are
nontrivial, and `(W2 (ZMod 2) 2, ZMod 2)` is a smooth `W2 (ZMod 2) 2`-lift admitting a local
Frobenius lift. -/
theorem nontrivial_w2Lift_and_frobLift_zmod_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Algebra (W2 (ZMod 2) 2) (ZMod 2) := w2AlgebraField (ZMod 2) 2
    Nontrivial (W2 (ZMod 2) 2) ∧
      Nontrivial (W2FrobTwist (ZMod 2) 2 (W2 (ZMod 2) 2)) ∧
      IsW2Lift (ZMod 2) 2 (W2 (ZMod 2) 2) (ZMod 2) ∧
      Nonempty (FrobLift (ZMod 2) 2 (W2 (ZMod 2) 2) (ZMod 2)) := by
  intro _ _
  have hntW : Nontrivial (W2 (ZMod 2) 2) :=
    ⟨0, 1, fun h ↦ by
      have h01 := congrArg (w2ToRing 2 (ZMod 2)) h
      simp at h01⟩
  have hntTw : Nontrivial (W2FrobTwist (ZMod 2) 2 (W2 (ZMod 2) 2)) :=
    (W2FrobTwist.toRingEquiv (ZMod 2) 2 (W2 (ZMod 2) 2)).symm.injective.nontrivial
  have hlift : IsW2Lift (ZMod 2) 2 (W2 (ZMod 2) 2) (ZMod 2) :=
    ⟨IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
      ⟨.of_equiv (Algebra.TensorProduct.rid (W2 (ZMod 2) 2) (ZMod 2) (ZMod 2)).toLinearEquiv
        fun _ ↦ by simp [Algebra.smul_def]⟩⟩
  exact ⟨hntW, hntTw, hlift, nonempty_frobLift (ZMod 2) 2 hlift⟩

/-- Negative witness over `ZMod 2`: `(W2 (ZMod 2) 2, Polynomial (ZMod 2))` is not a
`W2 (ZMod 2) 2`-lift (with `W2 (ZMod 2) 2` acting via reduction modulo `2` into constant
polynomials), showing `IsW2Lift` is not tautologically satisfied. -/
theorem not_isW2Lift_zmod_two_poly :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Algebra (W2 (ZMod 2) 2) (Polynomial (ZMod 2)) :=
      ((algebraMap (ZMod 2) (Polynomial (ZMod 2))).comp (w2ToRing 2 (ZMod 2))).toAlgebra
    ¬ IsW2Lift (ZMod 2) 2 (W2 (ZMod 2) 2) (Polynomial (ZMod 2)) := by
  intro _ _ hlift
  obtain ⟨w, hw⟩ := algebraMap_surjective_of_isPushout (ZMod 2) 2 hlift Polynomial.X
  have hc := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 1) hw
  change (Polynomial.C (w2ToRing 2 (ZMod 2) w)).coeff 1 =
    (Polynomial.X : Polynomial (ZMod 2)).coeff 1 at hc
  simp at hc

end FrobLift

end AlgebraicGeometry.Cohomology.WittLift
