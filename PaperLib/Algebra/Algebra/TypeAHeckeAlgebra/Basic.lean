/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
public import TauCeti.Algebra.TypeAHeckeAlgebra.Complement
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic

import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Functorial Ring Change, Scalar Characters, and Structural Symmetries of Type-A Hecke Algebras

This module develops functorial base-ring change, the finite index and sign scalar characters across
braids, reduced-word basis elements `Tw`, and parabolic `q`-symmetrizers `parabolicEigenSum`, the
four structural symmetries (`reverse`, `complementEquiv`, `paramInvEquiv`, `strandReflect`), and
low-strand commutativity (`n ≤ 2`) for `TauCeti.TypeAHeckeAlgebra R q n`.

## Main declarations

* `PaperLib.TypeAHeckeAlgebra.ringHom_ext`, `PaperLib.TypeAHeckeAlgebra.mapRingHom`,
  `PaperLib.TypeAHeckeAlgebra.congrParam`, `PaperLib.TypeAHeckeAlgebra.mapRingEquiv`: generator
  extensionality, functorial ring change, parameter congruence, and ring-isomorphism transport.
* `PaperLib.TypeAHeckeAlgebra.indexCharacter`, `PaperLib.TypeAHeckeAlgebra.signCharacter`,
  `PaperLib.TypeAHeckeAlgebra.signCharacter_parabolicEigenSum_q_eq_zero`,
  `PaperLib.TypeAHeckeAlgebra.indexCharacter_parabolicEigenSum_neg_inv_eq_zero`: finite scalar
  characters and their braid, reduced-word, and parabolic evaluations.
* `PaperLib.TypeAHeckeAlgebra.reverse`, `PaperLib.TypeAHeckeAlgebra.complementEquiv`,
  `PaperLib.TypeAHeckeAlgebra.paramInvEquiv`, `PaperLib.TypeAHeckeAlgebra.strandReflect`,
  `PaperLib.TypeAHeckeAlgebra.mul_comm_of_le_two`: structural symmetries and `n ≤ 2`
  commutativity.
-/

public section

namespace PaperLib

namespace TypeAHeckeAlgebra

open CoxeterSystem MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra

/-! ### 1. Generator extensionality, functorial ring change, and parameter congruence -/

section RingChange

variable {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]

/-- Two ring homomorphisms out of `TypeAHeckeAlgebra R q n` agreeing on scalars and `T q i` are
equal. -/
theorem ringHom_ext {A : Type*} [Semiring A] {q : Rˣ} {n : ℕ}
    {φ ψ : TypeAHeckeAlgebra R q n →+* A}
    (hscalar : ∀ r : R, φ (algebraMap R (TypeAHeckeAlgebra R q n) r) =
      ψ (algebraMap R (TypeAHeckeAlgebra R q n) r))
    (hT : ∀ i : Fin (n - 1), φ (T q i) = ψ (T q i)) : φ = ψ := by
  ext x
  have hx : x ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact hT i
  | algebraMap r => exact hscalar r
  | add _ _ _ _ ha hb => simp [map_add, ha, hb]
  | mul _ _ _ _ ha hb => simp [map_mul, ha, hb]

private theorem map_sub_inv_unit (f : R →+* S) (q : Rˣ) :
    f ((q : R) - ↑q⁻¹) = (Units.map (f : R →* S) q : S) - ↑(Units.map (f : R →* S) q)⁻¹ := by
  rw [map_sub, Units.coe_map, Units.coe_map_inv, MonoidHom.coe_ofClass]

/-- Functorial base-ring change along `f : R →+* S`, sending `T q i` to
`T (Units.map (f : R →* S) q) i` and acting by `f` on scalars. -/
def mapRingHom (f : R →+* S) {q : Rˣ} {n : ℕ} :
    TypeAHeckeAlgebra R q n →+* TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n :=
  let _ := Algebra.compHom (TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n) f
  (lift (R := R) (q := q) (A := TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n)
    (fun i ↦ T (Units.map (f : R →* S) q) i)
    (fun i ↦ by rw [T_mul_self, Algebra.smul_def, Algebra.smul_def,
      Algebra.compHom_algebraMap_apply, map_sub_inv_unit])
    (fun h ↦ T_braid (Or.inl h)) (fun h ↦ (commute_T (Or.inl h)).eq)).toRingHom

/-- `mapRingHom f` sends each generator `T q i` to `T (Units.map (f : R →* S) q) i`. -/
@[simp, grind =] theorem mapRingHom_T (f : R →+* S) {q : Rˣ} {n : ℕ} (i : Fin (n - 1)) :
    mapRingHom f (T q i) = T (Units.map (f : R →* S) q) i := by
  let _ := Algebra.compHom (TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n) f
  exact lift_T (R := R) (q := q) (A := TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n) _ _ _ _ i

/-- `mapRingHom f` acts on embedded scalars via `f`. -/
@[simp, grind =] theorem mapRingHom_algebraMap (f : R →+* S) {q : Rˣ} {n : ℕ} (r : R) :
    mapRingHom f (algebraMap R (TypeAHeckeAlgebra R q n) r) =
      algebraMap S (TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n) (f r) := by
  let _ := Algebra.compHom (TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n) f
  exact (lift (R := R) (q := q) (A := TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n)
    (fun i ↦ T (Units.map (f : R →* S) q) i) _ _ _).commutes r

/-- `mapRingHom f` is `f`-semilinear with respect to scalar multiplication. -/
@[simp, grind =] theorem mapRingHom_smul (f : R →+* S) {q : Rˣ} {n : ℕ} (r : R)
    (x : TypeAHeckeAlgebra R q n) : mapRingHom f (r • x) = f r • mapRingHom f x := by
  rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, Algebra.smul_def]

/-- Functorial identity law `mapRingHom (RingHom.id R) = RingHom.id _`. -/
@[simp] theorem mapRingHom_id {q : Rˣ} {n : ℕ} :
    mapRingHom (RingHom.id R) (q := q) (n := n) = RingHom.id (TypeAHeckeAlgebra R q n) :=
  ringHom_ext (fun r ↦ (mapRingHom_algebraMap (RingHom.id R) r).trans rfl)
    (fun i ↦ mapRingHom_T (RingHom.id R) i)

/-- Pointwise identity law: `mapRingHom (RingHom.id R)` fixes every element. -/
@[grind =] theorem mapRingHom_id_apply {q : Rˣ} {n : ℕ} (x : TypeAHeckeAlgebra R q n) :
    mapRingHom (RingHom.id R) x = x := DFunLike.congr_fun (mapRingHom_id (q := q) (n := n)) x

/-- Functorial composition law `mapRingHom (g.comp f) = (mapRingHom g).comp (mapRingHom f)`. -/
theorem mapRingHom_comp (g : S →+* U) (f : R →+* S) {q : Rˣ} {n : ℕ} :
    mapRingHom (g.comp f) (q := q) (n := n) = (mapRingHom g).comp (mapRingHom f) :=
  ringHom_ext
    (fun r ↦ by change mapRingHom (g.comp f) _ = mapRingHom g (mapRingHom f _)
                rw [mapRingHom_algebraMap, mapRingHom_algebraMap, mapRingHom_algebraMap]; rfl)
    (fun i ↦ by change mapRingHom (g.comp f) (T q i) = mapRingHom g (mapRingHom f (T q i))
                rw [mapRingHom_T, mapRingHom_T, mapRingHom_T]; rfl)

/-- Pointwise functorial composition of `mapRingHom`: applying `mapRingHom f` then `mapRingHom g`
equals `mapRingHom (g.comp f)`. -/
@[simp, grind =] theorem mapRingHom_mapRingHom (g : S →+* U) (f : R →+* S) {q : Rˣ} {n : ℕ}
    (x : TypeAHeckeAlgebra R q n) : mapRingHom g (mapRingHom f x) = mapRingHom (g.comp f) x :=
  (DFunLike.congr_fun (mapRingHom_comp g f) x).symm

/-- `mapRingHom f` intertwines the prefix tower inclusions `strandIncl`. -/
@[simp, grind =] theorem mapRingHom_strandIncl (f : R →+* S) {q : Rˣ} {n : ℕ}
    (x : TypeAHeckeAlgebra R q n) : mapRingHom f (strandIncl R q n x) =
      strandIncl S (Units.map (f : R →* S) q) n (mapRingHom f x) :=
  RingHom.congr_fun (ringHom_ext (φ := (mapRingHom f).comp (strandIncl R q n).toRingHom)
    (ψ := (strandIncl S (Units.map (f : R →* S) q) n).toRingHom.comp (mapRingHom f))
    (fun r ↦ by simp) (fun i ↦ by simp)) x

/-- `mapRingHom f` intertwines the braid group representation `braidHom`. -/
@[simp, grind =] theorem mapRingHom_braidHom (f : R →+* S) {q : Rˣ} {n : ℕ} (b : BraidGroup n) :
    mapRingHom f (braidHom R q n b) = (braidHom S (Units.map (f : R →* S) q) n b :
      TypeAHeckeAlgebra S (Units.map (f : R →* S) q) n) := by
  have hb : (Units.map ((mapRingHom (q := q) (n := n) f :
      TypeAHeckeAlgebra R q n →+* _) : TypeAHeckeAlgebra R q n →* _)).comp (braidHom R q n) =
        braidHom S (Units.map (f : R →* S) q) n := BraidGroup.hom_ext fun i ↦ Units.ext <| by simp
  exact congrArg Units.val (DFunLike.congr_fun hb b)

/-- `mapRingHom f` transports every reduced-word basis element `Tw q cs w`. -/
@[simp, grind =] theorem mapRingHom_Tw (f : R →+* S) {q : Rˣ} {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    mapRingHom f (Tw q cs w) = Tw (Units.map (f : R →* S) q) cs w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [Tw_wordProd cs hω, Tw_wordProd cs hω, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ mapRingHom_T f i)

/-- Canonical `R`-algebra parameter-congruence equivalence induced by `h : q₁ = q₂`. -/
def congrParam {q₁ q₂ : Rˣ} {n : ℕ} (h : q₁ = q₂) :
    TypeAHeckeAlgebra R q₁ n ≃ₐ[R] TypeAHeckeAlgebra R q₂ n :=
  AlgEquiv.ofAlgHom
    (lift (fun i ↦ T q₂ i) (fun i ↦ by rw [h, T_mul_self])
      (fun hadj ↦ T_braid (Or.inl hadj)) (fun hdist ↦ (commute_T (Or.inl hdist)).eq))
    (lift (fun i ↦ T q₁ i) (fun i ↦ by rw [← h, T_mul_self])
      (fun hadj ↦ T_braid (Or.inl hadj)) (fun hdist ↦ (commute_T (Or.inl hdist)).eq))
    (hom_ext fun i ↦ by simp) (hom_ext fun i ↦ by simp)

/-- `congrParam h` sends each generator `T q₁ i` to `T q₂ i`. -/
@[simp, grind =] theorem congrParam_T {q₁ q₂ : Rˣ} {n : ℕ} (h : q₁ = q₂) (i : Fin (n - 1)) :
    congrParam h (T q₁ i) = T q₂ i := lift_T _ _ _ _ i

/-- The inverse of `congrParam h` is `congrParam h.symm`. -/
@[simp] theorem congrParam_symm {q₁ q₂ : Rˣ} {n : ℕ} (h : q₁ = q₂) :
    (congrParam (n := n) h).symm = congrParam h.symm := by rfl

/-- `(congrParam h).symm` sends each generator `T q₂ i` back to `T q₁ i`. -/
@[grind =] theorem congrParam_symm_T {q₁ q₂ : Rˣ} {n : ℕ} (h : q₁ = q₂) (i : Fin (n - 1)) :
    (congrParam h).symm (T q₂ i) = T q₁ i := lift_T _ _ _ _ i

/-- `congrParam` along reflexivity is the identity `AlgEquiv`. -/
@[simp] theorem congrParam_refl (q : Rˣ) (n : ℕ) :
    congrParam (rfl : q = q) = AlgEquiv.refl (A₁ := TypeAHeckeAlgebra R q n) :=
  AlgEquiv.coe_toAlgHom_injective (hom_ext fun i ↦ congrParam_T rfl i)

/-- Transitivity of `congrParam`. -/
theorem congrParam_trans {q₁ q₂ q₃ : Rˣ} {n : ℕ} (h₁ : q₁ = q₂) (h₂ : q₂ = q₃) :
    congrParam (n := n) (h₁.trans h₂) = (congrParam h₁).trans (congrParam h₂) :=
  AlgEquiv.coe_toAlgHom_injective (hom_ext fun i ↦ by simp)

/-- Underlying ring homomorphism of `TauCeti.TypeAHeckeAlgebra.map` equals
`mapRingHom (algebraMap R S)`. -/
theorem toRingHom_map [Algebra R S] {q : Rˣ} {n : ℕ} :
    (map (q' := Units.map (algebraMap R S : R →* S) q) n
        (by rw [Units.coe_map, MonoidHom.coe_ofClass])).toRingHom = mapRingHom (algebraMap R S) :=
  ringHom_ext
    (fun r ↦ by change map n _ _ = _; rw [AlgHom.commutes, mapRingHom_algebraMap]
                exact IsScalarTower.algebraMap_apply R S _ r)
    (fun i ↦ by change map n _ (T q i) = mapRingHom (algebraMap R S) _; rw [map_T, mapRingHom_T])

/-- Bridge between `TauCeti.TypeAHeckeAlgebra.map` and `congrParam ∘ mapRingHom (algebraMap R S)`.
-/
theorem map_eq_congrParam_mapRingHom [Algebra R S] {q : Rˣ} {q' : Sˣ} {n : ℕ}
    (h : algebraMap R S q = q') (x : TypeAHeckeAlgebra R q n) :
    map n h x = congrParam (Units.ext h) (mapRingHom (algebraMap R S) x) := by
  have hq : Units.map (algebraMap R S : R →* S) q = q' := Units.ext h
  refine DFunLike.congr_fun (ringHom_ext (φ := (map n h).toRingHom)
    (ψ := (congrParam hq).toAlgHom.toRingHom.comp (mapRingHom (algebraMap R S))) ?_ ?_) x
  · intro r; change map n h _ = congrParam hq (mapRingHom (algebraMap R S) _)
    rw [AlgHom.commutes, mapRingHom_algebraMap, AlgEquiv.commutes]
    exact IsScalarTower.algebraMap_apply R S _ r
  · intro i; change map n h (T q i) = congrParam hq (mapRingHom (algebraMap R S) (T q i))
    rw [map_T, mapRingHom_T, congrParam_T]

/-- Functorial ring isomorphism induced by `e : R ≃+* S`, with inverse
`(congrParam _).toRingEquiv.comp (mapRingHom (e.symm : S →+* R))`. -/
def mapRingEquiv (e : R ≃+* S) {q : Rˣ} {n : ℕ} :
    TypeAHeckeAlgebra R q n ≃+*
      TypeAHeckeAlgebra S (Units.map ((e : R →+* S) : R →* S) q) n :=
  let hq : Units.map ((e.symm : S →+* R) : S →* R)
      (Units.map ((e : R →+* S) : R →* S) q) = q := Units.ext (e.symm_apply_apply (q : R))
  let ψ : TypeAHeckeAlgebra S (Units.map ((e : R →+* S) : R →* S) q) n →+*
      TypeAHeckeAlgebra R q n :=
    (congrParam hq).toRingEquiv.toRingHom.comp (mapRingHom (e.symm : S →+* R))
  have hψa (s : S) : ψ (algebraMap S _ s) = algebraMap R _ (e.symm s) :=
    (congrArg (congrParam hq) (mapRingHom_algebraMap (e.symm : S →+* R) s)).trans
      ((congrParam hq).commutes (e.symm s))
  have hψT (i : Fin (n - 1)) : ψ (T (Units.map ((e : R →+* S) : R →* S) q) i) = T q i :=
    (congrArg (congrParam hq) (mapRingHom_T (e.symm : S →+* R) i)).trans (congrParam_T hq i)
  RingEquiv.ofRingHom (mapRingHom (e : R →+* S)) ψ
    (ringHom_ext
      (fun s ↦ by rw [RingHom.comp_apply, hψa, RingHom.id_apply, mapRingHom_algebraMap]; simp)
      (fun i ↦ by rw [RingHom.comp_apply, hψT, RingHom.id_apply, mapRingHom_T]))
    (ringHom_ext
      (fun r ↦ by rw [RingHom.comp_apply, RingHom.id_apply, mapRingHom_algebraMap, hψa]; simp)
      (fun i ↦ by rw [RingHom.comp_apply, RingHom.id_apply, mapRingHom_T, hψT]))

/-- Forward evaluation of `mapRingEquiv e` agrees with `mapRingHom (e : R →+* S)`. -/
@[simp, grind =] theorem mapRingEquiv_apply (e : R ≃+* S) {q : Rˣ} {n : ℕ}
    (x : TypeAHeckeAlgebra R q n) : mapRingEquiv e x = mapRingHom (e : R →+* S) x := by rfl

/-- `mapRingEquiv e` sends each generator `T q i` to `T (Units.map (e : R →* S) q) i`. -/
@[grind =] theorem mapRingEquiv_T (e : R ≃+* S) {q : Rˣ} {n : ℕ} (i : Fin (n - 1)) :
    mapRingEquiv e (T q i) = T (Units.map ((e : R →+* S) : R →* S) q) i :=
  mapRingHom_T (e : R →+* S) i

/-- `mapRingEquiv e` acts on embedded scalars via `e`. -/
@[grind =] theorem mapRingEquiv_algebraMap (e : R ≃+* S) {q : Rˣ} {n : ℕ} (r : R) :
    mapRingEquiv e (algebraMap R (TypeAHeckeAlgebra R q n) r) =
      algebraMap S (TypeAHeckeAlgebra S (Units.map ((e : R →+* S) : R →* S) q) n) (e r) :=
  mapRingHom_algebraMap (e : R →+* S) r

/-- Explicit formula for `(mapRingEquiv e).symm` via `mapRingHom` and `congrParam`. -/
@[grind =] theorem mapRingEquiv_symm_apply (e : R ≃+* S) {q : Rˣ} {n : ℕ}
    (y : TypeAHeckeAlgebra S (Units.map ((e : R →+* S) : R →* S) q) n) :
    (mapRingEquiv e).symm y =
      congrParam (Units.ext (e.symm_apply_apply (q : R))) (mapRingHom (e.symm : S →+* R) y) := by
  rfl

/-- `(mapRingEquiv e).symm` sends each transported generator back to `T q i`. -/
@[simp, grind =] theorem mapRingEquiv_symm_T (e : R ≃+* S) {q : Rˣ} {n : ℕ} (i : Fin (n - 1)) :
    (mapRingEquiv e).symm (T (Units.map ((e : R →+* S) : R →* S) q) i) = T q i := by
  rw [mapRingEquiv_symm_apply, mapRingHom_T, congrParam_T]

end RingChange

/-! ### 2. Finite index and sign scalar characters -/

section ScalarCharacters

/-- The index (trivial) scalar character `χ_+ : TypeAHeckeAlgebra R q n →ₐ[R] R` (`T q i ↦ q`). -/
def indexCharacter (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n →ₐ[R] R :=
  lift (fun _ ↦ (q : R)) (fun _ ↦ by simp [smul_eq_mul, sub_mul]) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The sign (alternating) scalar character `χ_- : TypeAHeckeAlgebra R q n →ₐ[R] R`
(`T q i ↦ -q⁻¹`). -/
def signCharacter (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n →ₐ[R] R :=
  lift (fun _ ↦ -(↑q⁻¹ : R)) (fun _ ↦ by simp [smul_eq_mul, sub_mul]) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Defining formula for `indexCharacter R q n` via `lift`. -/
theorem indexCharacter_def (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    indexCharacter R q n = lift (fun _ ↦ (q : R)) (fun _ ↦ by simp [smul_eq_mul, sub_mul])
      (fun _ ↦ rfl) (fun _ ↦ rfl) := by rfl

/-- Defining formula for `signCharacter R q n` via `lift`. -/
theorem signCharacter_def (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    signCharacter R q n = lift (fun _ ↦ -(↑q⁻¹ : R)) (fun _ ↦ by simp [smul_eq_mul, sub_mul])
      (fun _ ↦ rfl) (fun _ ↦ rfl) := by rfl

variable {R : Type*} [CommRing R]

/-- `indexCharacter R q n` evaluates each generator `T q i` to `q`. -/
@[simp, grind =] theorem indexCharacter_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    indexCharacter R q n (T q i) = q := lift_T _ _ _ _ i

/-- `signCharacter R q n` evaluates each generator `T q i` to `-q⁻¹`. -/
@[simp, grind =] theorem signCharacter_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    signCharacter R q n (T q i) = -(↑q⁻¹ : R) := lift_T _ _ _ _ i

/-- `indexCharacter R q n` factors through `InfiniteTypeAHeckeAlgebra.indexCharacter R q`. -/
theorem indexCharacter_eq_comp_toInfinite (q : Rˣ) (n : ℕ) :
    indexCharacter R q n = (InfiniteTypeAHeckeAlgebra.indexCharacter R q).comp (toInfinite R q n) :=
  hom_ext fun i ↦ by simp

/-- Pointwise evaluation of `InfiniteTypeAHeckeAlgebra.indexCharacter R q` on `toInfinite R q n x`
agrees with `indexCharacter R q n x`. -/
@[grind =] theorem indexCharacter_toInfinite_eq (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q n x) = indexCharacter R q n x :=
  (DFunLike.congr_fun (indexCharacter_eq_comp_toInfinite q n) x).symm

/-- `indexCharacter` is invariant under `strandIncl`. -/
@[simp, grind =] theorem indexCharacter_strandIncl (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    indexCharacter R q (n + 1) (strandIncl R q n x) = indexCharacter R q n x := by
  rw [← indexCharacter_toInfinite_eq, toInfinite_strandIncl, indexCharacter_toInfinite_eq]

/-- `signCharacter R q n` factors through `InfiniteTypeAHeckeAlgebra.signCharacter R q`. -/
theorem signCharacter_eq_comp_toInfinite (q : Rˣ) (n : ℕ) :
    signCharacter R q n = (InfiniteTypeAHeckeAlgebra.signCharacter R q).comp (toInfinite R q n) :=
  hom_ext fun i ↦ by simp

/-- Pointwise evaluation of `InfiniteTypeAHeckeAlgebra.signCharacter R q` on `toInfinite R q n x`
agrees with `signCharacter R q n x`. -/
@[grind =] theorem signCharacter_toInfinite_eq (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q n x) = signCharacter R q n x :=
  (DFunLike.congr_fun (signCharacter_eq_comp_toInfinite q n) x).symm

/-- `signCharacter` is invariant under `strandIncl`. -/
@[simp, grind =] theorem signCharacter_strandIncl (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    signCharacter R q (n + 1) (strandIncl R q n x) = signCharacter R q n x := by
  rw [← signCharacter_toInfinite_eq, toInfinite_strandIncl, signCharacter_toInfinite_eq]

private theorem character_braidHom_eq {q u : Rˣ} {n : ℕ} {F : TypeAHeckeAlgebra R q n →ₐ[R] R}
    (hT : ∀ i : Fin (n - 1), F (T q i) = u) (b : BraidGroup n) :
    F (braidHom R q n b) =
      ((u ^
        Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) : Rˣ) : R) := by
  let zpowHom : Multiplicative ℤ →* Rˣ :=
    ⟨⟨fun m ↦ u ^ Multiplicative.toAdd m, by simp⟩, fun x y ↦ by simp [zpow_add]⟩
  have h : (Units.map (F : TypeAHeckeAlgebra R q n →* R)).comp (braidHom R q n) =
      zpowHom.comp (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))) :=
    BraidGroup.hom_ext fun i ↦ Units.ext <| by simp [zpowHom, hT]
  exact congrArg Units.val (DFunLike.congr_fun h b)

/-- `indexCharacter` evaluates `braidHom R q n b` to `q` raised to the Artin exponent sum of `b`. -/
@[simp, grind =] theorem indexCharacter_braidHom (q : Rˣ) (n : ℕ) (b : BraidGroup n) :
    indexCharacter R q n (braidHom R q n b) = ((q ^
      Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) : Rˣ) : R) :=
  character_braidHom_eq (indexCharacter_T q) b

/-- `signCharacter` evaluates `braidHom R q n b` to `-q⁻¹` raised to the Artin exponent sum. -/
@[simp, grind =] theorem signCharacter_braidHom (q : Rˣ) (n : ℕ) (b : BraidGroup n) :
    signCharacter R q n (braidHom R q n b) = (((-q⁻¹) ^
      Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) : Rˣ) : R) :=
  character_braidHom_eq (fun i ↦ by simp) b

/-- On any reduced-word basis element `Tw q cs w`, `indexCharacter` evaluates to `q ^ cs.length w`.
-/
@[simp, grind =] theorem indexCharacter_Tw (q : Rˣ) {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    indexCharacter R q n (Tw q cs w) = (q : R) ^ cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [hω.eq, Tw_wordProd cs hω, map_list_prod]; simp [Function.comp_def]

/-- On any reduced-word basis element `Tw q cs w`, `signCharacter` evaluates to
`(-q⁻¹) ^ cs.length w`. -/
@[simp, grind =] theorem signCharacter_Tw (q : Rˣ) {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    signCharacter R q n (Tw q cs w) = (-(↑q⁻¹ : R)) ^ cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [hω.eq, Tw_wordProd cs hω, map_list_prod]; simp [Function.comp_def]

end ScalarCharacters

section ParabolicCharacters

variable {R : Type*} [CommRing R] {n : ℕ} {W : Type*} [Group W]
  (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (J : Set (Fin (n - 1)))

/-- Evaluation of `indexCharacter` on `parabolicEigenSum cs J a`. -/
theorem indexCharacter_parabolicEigenSum [Fintype (cs.parabolic J)] (q : Rˣ) (a : R) :
    indexCharacter R q n (parabolicEigenSum cs J a) =
      ∑ w : cs.parabolic J, (a * (q : R)) ^ cs.length (w : W) := by
  rw [parabolicEigenSum_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, indexCharacter_Tw, smul_eq_mul, ← mul_pow]

/-- Evaluation of `signCharacter` on `parabolicEigenSum cs J a`. -/
theorem signCharacter_parabolicEigenSum [Fintype (cs.parabolic J)] (q : Rˣ) (a : R) :
    signCharacter R q n (parabolicEigenSum cs J a) =
      ∑ w : cs.parabolic J, (-a * (↑q⁻¹ : R)) ^ cs.length (w : W) := by
  rw [parabolicEigenSum_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, signCharacter_Tw, smul_eq_mul, ← mul_pow]; congr 1; ring

/-- Characteristic-free alternating length sum over a finite parabolic subgroup `W_J`: whenever `J`
is nonempty, `∑ w : cs.parabolic J, (-1 : R) ^ cs.length w = 0`. -/
theorem sum_parabolic_neg_one_pow_length_eq_zero [Fintype (cs.parabolic J)] (hJ : J.Nonempty) :
    (∑ w : cs.parabolic J, (-1 : R) ^ cs.length (w : W)) = 0 := by
  classical
  obtain ⟨i, hi⟩ := hJ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun w : cs.parabolic J ↦ cs.IsLeftDescent (w : W) i)]
  have hbij :
      (∑ w ∈ Finset.univ.filter (fun w : cs.parabolic J ↦ cs.IsLeftDescent (w : W) i),
        (-1 : R) ^ cs.length (w : W)) =
      ∑ w ∈ Finset.univ.filter (fun w : cs.parabolic J ↦ ¬ cs.IsLeftDescent (w : W) i),
        -((-1 : R) ^ cs.length (w : W)) := by
    refine Finset.sum_bij (fun w _ ↦ ⟨cs.simple i * w, mul_mem (cs.simple_mem_parabolic hi) w.2⟩)
      (fun w hw ↦ ?_) (fun u _ v _ huv ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val huv)))
      (fun u hu ↦ ?_) (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hw
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨cs.simple i * u, mul_mem (cs.simple_mem_parabolic hi) u.2⟩, ?_,
        Subtype.ext (cs.simple_mul_simple_cancel_left i)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [(cs.isLeftDescent_iff.mp hw).symm, pow_succ, mul_neg_one]
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

/-- The sign character annihilates `parabolicEigenSum cs J q` whenever `W_J` is finite and `J` is
nonempty. -/
theorem signCharacter_parabolicEigenSum_q_eq_zero [Finite (cs.parabolic J)] (q : Rˣ)
    (hJ : J.Nonempty) : signCharacter R q n (parabolicEigenSum cs J (q : R)) = 0 := by
  let _ := Fintype.ofFinite (cs.parabolic J)
  have hq : -(q : R) * (↑q⁻¹ : R) = -1 := by rw [neg_mul, Units.mul_inv]
  rw [signCharacter_parabolicEigenSum, hq]; exact sum_parabolic_neg_one_pow_length_eq_zero cs J hJ

/-- The index character annihilates `parabolicEigenSum cs J (-q⁻¹)` whenever `W_J` is finite and `J`
is nonempty. -/
theorem indexCharacter_parabolicEigenSum_neg_inv_eq_zero [Finite (cs.parabolic J)] (q : Rˣ)
    (hJ : J.Nonempty) : indexCharacter R q n (parabolicEigenSum cs J (-(↑q⁻¹ : R))) = 0 := by
  let _ := Fintype.ofFinite (cs.parabolic J)
  have hq : -(↑q⁻¹ : R) * (q : R) = -1 := by rw [neg_mul, Units.inv_mul]
  rw [indexCharacter_parabolicEigenSum, hq]; exact sum_parabolic_neg_one_pow_length_eq_zero cs J hJ

end ParabolicCharacters

/-! ### 3. Structural symmetries: word reversal, complement, parameter inversion, reflection -/

section WordReversal

variable {R : Type*} [CommRing R]

/-- Word reversal on `TypeAHeckeAlgebra R q n` into the opposite algebra (`T q i ↦ op (T q i)`). -/
def reverseOp (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n →ₐ[R] (TypeAHeckeAlgebra R q n)ᵐᵒᵖ :=
  lift (fun i ↦ op (T q i)) (fun i ↦ unop_injective <| by simp)
    (fun h ↦ unop_injective <| by simpa [mul_assoc] using T_braid (q := q) (Or.inl h))
    (fun h ↦ unop_injective (commute_T (q := q) (Or.inl h)).eq.symm)

/-- Defining formula for `reverseOp q n` via `lift`. -/
theorem reverseOp_def (q : Rˣ) (n : ℕ) :
    reverseOp q n = lift (fun i ↦ op (T q i)) (fun i ↦ unop_injective <| by simp)
      (fun h ↦ unop_injective <| by simpa [mul_assoc] using T_braid (q := q) (Or.inl h))
      (fun h ↦ unop_injective (commute_T (q := q) (Or.inl h)).eq.symm) := by rfl

/-- `reverseOp q n` sends each generator `T q i` to `op (T q i)`. -/
@[simp, grind =] theorem reverseOp_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    reverseOp q n (T q i) = op (T q i) := lift_T _ _ _ _ i

/-- Word reversal bundled as an `R`-algebra isomorphism with `(TypeAHeckeAlgebra R q n)ᵐᵒᵖ`. -/
def reverseOpEquiv (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n ≃ₐ[R] (TypeAHeckeAlgebra R q n)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (reverseOp q n) (AlgHom.opComm (reverseOp q n))
    (AlgHom.unop.injective <| hom_ext fun i ↦ by simp) (hom_ext fun i ↦ by simp [AlgHom.opComm])

/-- Forward evaluation of `reverseOpEquiv q n` agrees with `reverseOp q n`. -/
@[grind =] theorem reverseOpEquiv_def (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    reverseOpEquiv q n x = reverseOp q n x := by rfl

/-- Word-reversal anti-involution on `TypeAHeckeAlgebra R q n` as an `R`-linear map. -/
def reverse (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n →ₗ[R] TypeAHeckeAlgebra R q n :=
  (opLinearEquiv R).symm.toLinearMap.comp (reverseOp q n).toLinearMap

/-- Definitional unfolding of `reverse q n` as `unop ∘ reverseOp q n`. -/
theorem reverse_def (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    reverse q n x = unop (reverseOp q n x) := by rfl

/-- Applying `unop` to `reverseOp q n x` yields `reverse q n x`. -/
@[simp, grind =] theorem unop_reverseOp (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    unop (reverseOp q n x) = reverse q n x := by rfl

/-- Applying `op` to `reverse q n x` recovers `reverseOp q n x`. -/
@[simp, grind =] theorem op_reverse (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    op (reverse q n x) = reverseOp q n x := by rfl

/-- The inverse of `reverseOpEquiv q n` sends `x` to `reverse q n (unop x)`. -/
@[simp, grind =] theorem reverseOpEquiv_symm_apply (q : Rˣ) (n : ℕ)
    (x : (TypeAHeckeAlgebra R q n)ᵐᵒᵖ) :
    (reverseOpEquiv q n).symm x = reverse q n (unop x) := by rfl

/-- Word reversal fixes every Hecke generator `T q i`. -/
@[simp, grind =] theorem reverse_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    reverse q n (T q i) = T q i := op_injective (reverseOp_T q i)

/-- Word reversal fixes `1`. -/
@[simp, grind =] theorem reverse_one (q : Rˣ) (n : ℕ) :
    reverse q n (1 : TypeAHeckeAlgebra R q n) = 1 := op_injective (map_one (reverseOp q n))

/-- Word reversal fixes embedded scalars `algebraMap R _ r`. -/
@[simp, grind =] theorem reverse_algebraMap (q : Rˣ) (n : ℕ) (r : R) :
    reverse q n (algebraMap R (TypeAHeckeAlgebra R q n) r) =
      algebraMap R (TypeAHeckeAlgebra R q n) r := op_injective ((reverseOp q n).commutes r)

/-- Word reversal reverses multiplication order. -/
@[simp, grind =] theorem reverse_mul (q : Rˣ) (n : ℕ) (x y : TypeAHeckeAlgebra R q n) :
    reverse q n (x * y) = reverse q n y * reverse q n x :=
  op_injective (map_mul (reverseOp q n) x y)

/-- Word reversal is an involution: `reverse q n (reverse q n x) = x`. -/
@[simp, grind =] theorem reverse_reverse (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    reverse q n (reverse q n x) = x := (reverseOpEquiv q n).symm_apply_apply x

/-- `Function.Involutive` packaging of `reverse_reverse`. -/
theorem reverse_involutive (q : Rˣ) (n : ℕ) :
    Function.Involutive (reverse (R := R) q n) := reverse_reverse q n

/-- Word reversal bundled as a self-inverse `R`-linear equivalence on `TypeAHeckeAlgebra R q n`. -/
def reverseLinearEquiv (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n ≃ₗ[R] TypeAHeckeAlgebra R q n :=
  LinearEquiv.ofInvolutive (reverse q n) (reverse_involutive q n)

/-- Forward evaluation of `reverseLinearEquiv q n` agrees with `reverse q n`. -/
@[grind =] theorem reverseLinearEquiv_def (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    reverseLinearEquiv q n x = reverse q n x := by rfl

/-- `reverseLinearEquiv q n` is equal to its own inverse `LinearEquiv`. -/
@[simp] theorem reverseLinearEquiv_symm (q : Rˣ) (n : ℕ) :
    (reverseLinearEquiv (R := R) q n).symm = reverseLinearEquiv q n := by rfl

private theorem algHom_comp_reverse_eq {A : Type*} [CommSemiring A] [Algebra R A]
    {q : Rˣ} {n : ℕ} (F : TypeAHeckeAlgebra R q n →ₐ[R] A) (x : TypeAHeckeAlgebra R q n) :
    F (reverse q n x) = F x := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; simp
  | algebraMap r => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | mul _ _ _ _ ha hb => simp [ha, hb, mul_comm]

/-- Word reversal maps every reduced-word basis element `Tw q cs w` to `Tw q cs w⁻¹`. -/
@[simp, grind =] theorem reverse_Tw (q : Rˣ) {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    reverse q n (Tw q cs w) = Tw q cs w⁻¹ := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [← cs.wordProd_reverse, Tw_wordProd cs hω.reverse, Tw_wordProd cs hω, ← unop_reverseOp,
    unop_map_list_prod]
  simp [List.map_reverse, List.map_map, Function.comp_def]

/-- `toInfinite` intertwines finite word reversal with `InfiniteTypeAHeckeAlgebra.reverse`. -/
@[simp, grind =] theorem toInfinite_reverse (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    toInfinite R q n (reverse q n x) =
      InfiniteTypeAHeckeAlgebra.reverse q (toInfinite R q n x) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; simp
  | algebraMap r => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | mul _ _ _ _ ha hb => simp [ha, hb]

/-- Word reversal preserves the canonical symmetrizing trace `canonicalTrace cs`. -/
@[simp, grind =] theorem canonicalTrace_reverse (q : Rˣ) {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (x : TypeAHeckeAlgebra R q n) :
    canonicalTrace cs (reverse q n x) = canonicalTrace cs x := by
  classical
  exact LinearMap.congr_fun
    ((basisTw q cs).ext fun w ↦ by simp [inv_eq_one] :
      (canonicalTrace (R := R) (q := q) cs).comp (reverse q n) = canonicalTrace cs) x

/-- Word reversal preserves `indexCharacter`. -/
@[simp, grind =] theorem indexCharacter_reverse (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    indexCharacter R q n (reverse q n x) = indexCharacter R q n x :=
  algHom_comp_reverse_eq (indexCharacter R q n) x

/-- Word reversal preserves `signCharacter`. -/
@[simp, grind =] theorem signCharacter_reverse (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    signCharacter R q n (reverse q n x) = signCharacter R q n x :=
  algHom_comp_reverse_eq (signCharacter R q n) x

end WordReversal

section ComplementAndParamInv

variable {R : Type*} [CommRing R]

private theorem inv_unitT_mul_self (q' : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (↑(unitT q' i)⁻¹ : TypeAHeckeAlgebra R q' n) * ↑(unitT q' i)⁻¹ =
      ((↑q'⁻¹ : R) - q') • (↑(unitT q' i)⁻¹ : TypeAHeckeAlgebra R q' n) + 1 := by
  have hs : ((↑q'⁻¹ : R) - q') = -((q' : R) - ↑q'⁻¹) := by ring
  rw [hs, neg_smul, val_inv_unitT, sub_mul, mul_sub, T_mul_self,
    ← Algebra.commutes ((q' : R) - ↑q'⁻¹) (T q' i), Algebra.smul_def, Algebra.smul_def, mul_sub]
  abel

private theorem inv_unitT_braid (q' : Rˣ) {n : ℕ} {i j : Fin (n - 1)} (hadj : (i : ℕ) + 1 = j) :
    (↑(unitT q' i)⁻¹ : TypeAHeckeAlgebra R q' n) * ↑(unitT q' j)⁻¹ * ↑(unitT q' i)⁻¹ =
      ↑(unitT q' j)⁻¹ * ↑(unitT q' i)⁻¹ * ↑(unitT q' j)⁻¹ := by
  have h : unitT (R := R) q' i * unitT q' j * unitT q' i = unitT q' j * unitT q' i * unitT q' j :=
    Units.ext (by simpa only [Units.val_mul, val_unitT] using T_braid (q := q') (Or.inl hadj))
  simpa only [mul_inv_rev, Units.val_mul, mul_assoc] using
    congrArg (fun u : (TypeAHeckeAlgebra R q' n)ˣ ↦ (↑u⁻¹ : TypeAHeckeAlgebra R q' n)) h

/-- Involutive complement automorphism sending `T q i` to `-↑(unitT q i)⁻¹`. -/
def complementEquiv (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n ≃ₐ[R] TypeAHeckeAlgebra R q n :=
  let φ : TypeAHeckeAlgebra R q n →ₐ[R] TypeAHeckeAlgebra R q n :=
    lift (fun i ↦ -(↑(unitT q i)⁻¹ : TypeAHeckeAlgebra R q n))
      (fun i ↦ by rw [neg_mul_neg, inv_unitT_mul_self, smul_neg, ← neg_smul]; congr 2; ring)
      (fun hadj ↦ by simpa only [neg_mul, mul_neg, neg_inj] using inv_unitT_braid q hadj)
      (fun hdist ↦ by simpa only [neg_mul, mul_neg, neg_neg] using
        (commute_inv_unitT (R := R) (q := q) (Or.inl hdist)).eq)
  AlgEquiv.ofAlgHom φ φ
    (hom_ext fun i ↦ by rw [AlgHom.comp_apply, AlgHom.id_apply, lift_T, val_inv_unitT, neg_sub,
      map_sub, φ.commutes, lift_T, val_inv_unitT]; abel)
    (hom_ext fun i ↦ by rw [AlgHom.comp_apply, AlgHom.id_apply, lift_T, val_inv_unitT, neg_sub,
      map_sub, φ.commutes, lift_T, val_inv_unitT]; abel)

/-- `complementEquiv q n` sends each generator `T q i` to `algebraMap R _ ((q : R) - ↑q⁻¹) - T q i`.
-/
@[simp, grind =] theorem complementEquiv_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    complementEquiv q n (T q i) = algebraMap R _ ((q : R) - ↑q⁻¹) - T q i := by
  change lift _ _ _ _ (T q i) = _; rw [lift_T, val_inv_unitT, neg_sub]

/-- Unit-inverse form `complementEquiv q n (T q i) = -↑(unitT q i)⁻¹`. -/
theorem complementEquiv_T_eq_neg_inv (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    complementEquiv q n (T q i) = -(↑(unitT q i)⁻¹ : TypeAHeckeAlgebra R q n) := by simp

/-- `complementEquiv q n` is equal to its own inverse `AlgEquiv`. -/
@[simp] theorem complementEquiv_symm (q : Rˣ) (n : ℕ) :
    (complementEquiv (R := R) q n).symm = complementEquiv q n := by rfl

/-- Applying `complementEquiv q n` twice is the identity. -/
@[simp, grind =] theorem complementEquiv_complementEquiv (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    complementEquiv q n (complementEquiv q n x) = x := (complementEquiv q n).symm_apply_apply x

/-- `toInfinite` intertwines the finite and infinite complement automorphisms. -/
@[simp, grind =] theorem toInfinite_complementEquiv (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) : toInfinite R q n (complementEquiv q n x) =
      InfiniteTypeAHeckeAlgebra.complementEquiv q (toInfinite R q n x) :=
  DFunLike.congr_fun (hom_ext (F := (toInfinite R q n).comp (complementEquiv q n).toAlgHom)
    (G := (InfiniteTypeAHeckeAlgebra.complementEquiv q).toAlgHom.comp (toInfinite R q n))
    fun i ↦ by simp) x

/-- The complement automorphism sends `indexCharacter` to `signCharacter`. -/
@[simp, grind =] theorem indexCharacter_complementEquiv (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    indexCharacter R q n (complementEquiv q n x) = signCharacter R q n x := by
  rw [← indexCharacter_toInfinite_eq, toInfinite_complementEquiv,
    InfiniteTypeAHeckeAlgebra.indexCharacter_complementEquiv, signCharacter_toInfinite_eq]

/-- The complement automorphism sends `signCharacter` to `indexCharacter`. -/
@[simp, grind =] theorem signCharacter_complementEquiv (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    signCharacter R q n (complementEquiv q n x) = indexCharacter R q n x := by
  rw [← indexCharacter_complementEquiv, complementEquiv_complementEquiv]

/-- Parameter-inversion isomorphism `TypeAHeckeAlgebra R q n ≃ₐ[R] TypeAHeckeAlgebra R q⁻¹ n`
(`T q i ↦ ↑(unitT q⁻¹ i)⁻¹`). -/
def paramInvEquiv (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n ≃ₐ[R] TypeAHeckeAlgebra R q⁻¹ n :=
  let φ : TypeAHeckeAlgebra R q n →ₐ[R] TypeAHeckeAlgebra R q⁻¹ n :=
    lift (fun i ↦ (↑(unitT q⁻¹ i)⁻¹ : TypeAHeckeAlgebra R q⁻¹ n))
      (fun i ↦ by simpa only [inv_inv] using inv_unitT_mul_self q⁻¹ i)
      (fun hadj ↦ by exact inv_unitT_braid q⁻¹ hadj)
      (fun hdist ↦ (commute_inv_unitT (R := R) (q := q⁻¹) (Or.inl hdist)).eq)
  let ψ : TypeAHeckeAlgebra R q⁻¹ n →ₐ[R] TypeAHeckeAlgebra R q n :=
    lift (fun i ↦ (↑(unitT q i)⁻¹ : TypeAHeckeAlgebra R q n))
      (fun i ↦ by exact inv_unitT_mul_self q i) (fun hadj ↦ by exact inv_unitT_braid q hadj)
      (fun hdist ↦ (commute_inv_unitT (R := R) (q := q) (Or.inl hdist)).eq)
  AlgEquiv.ofAlgHom φ ψ
    (hom_ext fun i ↦ by rw [AlgHom.comp_apply, AlgHom.id_apply, lift_T, val_inv_unitT, map_sub,
      lift_T, φ.commutes, val_inv_unitT, inv_inv, map_sub, map_sub]; abel)
    (hom_ext fun i ↦ by rw [AlgHom.comp_apply, AlgHom.id_apply, lift_T, val_inv_unitT, map_sub,
      lift_T, ψ.commutes, val_inv_unitT, inv_inv, map_sub, map_sub]; abel)

/-- Unit-inverse form `paramInvEquiv q n (T q i) = ↑(unitT q⁻¹ i)⁻¹`. -/
theorem paramInvEquiv_T_eq_inv_unitT (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    paramInvEquiv q n (T q i) = (↑(unitT q⁻¹ i)⁻¹ : TypeAHeckeAlgebra R q⁻¹ n) := lift_T _ _ _ _ i

/-- `paramInvEquiv q n` sends each generator `T q i` to `T q⁻¹ i + algebraMap R _ ((q : R) - ↑q⁻¹)`.
-/
@[simp, grind =] theorem paramInvEquiv_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    paramInvEquiv q n (T q i) = T q⁻¹ i + algebraMap R _ ((q : R) - ↑q⁻¹) := by
  rw [paramInvEquiv_T_eq_inv_unitT, val_inv_unitT, inv_inv, map_sub, map_sub]; abel

/-- `(paramInvEquiv q n).symm` sends `T q⁻¹ i` to `T q i - algebraMap R _ ((q : R) - ↑q⁻¹)`. -/
@[simp, grind =] theorem paramInvEquiv_symm_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (paramInvEquiv q n).symm (T q⁻¹ i) = T q i - algebraMap R _ ((q : R) - ↑q⁻¹) := by
  change lift _ _ _ _ (T q⁻¹ i) = _; rw [lift_T, val_inv_unitT]

/-- `(paramInvEquiv q n).symm` equals `paramInvEquiv q⁻¹ n` followed by `congrParam (inv_inv q)`. -/
theorem paramInvEquiv_symm_eq (q : Rˣ) (n : ℕ) :
    (paramInvEquiv (R := R) q n).symm = (paramInvEquiv q⁻¹ n).trans (congrParam (inv_inv q)) :=
  AlgEquiv.coe_toAlgHom_injective (hom_ext fun i ↦ by
    change (paramInvEquiv q n).symm (T q⁻¹ i) = congrParam (inv_inv q) (paramInvEquiv q⁻¹ n _)
    rw [paramInvEquiv_symm_T, paramInvEquiv_T, map_add, congrParam_T, AlgEquiv.commutes, inv_inv]
    simp only [map_sub]; abel)

/-- Parameter inversion preserves `indexCharacter`. -/
@[simp, grind =] theorem indexCharacter_paramInvEquiv (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    indexCharacter R q⁻¹ n (paramInvEquiv q n x) = indexCharacter R q n x :=
  DFunLike.congr_fun (hom_ext (F := (indexCharacter R q⁻¹ n).comp (paramInvEquiv q n).toAlgHom)
    (G := indexCharacter R q n) fun i ↦ by simp) x

/-- Parameter inversion preserves `signCharacter`. -/
@[simp, grind =] theorem signCharacter_paramInvEquiv (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    signCharacter R q⁻¹ n (paramInvEquiv q n x) = signCharacter R q n x :=
  DFunLike.congr_fun (hom_ext (F := (signCharacter R q⁻¹ n).comp (paramInvEquiv q n).toAlgHom)
    (G := signCharacter R q n) fun i ↦ by
      change signCharacter R q⁻¹ n (paramInvEquiv q n (T q i)) = signCharacter R q n (T q i)
      rw [paramInvEquiv_T, map_add, signCharacter_T, signCharacter_T, AlgHom.commutes, inv_inv]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring) x

/-- Parameter inversion maps `braidHom R q n (BraidGroup.sigma i)` to the image of
`(BraidGroup.sigma i)⁻¹`. -/
@[grind =] theorem paramInvEquiv_braidHom_sigma (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    paramInvEquiv q n (braidHom R q n (BraidGroup.sigma i)) =
      braidHom R q⁻¹ n (BraidGroup.sigma i)⁻¹ := by
  rw [braidHom_sigma, val_unitT, paramInvEquiv_T_eq_inv_unitT, map_inv, braidHom_sigma]

/-- `complementEquiv` commutes with `paramInvEquiv`. -/
@[grind =] theorem complementEquiv_paramInvEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    complementEquiv q⁻¹ n (paramInvEquiv q n x) = paramInvEquiv q n (complementEquiv q n x) :=
  DFunLike.congr_fun
    (hom_ext (F := (complementEquiv q⁻¹ n).toAlgHom.comp (paramInvEquiv q n).toAlgHom)
      (G := (paramInvEquiv q n).toAlgHom.comp (complementEquiv q n).toAlgHom) fun i ↦ by
        change complementEquiv q⁻¹ n (paramInvEquiv q n (T q i)) =
          paramInvEquiv q n (complementEquiv q n (T q i))
        rw [paramInvEquiv_T, map_add, complementEquiv_T, (complementEquiv q⁻¹ n).commutes,
          complementEquiv_T, map_sub (paramInvEquiv q n), (paramInvEquiv q n).commutes,
          paramInvEquiv_T, inv_inv]
        simp only [map_sub]; abel) x

/-- `complementEquiv` commutes with `negEquiv`. -/
@[grind =] theorem complementEquiv_negEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    complementEquiv (-q) n (negEquiv R q n x) = negEquiv R q n (complementEquiv q n x) :=
  DFunLike.congr_fun
    (hom_ext (F := (complementEquiv (-q) n).toAlgHom.comp (negEquiv R q n).toAlgHom)
      (G := (negEquiv R q n).toAlgHom.comp (complementEquiv q n).toAlgHom) fun i ↦ by
        change complementEquiv (-q) n (negEquiv R q n (T q i)) =
          negEquiv R q n (complementEquiv q n (T q i))
        rw [negEquiv_T, map_neg, complementEquiv_T, complementEquiv_T,
          map_sub (negEquiv R q n), (negEquiv R q n).commutes, negEquiv_T, inv_neg,
          Units.val_neg, Units.val_neg]
        simp only [map_sub, map_neg]; abel) x

/-- Sign-twist naturality of parameter inversion: `negEquiv` after `paramInvEquiv` agrees with
`paramInvEquiv` after `negEquiv` up to `congrParam inv_neg`. -/
theorem negEquiv_paramInvEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    negEquiv R q⁻¹ n (paramInvEquiv q n x) =
      congrParam inv_neg (paramInvEquiv (-q) n (negEquiv R q n x)) :=
  DFunLike.congr_fun
    (hom_ext (F := (negEquiv R q⁻¹ n).toAlgHom.comp (paramInvEquiv q n).toAlgHom)
      (G := (congrParam (inv_neg (a := q))).toAlgHom.comp
        ((paramInvEquiv (-q) n).toAlgHom.comp (negEquiv R q n).toAlgHom)) fun i ↦ by
        change negEquiv R q⁻¹ n (paramInvEquiv q n (T q i)) =
          congrParam inv_neg (paramInvEquiv (-q) n (negEquiv R q n (T q i)))
        rw [paramInvEquiv_T, map_add, negEquiv_T, (negEquiv R q⁻¹ n).commutes, negEquiv_T,
          map_neg, paramInvEquiv_T, map_neg, map_add, congrParam_T,
          (congrParam (inv_neg (a := q))).commutes, inv_neg, Units.val_neg, Units.val_neg]
        simp only [map_sub, map_neg]; abel) x

/-- Complemented sign-twist relation sending `T q i` to `T (-q⁻¹) i`. -/
theorem complementEquiv_negEquiv_paramInvEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    complementEquiv (-q⁻¹) n (negEquiv R q⁻¹ n (paramInvEquiv q n x)) =
      congrParam inv_neg (paramInvEquiv (-q) n (negEquiv R q n (complementEquiv q n x))) := by
  rw [negEquiv_paramInvEquiv, ← complementEquiv_negEquiv, ← complementEquiv_paramInvEquiv]
  refine DFunLike.congr_fun (hom_ext
    (F := (complementEquiv (-q⁻¹) n).toAlgHom.comp (congrParam (inv_neg (a := q))).toAlgHom)
    (G := (congrParam (inv_neg (a := q))).toAlgHom.comp (complementEquiv (-q)⁻¹ n).toAlgHom)
    fun j ↦ ?_) (paramInvEquiv (-q) n (negEquiv R q n x))
  change complementEquiv (-q⁻¹) n (congrParam inv_neg (T (-q)⁻¹ j)) =
    congrParam inv_neg (complementEquiv (-q)⁻¹ n (T (-q)⁻¹ j))
  rw [congrParam_T, complementEquiv_T, complementEquiv_T,
    map_sub (congrParam (inv_neg (a := q))), (congrParam (inv_neg (a := q))).commutes,
    congrParam_T, inv_neg, inv_neg, inv_inv, inv_neg, inv_inv]

end ComplementAndParamInv

section StrandReflectionAndLowStrand

variable {R : Type*} [CommRing R]

/-- Horizontal strand reflection on `TypeAHeckeAlgebra R q n`, sending `T q i` to `T q i.rev`. -/
def strandReflect (q : Rˣ) (n : ℕ) : TypeAHeckeAlgebra R q n ≃ₐ[R] TypeAHeckeAlgebra R q n :=
  let φ : TypeAHeckeAlgebra R q n →ₐ[R] TypeAHeckeAlgebra R q n :=
    lift (fun i ↦ T q i.rev) (fun i ↦ T_mul_self i.rev)
      (fun {i j} hadj ↦ T_braid (Or.inr (by
        have hi := i.isLt; have hj := j.isLt; simp only [Fin.val_rev]; omega)))
      (fun {i j} hdist ↦ (commute_T (Or.inr (by
        have hi := i.isLt; have hj := j.isLt; simp only [Fin.val_rev]; omega))).eq)
  AlgEquiv.ofAlgHom φ φ
    (hom_ext fun i ↦ by rw [AlgHom.comp_apply, AlgHom.id_apply, lift_T, lift_T, Fin.rev_rev])
    (hom_ext fun i ↦ by rw [AlgHom.comp_apply, AlgHom.id_apply, lift_T, lift_T, Fin.rev_rev])

/-- Horizontal strand reflection sends each generator `T q i` to `T q i.rev`. -/
@[simp, grind =] theorem strandReflect_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    strandReflect q n (T q i) = T q i.rev := lift_T _ _ _ _ i

/-- Horizontal strand reflection is equal to its own inverse `AlgEquiv`. -/
@[simp] theorem strandReflect_symm (q : Rˣ) (n : ℕ) :
    (strandReflect (R := R) q n).symm = strandReflect q n := by rfl

/-- Applying horizontal strand reflection twice is the identity. -/
@[simp, grind =] theorem strandReflect_strandReflect (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    strandReflect q n (strandReflect q n x) = x := (strandReflect q n).symm_apply_apply x

/-- `Function.Involutive` packaging of `strandReflect_strandReflect`. -/
theorem strandReflect_involutive (q : Rˣ) (n : ℕ) :
    Function.Involutive (strandReflect (R := R) q n) := strandReflect_strandReflect q n

/-- Horizontal strand reflection commutes with word reversal `reverse`. -/
@[grind =] theorem strandReflect_reverse (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    strandReflect q n (reverse q n x) = reverse q n (strandReflect q n x) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; simp
  | algebraMap r => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | mul _ _ _ _ ha hb => simp [ha, hb]

/-- Horizontal strand reflection commutes with `complementEquiv`. -/
@[grind =] theorem strandReflect_complementEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    strandReflect q n (complementEquiv q n x) = complementEquiv q n (strandReflect q n x) :=
  DFunLike.congr_fun
    (hom_ext (F := (strandReflect q n).toAlgHom.comp (complementEquiv q n).toAlgHom)
      (G := (complementEquiv q n).toAlgHom.comp (strandReflect q n).toAlgHom) fun i ↦ by simp) x

/-- Horizontal strand reflection commutes with `paramInvEquiv`. -/
@[grind =] theorem strandReflect_paramInvEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    strandReflect q⁻¹ n (paramInvEquiv q n x) = paramInvEquiv q n (strandReflect q n x) :=
  DFunLike.congr_fun
    (hom_ext (F := (strandReflect q⁻¹ n).toAlgHom.comp (paramInvEquiv q n).toAlgHom)
      (G := (paramInvEquiv q n).toAlgHom.comp (strandReflect q n).toAlgHom) fun i ↦ by simp) x

/-- Horizontal strand reflection preserves `indexCharacter`. -/
@[simp, grind =] theorem indexCharacter_strandReflect (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    indexCharacter R q n (strandReflect q n x) = indexCharacter R q n x :=
  DFunLike.congr_fun (hom_ext (F := (indexCharacter R q n).comp (strandReflect q n).toAlgHom)
    (G := indexCharacter R q n) fun i ↦ by simp) x

/-- Horizontal strand reflection preserves `signCharacter`. -/
@[simp, grind =] theorem signCharacter_strandReflect (q : Rˣ) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    signCharacter R q n (strandReflect q n x) = signCharacter R q n x :=
  DFunLike.congr_fun (hom_ext (F := (signCharacter R q n).comp (strandReflect q n).toAlgHom)
    (G := signCharacter R q n) fun i ↦ by simp) x

/-- Low-strand commutativity (`Commute` form): for `n ≤ 2`, any two elements commute. -/
theorem commute_of_le_two {q : Rˣ} {n : ℕ} (hn : n ≤ 2) (x y : TypeAHeckeAlgebra R q n) :
    Commute x y := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  have hy : y ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_; rintro _ ⟨j, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_).symm; rintro _ ⟨i, rfl⟩
  obtain rfl : j = i := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  exact Commute.refl _

/-- Low-strand commutativity: whenever `n ≤ 2`, `x * y = y * x` in `TypeAHeckeAlgebra R q n`. -/
theorem mul_comm_of_le_two {q : Rˣ} {n : ℕ} (hn : n ≤ 2) (x y : TypeAHeckeAlgebra R q n) :
    x * y = y * x := (commute_of_le_two hn x y).eq

end StrandReflectionAndLowStrand

/-! ### 4. Concrete nontriviality and counterexample witnesses over `ℤ` -/

section Witnesses

private theorem s0 : BraidGroup.strand (n := 3) (0 : Fin 2) = 0 := Fin.ext (by simp)

private theorem s0' : BraidGroup.strandSucc (n := 3) (0 : Fin 2) = 1 := Fin.ext (by simp)

private theorem s1 : BraidGroup.strand (n := 3) (1 : Fin 2) = 1 := Fin.ext (by simp)

private theorem s1' : BraidGroup.strandSucc (n := 3) (1 : Fin 2) = 2 := Fin.ext (by simp)

/-- Over `ℤ` at `q = 1` on `2` strands, the index and sign scalar characters are distinct. -/
theorem indexCharacter_ne_signCharacter_one_two_int :
    indexCharacter ℤ (1 : ℤˣ) 2 ≠ signCharacter ℤ (1 : ℤˣ) 2 := fun h ↦ by
  have hval := DFunLike.congr_fun h (T (1 : ℤˣ) 0); simp at hval

/-- Nontriviality witness over `ℤ`: `complementEquiv (1 : ℤˣ) 2` acts non-identically on `T 1 0`. -/
theorem complementEquiv_one_two_T_ne_int :
    complementEquiv (1 : ℤˣ) 2 (T (1 : ℤˣ) 0) ≠ T (1 : ℤˣ) 0 := fun h ↦ by
  have hval := congrArg (indexCharacter ℤ (1 : ℤˣ) 2) h; simp at hval

/-- Nontriviality witness over `ℤ` (`q = 1, n = 2, x = T 1 0`) separating the uncomplemented
composite `negEquiv_paramInvEquiv` from its `complementEquiv`-twisted counterpart. -/
theorem negEquiv_paramInvEquiv_ne_with_complementEquiv_int :
    negEquiv ℤ (1 : ℤˣ)⁻¹ 2 (paramInvEquiv (1 : ℤˣ) 2 (T (1 : ℤˣ) 0)) ≠
      congrParam inv_neg (paramInvEquiv (-(1 : ℤˣ)) 2
        (negEquiv ℤ (1 : ℤˣ) 2 (complementEquiv (1 : ℤˣ) 2 (T (1 : ℤˣ) 0)))) := fun h ↦ by
  have hval := congrArg (indexCharacter ℤ (-(1 : ℤˣ)⁻¹) 2) h
  have hcongr {q₁ q₂ : ℤˣ} (hq : q₁ = q₂) (y : TypeAHeckeAlgebra ℤ q₁ 2) :
      indexCharacter ℤ q₂ 2 (congrParam hq y) = indexCharacter ℤ q₁ 2 y := by subst hq; simp
  have hlhs : indexCharacter ℤ (-(1 : ℤˣ)⁻¹) 2
      (negEquiv ℤ (1 : ℤˣ)⁻¹ 2 (paramInvEquiv (1 : ℤˣ) 2 (T (1 : ℤˣ) 0))) = 1 := by
    rw [paramInvEquiv_T, map_add, negEquiv_T, (negEquiv ℤ (1 : ℤˣ)⁻¹ 2).commutes, map_add,
      map_neg, indexCharacter_T, AlgHom.commutes]; simp
  have hrhs : indexCharacter ℤ (-(1 : ℤˣ)⁻¹) 2 (congrParam inv_neg (paramInvEquiv (-(1 : ℤˣ)) 2
      (negEquiv ℤ (1 : ℤˣ) 2 (complementEquiv (1 : ℤˣ) 2 (T (1 : ℤˣ) 0))))) = -1 := by
    rw [hcongr, indexCharacter_paramInvEquiv, complementEquiv_T, map_sub (negEquiv ℤ (1 : ℤˣ) 2),
      (negEquiv ℤ (1 : ℤˣ) 2).commutes, negEquiv_T, map_sub (indexCharacter ℤ (-(1 : ℤˣ)) 2),
      AlgHom.commutes, map_neg, indexCharacter_T]; simp
  rw [hlhs, hrhs] at hval; omega

/-- Nontriviality witness over `ℤ`: `strandReflect (1 : ℤˣ) 3` moves `T 1 0` to `T 1 1 ≠ T 1 0`. -/
theorem strandReflect_one_three_T_ne_int :
    strandReflect (1 : ℤˣ) 3 (T (1 : ℤˣ) 0) ≠ T (1 : ℤˣ) 0 := by
  rw [strandReflect_T]; intro h
  let cs := permCoxeterSystem 3
  have hTw : Tw (1 : ℤˣ) cs (cs.simple 1) = Tw (1 : ℤˣ) cs (cs.simple 0) := by
    rw [Tw_simple, Tw_simple]; exact h
  have hs : cs.simple 1 = cs.simple 0 :=
    (basisTw (R := ℤ) (1 : ℤˣ) cs).injective (by simpa only [coe_basisTw] using hTw)
  rw [permCoxeterSystem_simple, permCoxeterSystem_simple, BraidGroup.transposition_eq_swap,
    BraidGroup.transposition_eq_swap, s0, s0', s1, s1'] at hs
  have happ := Equiv.Perm.ext_iff.mp hs 0; revert happ; decide

/-- Nontriviality witness over `ℤ`: `reverse (1 : ℤˣ) 3` acts non-identically on `T 1 0 * T 1 1`.
-/
theorem reverse_one_three_T_mul_T_ne_int :
    reverse (1 : ℤˣ) 3 (T (1 : ℤˣ) 0 * T (1 : ℤˣ) 1) ≠ T (1 : ℤˣ) 0 * T (1 : ℤˣ) 1 := by
  rw [reverse_mul, reverse_T, reverse_T]; intro h
  let cs := permCoxeterSystem 3
  have hl1 : ¬ cs.IsLeftDescent (cs.simple 0) 1 := by
    rw [isLeftDescent_permCoxeterSystem_iff, permCoxeterSystem_simple,
      BraidGroup.transposition_eq_swap, Equiv.swap_inv, s0, s0', s1, s1']; decide
  have hl0 : ¬ cs.IsLeftDescent (cs.simple 1) 0 := by
    rw [isLeftDescent_permCoxeterSystem_iff, permCoxeterSystem_simple,
      BraidGroup.transposition_eq_swap, Equiv.swap_inv, s0, s0', s1, s1']; decide
  have hTw : Tw (1 : ℤˣ) cs (cs.simple 1 * cs.simple 0) =
      Tw (1 : ℤˣ) cs (cs.simple 0 * cs.simple 1) := by
    rw [← T_mul_Tw_of_not_isLeftDescent cs hl1, ← T_mul_Tw_of_not_isLeftDescent cs hl0,
      Tw_simple, Tw_simple]; exact h
  have hs : cs.simple 1 * cs.simple 0 = cs.simple 0 * cs.simple 1 :=
    (basisTw (R := ℤ) (1 : ℤˣ) cs).injective (by simpa only [coe_basisTw] using hTw)
  rw [permCoxeterSystem_simple, permCoxeterSystem_simple, BraidGroup.transposition_eq_swap,
    BraidGroup.transposition_eq_swap, s0, s0', s1, s1'] at hs
  have happ := Equiv.Perm.ext_iff.mp hs 0; revert happ; decide

end Witnesses

end TypeAHeckeAlgebra

end PaperLib
