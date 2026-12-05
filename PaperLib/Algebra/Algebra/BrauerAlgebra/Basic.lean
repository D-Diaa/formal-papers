/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.BrauerAlgebra.DiagramIdeal
public import TauCeti.Algebra.BrauerAlgebra.Discriminant
public import TauCeti.Algebra.BrauerAlgebra.TwoStrands

import Mathlib.RingTheory.Artinian.Ring

/-!
# Base Change, Flip Anti-Involution, Low-Strand Commutativity, and Two-Strand Wedderburn Structure

Functorial ring change and universal tensor-product scalar extension for the `k`-strand Brauer
algebra `TauCeti.BrauerAlgebra R δ k`, vertical diagram-reflection anti-involution
(`flipLinearEquiv`, `flipOpEquiv`), low-strand structure and sharp commutativity dichotomy
(`k ≤ 2`), and two-strand discriminant, Artin–Wedderburn decomposition, and characteristic-free
semisimplicity over arbitrary fields.

## Main declarations

* `PaperLib.BrauerAlgebra.mapRingHom`, `PaperLib.BrauerAlgebra.congrLoop`,
  `PaperLib.BrauerAlgebra.mapRingEquiv`, `PaperLib.BrauerAlgebra.baseChangeAlgHom`,
  `PaperLib.BrauerAlgebra.tensorBaseChange`: ring change, loop transport, and universal `S`-algebra
  isomorphism `S ⊗[R] BrauerAlgebra R δ k ≃ₐ[S] BrauerAlgebra S (algebraMap R S δ) k`.
* `PaperLib.BrauerAlgebra.flipLinearEquiv`, `PaperLib.BrauerAlgebra.flipOpEquiv`,
  `PaperLib.BrauerAlgebra.flipLinearEquiv_mem_diagramIdeal_iff`: vertical-reflection
  anti-involution, opposite-algebra equivalence, and diagram-ideal stability.
* `PaperLib.BrauerDiagram.instUniqueZero`, `PaperLib.BrauerDiagram.instUniqueOne`,
  `PaperLib.BrauerAlgebra.algEquivOfLeOne`, `PaperLib.BrauerAlgebra.forall_mul_comm_iff`: low-strand
  isomorphism `R ≃ₐ[R] BrauerAlgebra R δ k` (`k ≤ 1`) and sharp commutativity iff `k ≤ 2`.
* `PaperLib.BrauerAlgebra.discr_two`, `PaperLib.BrauerAlgebra.wedderburnHomTwo`,
  `PaperLib.BrauerAlgebra.wedderburnHomTwo_bijective_tfae`,
  `PaperLib.BrauerAlgebra.wedderburnAlgEquivTwo`, `PaperLib.BrauerAlgebra.isSemisimpleRing_two_iff`,
  `PaperLib.BrauerAlgebra.isSemisimpleRing_two_iff_aeval_discr_ne_zero`: `discr 2 = 4 * X ^ 2`,
  `B₂(δ) ≃ₐ[R] R × R × R`, and characteristic-free semisimplicity over any field `K`.
-/

public section

open scoped TensorProduct
open MulOpposite Polynomial

namespace PaperLib

namespace BrauerDiagram

section
open TauCeti TauCeti.BrauerDiagram

/-- There is a unique Brauer diagram on `0` strands, namely `permToBrauer 1`. -/
scoped instance instUniqueZero : Unique (BrauerDiagram 0) :=
  ⟨⟨permToBrauer 1⟩, fun D ↦ eq_permToBrauer_one_of_le_one D (Nat.zero_le 1)⟩

/-- There is a unique Brauer diagram on `1` strand, namely `permToBrauer 1`. -/
scoped instance instUniqueOne : Unique (BrauerDiagram 1) :=
  ⟨⟨permToBrauer 1⟩, fun D ↦ eq_permToBrauer_one_of_le_one D le_rfl⟩

/-- Vertical diagram reflection bundled as a self-inverse equivalence of `BrauerDiagram k`. -/
def flipEquiv (k : ℕ) : BrauerDiagram k ≃ BrauerDiagram k :=
  ⟨flip, flip, flip_flip, flip_flip⟩

/-- Applying `BrauerDiagram.flipEquiv k` to `D` returns `D.flip`. -/
@[simp, grind =] theorem flipEquiv_apply {k : ℕ} (D : BrauerDiagram k) :
    flipEquiv k D = D.flip := by rfl

/-- `BrauerDiagram.flipEquiv k` is its own inverse equivalence. -/
@[simp] theorem flipEquiv_symm (k : ℕ) : (flipEquiv k).symm = flipEquiv k := by rfl

end

end BrauerDiagram

namespace BrauerAlgebra

open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerDiagram

private theorem propagatingNumber_flip_eq {k : ℕ} (D : BrauerDiagram k) :
    D.flip.propagatingNumber = D.propagatingNumber := by
  rw [D.flip.propagatingNumber_def, D.bottomThrough_flip, ← D.propagatingNumber_eq_card_topThrough]

/-! ### 1. Functorial Ring Change and Universal Tensor-Product Base Change -/

section RingChange

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

private theorem ofCoeff_zero_eq {δ : R} {k : ℕ} : (ofCoeff 0 : BrauerAlgebra R δ k) = 0 :=
  ext coeff_zero.symm

private theorem ofCoeff_add_eq {δ : R} {k : ℕ} (f g : BrauerDiagram k →₀ R) :
    (ofCoeff (f + g) : BrauerAlgebra R δ k) = ofCoeff f + ofCoeff g :=
  ext (by rw [BrauerAlgebra.coeff_add, coeff_ofCoeff, coeff_ofCoeff, coeff_ofCoeff])

/-- Coefficients of `algebraMap R (BrauerAlgebra R δ k) r` in the diagram basis. -/
@[simp, grind =] theorem coeff_algebraMap {δ : R} {k : ℕ} (r : R) :
    (algebraMap R (BrauerAlgebra R δ k) r).coeff = Finsupp.single (permToBrauer 1) r := by
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, BrauerAlgebra.coeff_one,
    Finsupp.smul_single_one]

variable (R) in
/-- `algebraMap R (BrauerAlgebra R δ k)` is injective over every commutative semiring `R`. -/
theorem algebraMap_injective (δ : R) (k : ℕ) :
    Function.Injective (algebraMap R (BrauerAlgebra R δ k)) := fun r s h ↦ by
  simpa using congrArg (fun x ↦ x.coeff (permToBrauer 1)) h

/-- Over a nontrivial commutative semiring `R`, `BrauerAlgebra R δ k` is nontrivial. -/
scoped instance instNontrivial [Nontrivial R] {δ : R} {k : ℕ} :
    Nontrivial (BrauerAlgebra R δ k) :=
  (algebraMap_injective R δ k).nontrivial

/-- Ring homomorphisms out of `BrauerAlgebra R δ k` agreeing on scalars and `of D` are equal. -/
theorem ringHom_ext {A : Type*} [Semiring A] {δ : R} {k : ℕ}
    {f g : BrauerAlgebra R δ k →+* A}
    (hscalar : ∀ r : R, f (algebraMap R (BrauerAlgebra R δ k) r) =
      g (algebraMap R (BrauerAlgebra R δ k) r))
    (hof : ∀ D : BrauerDiagram k, f (of D) = g (of D)) : f = g := by
  ext x
  obtain ⟨c, rfl⟩ := (coeffLinearEquiv R δ k).symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp [ofCoeff_zero_eq]
  | add c₁ c₂ h₁ h₂ =>
    simp only [coeffLinearEquiv_symm_apply] at h₁ h₂ ⊢
    rw [ofCoeff_add_eq, map_add, map_add, h₁, h₂]
  | single D r => simp [Algebra.smul_def, hscalar r, hof D]

/-- Functorial ring change `BrauerAlgebra R δ k →+* BrauerAlgebra S (f δ) k` along `f : R →+* S`. -/
noncomputable def mapRingHom (f : R →+* S) {δ : R} {k : ℕ} :
    BrauerAlgebra R δ k →+* BrauerAlgebra S (f δ) k :=
  let _ : Algebra R (BrauerAlgebra S (f δ) k) := Algebra.compHom (BrauerAlgebra S (f δ) k) f
  (lift (R := R) (δ := δ) (A := BrauerAlgebra S (f δ) k) (fun D ↦ of D) one_def.symm
    (fun D₁ D₂ ↦ by
      rw [of_mul_of, Algebra.smul_def, Algebra.smul_def, Algebra.compHom_algebraMap_apply,
        map_pow f, map_pow (algebraMap S _)])).toRingHom

/-- `mapRingHom f` maps every diagram basis element `of D` to `of D`. -/
@[simp, grind =] theorem mapRingHom_of (f : R →+* S) {δ : R} {k : ℕ} (D : BrauerDiagram k) :
    mapRingHom f (of D : BrauerAlgebra R δ k) = of D := by
  let _ : Algebra R (BrauerAlgebra S (f δ) k) := Algebra.compHom (BrauerAlgebra S (f δ) k) f
  exact lift_of (R := R) (δ := δ) (A := BrauerAlgebra S (f δ) k) _ _ _ D

/-- `mapRingHom f` acts on embedded scalars via `f`. -/
@[simp, grind =] theorem mapRingHom_algebraMap (f : R →+* S) {δ : R} {k : ℕ} (r : R) :
    mapRingHom f (algebraMap R (BrauerAlgebra R δ k) r) =
      algebraMap S (BrauerAlgebra S (f δ) k) (f r) := by
  let _ : Algebra R (BrauerAlgebra S (f δ) k) := Algebra.compHom (BrauerAlgebra S (f δ) k) f
  exact (lift (R := R) (δ := δ) (A := BrauerAlgebra S (f δ) k) (fun D ↦ of D) _ _).commutes r

/-- `mapRingHom f` is `f`-semilinear with respect to scalar multiplication. -/
@[simp, grind =]
theorem mapRingHom_smul (f : R →+* S) {δ : R} {k : ℕ} (r : R) (x : BrauerAlgebra R δ k) :
    mapRingHom f (r • x) = f r • mapRingHom f x := by
  rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, Algebra.smul_def]

/-- Explicit coefficient-level formula for `mapRingHom f` via `Finsupp.mapRange f`. -/
theorem mapRingHom_def (f : R →+* S) {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    mapRingHom f x = ofCoeff (Finsupp.mapRange f (map_zero f) x.coeff) := by
  obtain ⟨c, rfl⟩ := (coeffLinearEquiv R δ k).symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp [ofCoeff_zero_eq]
  | add c₁ c₂ h₁ h₂ =>
    simp only [coeffLinearEquiv_symm_apply] at h₁ h₂ ⊢
    rw [ofCoeff_add_eq, map_add, h₁, h₂, ← ofCoeff_add_eq, Finsupp.mapRange_add (map_add f)]
  | single D r => simp [Finsupp.mapRange_single]

/-- The `D`-coefficient of `mapRingHom f x` is `f (x.coeff D)`. -/
@[simp, grind =] theorem coeff_mapRingHom (f : R →+* S) {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k)
    (D : BrauerDiagram k) : (mapRingHom f x).coeff D = f (x.coeff D) := by
  rw [mapRingHom_def, coeff_ofCoeff, Finsupp.mapRange_apply]

/-- Functorial identity law: `mapRingHom (RingHom.id R) = RingHom.id (BrauerAlgebra R δ k)`. -/
@[simp] theorem mapRingHom_id {δ : R} {k : ℕ} :
    mapRingHom (RingHom.id R) (δ := δ) (k := k) = RingHom.id (BrauerAlgebra R δ k) :=
  ringHom_ext (fun r ↦ (mapRingHom_algebraMap (RingHom.id R) r).trans rfl)
    (fun D ↦ mapRingHom_of (RingHom.id R) D)

/-- Applying `mapRingHom (RingHom.id R)` fixes every `x : BrauerAlgebra R δ k`. -/
@[grind =] theorem mapRingHom_id_apply {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    mapRingHom (RingHom.id R) x = x := DFunLike.congr_fun mapRingHom_id x

/-- Functorial composition law: `mapRingHom (g.comp f) = (mapRingHom g).comp (mapRingHom f)`. -/
theorem mapRingHom_comp (g : S →+* T) (f : R →+* S) {δ : R} {k : ℕ} :
    mapRingHom (g.comp f) (δ := δ) (k := k) = (mapRingHom g).comp (mapRingHom f) :=
  RingHom.ext fun x ↦ ext <| Finsupp.ext fun D ↦ by simp

/-- Applying `mapRingHom g` after `mapRingHom f` agrees with `mapRingHom (g.comp f)`. -/
@[simp, grind =] theorem mapRingHom_mapRingHom (g : S →+* T) (f : R →+* S) {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ k) : mapRingHom g (mapRingHom f x) = mapRingHom (g.comp f) x :=
  (DFunLike.congr_fun (mapRingHom_comp g f) x).symm

/-- `mapRingHom f` is injective whenever `f` is injective. -/
theorem mapRingHom_injective {f : R →+* S} (hf : Function.Injective f) {δ : R} {k : ℕ} :
    Function.Injective (mapRingHom f (δ := δ) (k := k)) := fun x y hxy ↦
  ext <| Finsupp.ext fun D ↦ hf <| by simpa using congrArg (fun z ↦ z.coeff D) hxy

/-- `mapRingHom f` is surjective whenever `f` is surjective. -/
theorem mapRingHom_surjective {f : R →+* S} (hf : Function.Surjective f) {δ : R} {k : ℕ} :
    Function.Surjective (mapRingHom f (δ := δ) (k := k)) := fun y ↦ by
  obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective f (map_zero f) hf y.coeff
  exact ⟨ofCoeff c, ext <| by rw [mapRingHom_def, coeff_ofCoeff, coeff_ofCoeff, hc]⟩

/-- `mapRingHom f` intertwines `ofPerm` with `MonoidAlgebra.mapRingHom`. -/
@[simp, grind =] theorem mapRingHom_ofPerm (f : R →+* S) {δ : R} {k : ℕ}
    (x : MonoidAlgebra R (Equiv.Perm (Fin k))) :
    mapRingHom f (ofPerm R δ k x) =
      ofPerm S (f δ) k (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin k)) f x) := by
  induction x using MonoidAlgebra.induction_linear <;> simp_all

/-- `mapRingHom f` intertwines `permProj` with `MonoidAlgebra.mapRingHom`. -/
@[simp, grind =]
theorem permProj_mapRingHom (f : R →+* S) {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    permProj S (f δ) k (mapRingHom f x) =
      MonoidAlgebra.mapRingHom (Equiv.Perm (Fin k)) f (permProj R δ k x) :=
  MonoidAlgebra.ext <| Finsupp.ext fun σ ↦ by simp

/-- `R`-algebra equivalence `BrauerAlgebra R δ k ≃ₐ[R] BrauerAlgebra R δ' k` from `h : δ = δ'`. -/
noncomputable def congrLoop {δ δ' : R} (h : δ = δ') (k : ℕ) :
    BrauerAlgebra R δ k ≃ₐ[R] BrauerAlgebra R δ' k :=
  AlgEquiv.ofAlgHom
    (lift (fun D ↦ of D) one_def.symm (fun D₁ D₂ ↦ by rw [h, of_mul_of]))
    (lift (fun D ↦ of D) one_def.symm (fun D₁ D₂ ↦ by rw [← h, of_mul_of]))
    (algHom_ext fun D ↦ by simp) (algHom_ext fun D ↦ by simp)

/-- `congrLoop h k` fixes every diagram basis element `of D`. -/
@[simp, grind =] theorem congrLoop_of {δ δ' : R} (h : δ = δ') (k : ℕ) (D : BrauerDiagram k) :
    congrLoop h k (of D) = of D := lift_of _ _ _ D

/-- `congrLoop h k` leaves the diagram-basis coefficients unchanged. -/
theorem congrLoop_def {δ δ' : R} (h : δ = δ') (k : ℕ) (x : BrauerAlgebra R δ k) :
    congrLoop h k x = ofCoeff x.coeff := by
  cases h
  have hid : (congrLoop (rfl : δ = δ) k).toAlgHom = AlgHom.id R (BrauerAlgebra R δ k) :=
    algHom_ext fun D ↦ congrLoop_of rfl k D
  exact (DFunLike.congr_fun hid x).trans (ofCoeff_coeff x).symm

/-- `congrLoop h k` preserves the diagram-basis coefficient function `x.coeff`. -/
@[simp, grind =] theorem coeff_congrLoop {δ δ' : R} (h : δ = δ') (k : ℕ)
    (x : BrauerAlgebra R δ k) : (congrLoop h k x).coeff = x.coeff := by
  rw [congrLoop_def, coeff_ofCoeff]

/-- The inverse equivalence of `congrLoop h k` is `congrLoop h.symm k`. -/
@[simp] theorem congrLoop_symm {δ δ' : R} (h : δ = δ') (k : ℕ) :
    (congrLoop h k).symm = congrLoop h.symm k := by rfl

/-- Loop-parameter transport along `rfl` is the identity `R`-algebra equivalence. -/
@[simp] theorem congrLoop_refl (δ : R) (k : ℕ) :
    congrLoop (rfl : δ = δ) k = AlgEquiv.refl (A₁ := BrauerAlgebra R δ k) :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext fun D ↦ congrLoop_of rfl k D)

/-- Functorial ring isomorphism `BrauerAlgebra R δ k ≃+* BrauerAlgebra S (e δ) k` from `e`. -/
noncomputable def mapRingEquiv (e : R ≃+* S) {δ : R} {k : ℕ} :
    BrauerAlgebra R δ k ≃+* BrauerAlgebra S (e δ) k :=
  let fwd : BrauerAlgebra R δ k →+* BrauerAlgebra S (e δ) k := mapRingHom e.toRingHom
  let bwd : BrauerAlgebra S (e δ) k →+* BrauerAlgebra R δ k :=
    (congrLoop (e.symm_apply_apply δ) k).toAlgHom.toRingHom.comp (mapRingHom e.symm.toRingHom)
  have hf_alg (r : R) : fwd (algebraMap R _ r) = algebraMap S _ (e r) :=
    mapRingHom_algebraMap e.toRingHom r
  have hf_of (D : BrauerDiagram k) : fwd (of D) = of D := mapRingHom_of e.toRingHom D
  have hb_alg (s : S) : bwd (algebraMap S _ s) = algebraMap R _ (e.symm s) :=
    (congrArg (congrLoop (e.symm_apply_apply δ) k) (mapRingHom_algebraMap _ s)).trans
      ((congrLoop (e.symm_apply_apply δ) k).commutes _)
  have hb_of (D : BrauerDiagram k) : bwd (of D) = of D :=
    (congrArg (congrLoop (e.symm_apply_apply δ) k) (mapRingHom_of _ D)).trans (congrLoop_of _ k D)
  RingEquiv.ofRingHom fwd bwd
    (ringHom_ext (fun s ↦ by rw [RingHom.comp_apply, hb_alg, hf_alg, e.apply_symm_apply]; rfl)
      (fun D ↦ by rw [RingHom.comp_apply, hb_of, hf_of]; rfl))
    (ringHom_ext (fun r ↦ by rw [RingHom.comp_apply, hf_alg, hb_alg, e.symm_apply_apply]; rfl)
      (fun D ↦ by rw [RingHom.comp_apply, hf_of, hb_of]; rfl))

/-- Forward evaluation of `mapRingEquiv e` agrees with `mapRingHom e.toRingHom`. -/
@[simp, grind =] theorem mapRingEquiv_apply (e : R ≃+* S) {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ k) : mapRingEquiv e x = mapRingHom e.toRingHom x := by rfl

/-- `mapRingEquiv e` maps each diagram basis element `of D` to `of D`. -/
@[grind =] theorem mapRingEquiv_of (e : R ≃+* S) {δ : R} {k : ℕ} (D : BrauerDiagram k) :
    mapRingEquiv e (of D : BrauerAlgebra R δ k) = of D := mapRingHom_of e.toRingHom D

/-- `(mapRingEquiv e).symm` maps each diagram basis element `of D` to `of D`. -/
@[simp, grind =] theorem mapRingEquiv_symm_of (e : R ≃+* S) {δ : R} {k : ℕ} (D : BrauerDiagram k) :
    (mapRingEquiv e).symm (of D : BrauerAlgebra S (e δ) k) = of D :=
  (mapRingEquiv e).injective <| by rw [(mapRingEquiv e).apply_symm_apply, mapRingEquiv_of]

/-- The `D`-coefficient of `(mapRingEquiv e).symm y` equals `e.symm (y.coeff D)`. -/
@[simp, grind =] theorem coeff_mapRingEquiv_symm (e : R ≃+* S) {δ : R} {k : ℕ}
    (y : BrauerAlgebra S (e δ) k)
    (D : BrauerDiagram k) : ((mapRingEquiv e).symm y).coeff D = e.symm (y.coeff D) :=
  e.injective <| by
    rw [e.apply_symm_apply]
    have hy := congrArg (fun z : BrauerAlgebra S (e δ) k ↦ z.coeff D)
      ((mapRingEquiv e).apply_symm_apply y)
    rwa [mapRingEquiv_apply, coeff_mapRingHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hy

end RingChange

section RingChangeDiagramIdeal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Over commutative rings, `mapRingHom f` maps `diagramIdeal R δ k j` into `I_j` over `S`. -/
theorem mem_diagramIdeal_mapRingHom (f : R →+* S) {δ : R} {k j : ℕ} {x : BrauerAlgebra R δ k}
    (hx : x ∈ diagramIdeal R δ k j) : mapRingHom f x ∈ diagramIdeal S (f δ) k j := by
  rw [mem_diagramIdeal_iff] at hx ⊢
  intro D hD
  exact hx D (Finsupp.mem_support_iff.mpr fun h0 ↦
    Finsupp.mem_support_iff.mp hD (by rw [coeff_mapRingHom, h0, map_zero]))

/-- For injective `f`, `mapRingHom f x ∈ diagramIdeal S (f δ) k j ↔ x ∈ diagramIdeal R δ k j`. -/
@[simp, grind =]
theorem mem_diagramIdeal_mapRingHom_iff {f : R →+* S} (hf : Function.Injective f) {δ : R}
    {k j : ℕ} {x : BrauerAlgebra R δ k} :
    mapRingHom f x ∈ diagramIdeal S (f δ) k j ↔ x ∈ diagramIdeal R δ k j := by
  refine ⟨fun hx ↦ mem_diagramIdeal_iff.mpr fun D hD ↦ ?_, mem_diagramIdeal_mapRingHom f⟩
  refine mem_diagramIdeal_iff.mp hx D (Finsupp.mem_support_iff.mpr fun h0 ↦ ?_)
  exact Finsupp.mem_support_iff.mp hD ((map_eq_zero_iff f hf).mp (coeff_mapRingHom f x D ▸ h0))

end RingChangeDiagramIdeal

section ScalarExtension

variable {R : Type*} [CommSemiring R]

/-- Scalar-extension `R`-algebra map into `BrauerAlgebra S (algebraMap R S δ) k` under a compatible
`R`-`S` scalar tower. -/
noncomputable def baseChangeAlgHom (S : Type*) [CommSemiring S] [Algebra R S] {δ : R} {k : ℕ}
    [Algebra R (BrauerAlgebra S (algebraMap R S δ) k)]
    [IsScalarTower R S (BrauerAlgebra S (algebraMap R S δ) k)] :
    BrauerAlgebra R δ k →ₐ[R] BrauerAlgebra S (algebraMap R S δ) k where
  toRingHom := mapRingHom (algebraMap R S)
  commutes' r :=
    (mapRingHom_algebraMap (algebraMap R S) r).trans
      (IsScalarTower.algebraMap_apply R S (BrauerAlgebra S (algebraMap R S δ) k) r).symm

/-- Pointwise unfolding of `baseChangeAlgHom S x` as `mapRingHom (algebraMap R S) x`. -/
theorem baseChangeAlgHom_def (S : Type*) [CommSemiring S] [Algebra R S] {δ : R} {k : ℕ}
    [Algebra R (BrauerAlgebra S (algebraMap R S δ) k)]
    [IsScalarTower R S (BrauerAlgebra S (algebraMap R S δ) k)] (x : BrauerAlgebra R δ k) :
    baseChangeAlgHom S x = mapRingHom (algebraMap R S) x := by rfl

/-- The underlying ring homomorphism of `baseChangeAlgHom S` is
`mapRingHom (algebraMap R S)`. -/
theorem toRingHom_baseChangeAlgHom (S : Type*) [CommSemiring S] [Algebra R S] {δ : R} {k : ℕ}
    [Algebra R (BrauerAlgebra S (algebraMap R S δ) k)]
    [IsScalarTower R S (BrauerAlgebra S (algebraMap R S δ) k)] :
    (baseChangeAlgHom S (δ := δ) (k := k)).toRingHom =
      mapRingHom (algebraMap R S) (δ := δ) (k := k) := by rfl

/-- `baseChangeAlgHom S` fixes every diagram basis element `of D`. -/
@[simp, grind =] theorem baseChangeAlgHom_of (S : Type*) [CommSemiring S] [Algebra R S] {δ : R}
    {k : ℕ} [Algebra R (BrauerAlgebra S (algebraMap R S δ) k)]
    [IsScalarTower R S (BrauerAlgebra S (algebraMap R S δ) k)] (D : BrauerDiagram k) :
    baseChangeAlgHom S (of D : BrauerAlgebra R δ k) = of D := mapRingHom_of (algebraMap R S) D

/-- Universal base-change `S`-algebra isomorphism on `S ⊗[R] BrauerAlgebra R δ k`. -/
noncomputable def tensorBaseChange (S : Type*) [CommSemiring S] [Algebra R S] (δ : R) (k : ℕ) :
    S ⊗[R] BrauerAlgebra R δ k ≃ₐ[S] BrauerAlgebra S (algebraMap R S δ) k :=
  let _ : Algebra R (BrauerAlgebra S (algebraMap R S δ) k) :=
    Algebra.restrictScalars R S (BrauerAlgebra S (algebraMap R S δ) k)
  let _ : IsScalarTower R S (BrauerAlgebra S (algebraMap R S δ) k) :=
    IsScalarTower.restrictScalars R S (BrauerAlgebra S (algebraMap R S δ) k)
  let fwd : S ⊗[R] BrauerAlgebra R δ k →ₐ[S] BrauerAlgebra S (algebraMap R S δ) k :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) (baseChangeAlgHom S) fun s _ ↦ by
      rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left s _
  let bwd : BrauerAlgebra S (algebraMap R S δ) k →ₐ[S] S ⊗[R] BrauerAlgebra R δ k :=
    lift (R := S) (δ := algebraMap R S δ) (A := S ⊗[R] BrauerAlgebra R δ k) (fun D ↦ 1 ⊗ₜ[R] of D)
      (by rw [← one_def, Algebra.TensorProduct.one_def])
      (fun D₁ D₂ ↦ by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, of_mul_of,
          TensorProduct.tmul_smul, ← algebraMap_smul S, map_pow])
  AlgEquiv.ofAlgHom fwd bwd (algHom_ext fun D ↦ by simp [fwd, bwd])
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (algHom_ext fun D ↦ by simp [fwd, bwd]))

/-- Forward action of `tensorBaseChange S δ k` on pure tensors `s ⊗ₜ x`. -/
@[simp, grind =] theorem tensorBaseChange_tmul (S : Type*) [CommSemiring S] [Algebra R S] (δ : R)
    (k : ℕ)
    (s : S) (x : BrauerAlgebra R δ k) :
    tensorBaseChange S δ k (s ⊗ₜ[R] x) = s • mapRingHom (algebraMap R S) x := by
  simp [tensorBaseChange, baseChangeAlgHom_def, Algebra.smul_def]

/-- Forward action of `tensorBaseChange S δ k` on `1 ⊗ₜ x`. -/
@[grind =]
theorem tensorBaseChange_one_tmul (S : Type*) [CommSemiring S] [Algebra R S] (δ : R) (k : ℕ)
    (x : BrauerAlgebra R δ k) :
    tensorBaseChange S δ k ((1 : S) ⊗ₜ[R] x) = mapRingHom (algebraMap R S) x :=
  (tensorBaseChange_tmul S δ k 1 x).trans (one_smul S _)

/-- Inverse of `tensorBaseChange S δ k` on diagram basis elements `of D`. -/
@[simp, grind =]
theorem tensorBaseChange_symm_of (S : Type*) [CommSemiring S] [Algebra R S] (δ : R) (k : ℕ)
    (D : BrauerDiagram k) : (tensorBaseChange S δ k).symm (of D) = (1 : S) ⊗ₜ[R] of D := by
  rw [tensorBaseChange, AlgEquiv.ofAlgHom_symm_apply, lift_of]

/-- `tensorBaseChange S δ k` fixes basis elements `1 ⊗ₜ[R] of D`. -/
theorem tensorBaseChange_apply_one_tmul_of (S : Type*) [CommSemiring S] [Algebra R S] (δ : R)
    (k : ℕ) (D : BrauerDiagram k) :
    tensorBaseChange S δ k ((1 : S) ⊗ₜ[R] (of D : BrauerAlgebra R δ k)) = of D := by
  simp

end ScalarExtension

/-! ### 2. Canonical Vertical-Reflection Flip Anti-Involution -/

section FlipInvolution

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Self-inverse `R`-linear equivalence on `BrauerAlgebra R δ k` sending `of D` to `of D.flip`. -/
noncomputable def flipLinearEquiv (δ : R) (k : ℕ) : BrauerAlgebra R δ k ≃ₗ[R] BrauerAlgebra R δ k :=
  (coeffLinearEquiv R δ k).trans <|
    (Finsupp.domLCongr (BrauerDiagram.flipEquiv k)).trans (coeffLinearEquiv R δ k).symm

variable (R) in
/-- Explicit coefficient-level formula for `flipLinearEquiv`. -/
theorem flipLinearEquiv_def (δ : R) (k : ℕ) (x : BrauerAlgebra R δ k) :
    flipLinearEquiv R δ k x =
      ofCoeff (Finsupp.equivMapDomain (BrauerDiagram.flipEquiv k) x.coeff) := by
  simp [flipLinearEquiv]

/-- The `D`-coefficient of `flipLinearEquiv R δ k x` is `x.coeff D.flip`. -/
@[simp, grind =] theorem coeff_flipLinearEquiv {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k)
    (D : BrauerDiagram k) :
    (flipLinearEquiv R δ k x).coeff D = x.coeff D.flip := by
  rw [flipLinearEquiv_def, coeff_ofCoeff, Finsupp.equivMapDomain_apply,
    BrauerDiagram.flipEquiv_symm, BrauerDiagram.flipEquiv_apply]

/-- `flipLinearEquiv` sends `of D` to `of D.flip`. -/
@[simp, grind =] theorem flipLinearEquiv_of {δ : R} {k : ℕ} (D : BrauerDiagram k) :
    flipLinearEquiv R δ k (of D) = of D.flip :=
  ext <| Finsupp.ext fun E ↦ by
    simp only [coeff_flipLinearEquiv, coeff_of, Finsupp.single_apply]
    exact if_congr ⟨fun h ↦ by rw [h, E.flip_flip], fun h ↦ by rw [← h, D.flip_flip]⟩ rfl rfl

/-- Applying `flipLinearEquiv` twice recovers the original element. -/
@[simp, grind =] theorem flipLinearEquiv_apply_apply {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    flipLinearEquiv R δ k (flipLinearEquiv R δ k x) = x :=
  ext <| Finsupp.ext fun D ↦ by simp

/-- `Function.Involutive` packaging of `flipLinearEquiv_apply_apply`. -/
theorem flipLinearEquiv_involutive {δ : R} {k : ℕ} :
    Function.Involutive (flipLinearEquiv R δ k) := flipLinearEquiv_apply_apply

variable (R) in
/-- `flipLinearEquiv R δ k` is its own inverse `R`-linear equivalence. -/
@[simp] theorem flipLinearEquiv_symm (δ : R) (k : ℕ) :
    (flipLinearEquiv R δ k).symm = flipLinearEquiv R δ k :=
  LinearEquiv.ext fun x ↦ (flipLinearEquiv R δ k).injective <| by
    rw [(flipLinearEquiv R δ k).apply_symm_apply, flipLinearEquiv_apply_apply]

/-- `flipLinearEquiv` fixes the multiplicative identity `1`. -/
@[simp, grind =] theorem flipLinearEquiv_one {δ : R} {k : ℕ} : flipLinearEquiv R δ k 1 = 1 := by
  rw [one_def, flipLinearEquiv_of, BrauerDiagram.flip_permToBrauer, inv_one]

/-- `flipLinearEquiv` fixes embedded scalars `algebraMap R (BrauerAlgebra R δ k) r`. -/
@[simp, grind =] theorem flipLinearEquiv_algebraMap {δ : R} {k : ℕ} (r : R) :
    flipLinearEquiv R δ k (algebraMap R (BrauerAlgebra R δ k) r) =
      algebraMap R (BrauerAlgebra R δ k) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, flipLinearEquiv_one]

/-- `flipLinearEquiv` reverses multiplication order: `(x * y)* = y* * x*`. -/
@[simp, grind =] theorem flipLinearEquiv_mul {δ : R} {k : ℕ} (x y : BrauerAlgebra R δ k) :
    flipLinearEquiv R δ k (x * y) = flipLinearEquiv R δ k y * flipLinearEquiv R δ k x := by
  obtain ⟨fx, rfl⟩ := (coeffLinearEquiv R δ k).symm.surjective x
  obtain ⟨fy, rfl⟩ := (coeffLinearEquiv R δ k).symm.surjective y
  induction fx using Finsupp.induction_linear with
  | zero => simp [ofCoeff_zero_eq]
  | add f₁ f₂ h₁ h₂ =>
    simp only [coeffLinearEquiv_symm_apply] at h₁ h₂ ⊢
    rw [ofCoeff_add_eq, add_mul, map_add, map_add, mul_add, h₁, h₂]
  | single D₁ a =>
    induction fy using Finsupp.induction_linear with
    | zero => simp [ofCoeff_zero_eq]
    | add g₁ g₂ h₁ h₂ =>
      simp only [coeffLinearEquiv_symm_apply] at h₁ h₂ ⊢
      rw [ofCoeff_add_eq, mul_add, map_add, map_add, add_mul, h₁, h₂]
    | single D₂ b =>
      simp only [coeffLinearEquiv_symm_apply, ofCoeff_single, smul_mul_assoc, mul_smul_comm,
        of_mul_of, map_smul, flipLinearEquiv_of, flip_composeDiagram, middleLoopCount_flip,
        smul_smul]; congr 1; ring

variable (R) in
/-- Vertical reflection as an `R`-algebra isomorphism `BrauerAlgebra R δ k ≃ₐ[R] (B_k(δ))ᵐᵒᵖ`. -/
noncomputable def flipOpEquiv (δ : R) (k : ℕ) :
    BrauerAlgebra R δ k ≃ₐ[R] (BrauerAlgebra R δ k)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv ((flipLinearEquiv R δ k).trans (MulOpposite.opLinearEquiv R))
    (op_injective.eq_iff.mpr <| by simp) (fun x y ↦ unop_injective <| by simp)

/-- Forward evaluation of `flipOpEquiv R δ k` as `op (flipLinearEquiv R δ k x)`. -/
theorem flipOpEquiv_apply {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    flipOpEquiv R δ k x = op (flipLinearEquiv R δ k x) := by rfl

/-- Underlying action of `flipOpEquiv`:
`unop (flipOpEquiv R δ k x) = flipLinearEquiv R δ k x`. -/
@[simp, grind =] theorem unop_flipOpEquiv_apply {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    unop (flipOpEquiv R δ k x) = flipLinearEquiv R δ k x := by rfl

/-- `flipOpEquiv` maps `of D` to `op (of D.flip)`, i.e.
`unop (flipOpEquiv R δ k (of D)) = of D.flip`. -/
@[grind =] theorem unop_flipOpEquiv_of {δ : R} {k : ℕ} (D : BrauerDiagram k) :
    unop (flipOpEquiv R δ k (of D)) = of D.flip := flipLinearEquiv_of D

/-- `(flipOpEquiv R δ k).symm (op x)` equals `flipLinearEquiv R δ k x`. -/
@[simp, grind =] theorem flipOpEquiv_symm_op {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    (flipOpEquiv R δ k).symm (op x) = flipLinearEquiv R δ k x := by
  change (flipLinearEquiv R δ k).symm x = flipLinearEquiv R δ k x; rw [flipLinearEquiv_symm]

/-- `flipLinearEquiv` maps `of (permToBrauer σ)` to `of (permToBrauer σ⁻¹)`. -/
theorem flipLinearEquiv_of_permToBrauer {δ : R} {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    flipLinearEquiv R δ k (of (permToBrauer σ)) = of (permToBrauer σ⁻¹) := by simp

/-- `flipLinearEquiv` fixes every cap-cup generator `of (capCup a b)`. -/
theorem flipLinearEquiv_of_capCup {δ : R} {k : ℕ} (a b : Fin k) :
    flipLinearEquiv R δ k (of (capCup a b)) = of (capCup a b) := by simp

/-- `flipLinearEquiv` intertwines `ofPerm` with group-algebra inversion. -/
@[simp, grind =]
theorem flipLinearEquiv_ofPerm {δ : R} {k : ℕ} (x : MonoidAlgebra R (Equiv.Perm (Fin k))) :
    flipLinearEquiv R δ k (ofPerm R δ k x) =
      ofPerm R δ k (MonoidAlgebra.mapDomainLinearEquiv R R (Equiv.inv (Equiv.Perm (Fin k))) x) := by
  induction x using MonoidAlgebra.induction_linear <;> simp_all

/-- `flipLinearEquiv` intertwines `permProj` with group-algebra inversion. -/
@[simp, grind =] theorem permProj_flipLinearEquiv {δ : R} {k : ℕ} (x : BrauerAlgebra R δ k) :
    permProj R δ k (flipLinearEquiv R δ k x) =
      MonoidAlgebra.mapDomainLinearEquiv R R (Equiv.inv (Equiv.Perm (Fin k)))
        (permProj R δ k x) :=
  MonoidAlgebra.ext <| Finsupp.ext fun σ ↦ by simp [Finsupp.equivMapDomain_apply]

/-- Naturality of `flipLinearEquiv` with respect to `mapRingHom`. -/
@[simp, grind =]
theorem mapRingHom_flipLinearEquiv {S : Type*} [CommSemiring S] (f : R →+* S) {δ : R} {k : ℕ}
    (x : BrauerAlgebra R δ k) :
    mapRingHom f (flipLinearEquiv R δ k x) = flipLinearEquiv S (f δ) k (mapRingHom f x) :=
  ext <| Finsupp.ext fun D ↦ by simp

/-- Nontrivial `3`-strand witness: `flipLinearEquiv R δ 3` moves `swap 0 1 * swap 1 2`. -/
theorem exists_flipLinearEquiv_ne_self_three [Nontrivial R] (δ : R) :
    ∃ x : BrauerAlgebra R δ 3, flipLinearEquiv R δ 3 x ≠ x := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨of (permToBrauer c), fun h ↦ ?_⟩
  rw [flipLinearEquiv_of, BrauerDiagram.flip_permToBrauer] at h
  have hc := congrArg (fun z : BrauerAlgebra R δ 3 ↦ z.coeff (permToBrauer c)) h
  have hne : c⁻¹ ≠ c := by decide
  simp [(permToBrauer_injective 3).eq_iff, hne] at hc

/-- Nontrivial `3`-strand witness: `of (capCup 0 1) ≠ 0` is fixed by `flipLinearEquiv R δ 3`. -/
theorem exists_ne_zero_and_flipLinearEquiv_eq_self_three [Nontrivial R] (δ : R) :
    ∃ x : BrauerAlgebra R δ 3, x ≠ 0 ∧ flipLinearEquiv R δ 3 x = x := by
  refine ⟨of (capCup 0 1), fun h0 ↦ ?_, flipLinearEquiv_of_capCup 0 1⟩
  simpa using congrArg (fun z : BrauerAlgebra R δ 3 ↦ z.coeff (capCup 0 1)) h0

end FlipInvolution

section FlipDiagramIdeal

variable {R : Type*} [CommRing R]

/-- Two-sided diagram ideals `diagramIdeal R δ k j` are stable under `flipLinearEquiv`. -/
@[simp, grind =]
theorem flipLinearEquiv_mem_diagramIdeal_iff {δ : R} {k j : ℕ} {x : BrauerAlgebra R δ k} :
    flipLinearEquiv R δ k x ∈ diagramIdeal R δ k j ↔ x ∈ diagramIdeal R δ k j := by
  have hsub {y : BrauerAlgebra R δ k} (hy : y ∈ diagramIdeal R δ k j) :
      flipLinearEquiv R δ k y ∈ diagramIdeal R δ k j := by
    rw [mem_diagramIdeal_iff] at hy ⊢
    intro D hD
    rw [← propagatingNumber_flip_eq D]
    exact hy D.flip (by simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hD)
  exact ⟨fun h ↦ flipLinearEquiv_apply_apply x ▸ hsub h, hsub⟩

end FlipDiagramIdeal

/-! ### 3. Low-Strand Structure and Sharp Commutativity Dichotomy -/

section LowStrands

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- For `k ≤ 1`, `algebraMap` gives `R ≃ₐ[R] BrauerAlgebra R δ k` (`symm x = x.coeff 1`). -/
noncomputable def algEquivOfLeOne (δ : R) {k : ℕ} (hk : k ≤ 1) :
    R ≃ₐ[R] BrauerAlgebra R δ k :=
  let proj : BrauerAlgebra R δ k →ₐ[R] R :=
    lift (fun _ ↦ 1) rfl fun D₁ _ ↦ by
      rw [D₁.eq_permToBrauer_one_of_le_one hk, middleLoopCount_permToBrauer_left, pow_zero,
        one_smul, one_mul]
  AlgEquiv.ofAlgHom (Algebra.ofId R (BrauerAlgebra R δ k)) proj
    (algHom_ext fun D ↦ by rw [D.eq_permToBrauer_one_of_le_one hk]; simp [proj, ← one_def])
    (AlgHom.ext fun r ↦ by simp [proj])

/-- Forward evaluation of `algEquivOfLeOne R δ hk` at `r : R` is `algebraMap R _ r`. -/
@[simp, grind =] theorem algEquivOfLeOne_apply (δ : R) {k : ℕ} (hk : k ≤ 1) (r : R) :
    algEquivOfLeOne R δ hk r = algebraMap R (BrauerAlgebra R δ k) r := by rfl

/-- Inverse evaluation `(algEquivOfLeOne R δ hk).symm x` extracts the coefficient of
`permToBrauer 1`. -/
@[simp, grind =] theorem algEquivOfLeOne_symm_apply (δ : R) {k : ℕ} (hk : k ≤ 1)
    (x : BrauerAlgebra R δ k) : (algEquivOfLeOne R δ hk).symm x = x.coeff (permToBrauer 1) := by
  have hx : x = x.coeff (permToBrauer 1) • (1 : BrauerAlgebra R δ k) :=
    ext <| Finsupp.ext fun D ↦ by
      rw [D.eq_permToBrauer_one_of_le_one hk, coeff_smul, BrauerAlgebra.coeff_one]; simp
  conv_lhs => rw [hx]
  rw [← Algebra.algebraMap_eq_smul_one, ← algEquivOfLeOne_apply δ hk, AlgEquiv.symm_apply_apply]

/-- `(algEquivOfLeOne R δ hk).symm` sends every diagram basis element `of D` (`k ≤ 1`) to `1`. -/
@[grind =] theorem algEquivOfLeOne_symm_of (δ : R) {k : ℕ} (hk : k ≤ 1)
    (D : BrauerDiagram k) : (algEquivOfLeOne R δ hk).symm (of D) = 1 := by
  rw [algEquivOfLeOne_symm_apply, D.eq_permToBrauer_one_of_le_one hk]; simp

/-- Two-strand basis expansion in `1`, `of (permToBrauer (swap 0 1))`, and `of (capCup 0 1)`. -/
theorem eq_smul_one_add_smul_swap_add_smul_capCup {δ : R} (x : BrauerAlgebra R δ 2) :
    x = x.coeff (permToBrauer 1) • 1 +
      x.coeff (permToBrauer (Equiv.swap 0 1)) • of (permToBrauer (Equiv.swap 0 1)) +
      x.coeff (capCup 0 1) • of (capCup 0 1) := by
  refine ext <| Finsupp.ext fun D ↦ ?_
  have hswap_ne_cc : permToBrauer (Equiv.swap (0 : Fin 2) 1) ≠ capCup 0 1 :=
    permToBrauer_ne_capCup (by decide) _
  have hone_ne_cc : permToBrauer (1 : Equiv.Perm (Fin 2)) ≠ capCup 0 1 :=
    permToBrauer_ne_capCup (by decide) 1
  rcases D.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl <;>
    simp [one_def, permToBrauer_one_ne_permToBrauer_swap,
      permToBrauer_one_ne_permToBrauer_swap.symm, hswap_ne_cc, hswap_ne_cc.symm,
      hone_ne_cc, hone_ne_cc.symm]

/-- For `k ≤ 2`, `BrauerAlgebra R δ k` is commutative over every commutative semiring `R`. -/
theorem mul_comm_of_le_two {δ : R} {k : ℕ} (hk : k ≤ 2) (x y : BrauerAlgebra R δ k) :
    x * y = y * x := by
  rcases le_or_gt k 1 with hk1 | hk2
  · exact (algEquivOfLeOne R δ hk1).symm.injective (by rw [map_mul, map_mul, mul_comm])
  · obtain rfl : k = 2 := by omega
    have hss : (of (permToBrauer (Equiv.swap (0 : Fin 2) 1)) *
        of (permToBrauer (Equiv.swap 0 1)) : BrauerAlgebra R δ 2) = 1 := by
      rw [of_permToBrauer_mul_of_permToBrauer, Equiv.swap_mul_self, one_def]
    have hee : (of (capCup (0 : Fin 2) 1) * of (capCup 0 1) : BrauerAlgebra R δ 2) =
        δ • of (capCup 0 1) := of_capCup_mul_of_capCup (by decide)
    have hse := of_permToBrauer_swap_mul_of_capCup (R := R) (δ := δ) (0 : Fin 2) 1
    have hes := of_capCup_mul_of_permToBrauer_swap (R := R) (δ := δ) (0 : Fin 2) 1
    rw [eq_smul_one_add_smul_swap_add_smul_capCup x, eq_smul_one_add_smul_swap_add_smul_capCup y]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hss, hee, hse, hes, smul_smul]
    module

/-- `Commute` packaging of `mul_comm_of_le_two` for `k ≤ 2`. -/
theorem commute_of_le_two {δ : R} {k : ℕ} (hk : k ≤ 2) (x y : BrauerAlgebra R δ k) :
    Commute x y := mul_comm_of_le_two hk x y

/-- For `3 ≤ k` over nontrivial `R`, `swap 0 1` and `swap 1 2` do not commute in `B_k(δ)`. -/
theorem exists_mul_ne_comm_of_three_le [Nontrivial R] {δ : R} {k : ℕ} (hk : 3 ≤ k) :
    ∃ x y : BrauerAlgebra R δ k, x * y ≠ y * x := by
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩; let i2 : Fin k := ⟨2, by omega⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap i0 i1; let τ : Equiv.Perm (Fin k) := Equiv.swap i1 i2
  refine ⟨of (permToBrauer σ), of (permToBrauer τ), fun h ↦ ?_⟩
  rw [of_permToBrauer_mul_of_permToBrauer, of_permToBrauer_mul_of_permToBrauer] at h
  have hcoeff := congrArg (fun z : BrauerAlgebra R δ k ↦ z.coeff (permToBrauer (σ * τ))) h
  have hne : σ * τ ≠ τ * σ := fun hστ ↦ by
    have h0 := Equiv.Perm.ext_iff.mp hστ i0
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    have h02 : i0 ≠ i2 := by simp [i0, i2]
    have h12 : i1 ≠ i2 := by simp [i1, i2]
    have hLHS : (σ * τ) i0 = i1 := by simp [σ, τ, Equiv.swap_apply_of_ne_of_ne h01 h02]
    have hRHS : (τ * σ) i0 = i2 := by simp [σ, τ]
    exact h12 (hLHS.symm.trans (h0.trans hRHS))
  simp [(permToBrauer_injective k).eq_iff, hne.symm] at hcoeff

/-- Over a nontrivial commutative semiring `R`, `BrauerAlgebra R δ k` is commutative iff `k ≤ 2`. -/
theorem forall_mul_comm_iff [Nontrivial R] {δ : R} {k : ℕ} :
    (∀ x y : BrauerAlgebra R δ k, x * y = y * x) ↔ k ≤ 2 := by
  refine ⟨fun hcomm ↦ by_contra fun hk ↦ ?_, mul_comm_of_le_two⟩
  obtain ⟨x, y, hxy⟩ := exists_mul_ne_comm_of_three_le (R := R) (δ := δ) (k := k) (by omega)
  exact hxy (hcomm x y)

end LowStrands

/-! ### 4. Two-Strand Discriminant, Artin–Wedderburn Decomposition & Semisimplicity -/

section TwoStrandDiscr

/-- The discriminant polynomial of the two-strand Brauer algebra is `4 * X ^ 2` in `ℤ[X]`. -/
@[simp, grind =] theorem discr_two : discr 2 = 4 * X ^ 2 := by
  have heval {R : Type} [CommRing R] (r : R) :
      (LinearMap.BilinForm.toMatrix (basis R r 2)
        (Algebra.regularTraceForm R (BrauerAlgebra R r 2))).det = 4 * r ^ 2 := by
    let e : Fin 3 ≃ BrauerDiagram 2 :=
      ⟨![permToBrauer 1, permToBrauer (Equiv.swap 0 1), capCup 0 1],
       fun D ↦ if D = capCup 0 1 then 2 else if D = permToBrauer (Equiv.swap 0 1) then 1 else 0,
       fun i ↦ by fin_cases i <;> simp,
       fun D ↦ by
         rcases D.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl <;>
           simp⟩
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_three]
    have htr (D D' : BrauerDiagram 2) :
        (LinearMap.BilinForm.toMatrix (basis R r 2)
          (Algebra.regularTraceForm R (BrauerAlgebra R r 2))) D D' =
          r ^ middleLoopCount D D' * ∑ E : BrauerDiagram 2,
            if composeDiagram (composeDiagram D D') E = E then
              r ^ middleLoopCount (composeDiagram D D') E else 0 := by
      simp only [LinearMap.BilinForm.toMatrix_apply, Algebra.regularTraceForm_apply, basis_apply]
      have hL : Algebra.lmul R (BrauerAlgebra R r 2) (of D * of D') =
          LinearMap.mulLeft R (of D * of D') :=
        LinearMap.ext fun x ↦ by
          rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.mulLeft_apply]
      rw [hL, trace_mulLeft_of_mul_of]
    have hswap_ne_cc : permToBrauer (Equiv.swap (0 : Fin 2) 1) ≠ capCup 0 1 :=
      permToBrauer_ne_capCup (by decide) _
    have hone_ne_cc : permToBrauer (1 : Equiv.Perm (Fin 2)) ≠ capCup 0 1 :=
      permToBrauer_ne_capCup (by decide) 1
    have hsum (F : BrauerDiagram 2 → R) : ∑ E : BrauerDiagram 2, F E =
        F (permToBrauer 1) + F (permToBrauer (Equiv.swap 0 1)) + F (capCup 0 1) := by
      rw [BrauerDiagram.univ_two, Finset.sum_insert, Finset.sum_pair hswap_ne_cc, add_assoc]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h ↦ h.elim permToBrauer_one_ne_permToBrauer_swap hone_ne_cc
    have he0 : e 0 = permToBrauer 1 := rfl
    have he1 : e 1 = permToBrauer (Equiv.swap 0 1) := rfl
    have he2 : e 2 = capCup 0 1 := rfl
    have hswap_ne_one := permToBrauer_one_ne_permToBrauer_swap.symm
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he0, he1, he2,
      htr, hsum, composeDiagram_permToBrauer_one_left, composeDiagram_permToBrauer_one_right,
      composeDiagram_permToBrauer, Equiv.swap_mul_self, composeDiagram_capCup_left_two,
      composeDiagram_capCup_right_two, middleLoopCount_two, hswap_ne_one,
      permToBrauer_one_ne_permToBrauer_swap, hswap_ne_cc, hswap_ne_cc.symm, hone_ne_cc,
      hone_ne_cc.symm, and_self, and_false, false_and, ↓reduceIte, pow_zero, pow_one]
    ring
  exact Polynomial.funext fun r ↦ by rw [← coe_aeval_eq_eval, aeval_discr, heval r]; simp

/-- Evaluating `discr 2` at `δ : R` over any commutative ring `R` yields `4 * δ ^ 2`. -/
@[grind =] theorem aeval_discr_two {R : Type*} [CommRing R] (δ : R) :
    aeval δ (discr 2) = 4 * δ ^ 2 := by
  rw [discr_two, map_mul, map_ofNat, map_pow, aeval_X]

end TwoStrandDiscr

section TwoStrandWedderburn

variable {R : Type*} [CommRing R]

variable (R) in
/-- Artin–Wedderburn map `BrauerAlgebra R δ 2 →ₐ[R] R × R × R` (`s ↦ (-1, 1, 1)`, `e ↦ (0, 0, δ)`).
-/
noncomputable def wedderburnHomTwo (δ : R) : BrauerAlgebra R δ 2 →ₐ[R] R × R × R :=
  liftTwo (-1, 1, 1) (0, 0, δ) (by ext <;> simp) (by ext <;> simp [smul_eq_mul])
    (by ext <;> simp) (by ext <;> simp)

/-- `wedderburnHomTwo R δ` sends `1` to `(1, 1, 1)` in `R × R × R`. -/
@[simp, grind =] theorem wedderburnHomTwo_one (δ : R) : wedderburnHomTwo R δ 1 = (1, 1, 1) :=
  map_one (wedderburnHomTwo R δ)

/-- `wedderburnHomTwo R δ` sends `of (permToBrauer (Equiv.swap 0 1))` to `(-1, 1, 1)`. -/
@[simp, grind =] theorem wedderburnHomTwo_of_permToBrauer_swap (δ : R) :
    wedderburnHomTwo R δ (of (permToBrauer (Equiv.swap 0 1))) = (-1, 1, 1) :=
  liftTwo_of_permToBrauer_swap _ _ _ _ _ _

/-- `wedderburnHomTwo R δ` sends `of (capCup 0 1)` to `(0, 0, δ)`. -/
@[simp, grind =] theorem wedderburnHomTwo_of_capCup (δ : R) :
    wedderburnHomTwo R δ (of (capCup 0 1)) = (0, 0, δ) :=
  liftTwo_of_capCup _ _ _ _ _ _

/-- Coordinate evaluation of `wedderburnHomTwo R δ` on `x : BrauerAlgebra R δ 2`. -/
@[grind =] theorem wedderburnHomTwo_apply (δ : R) (x : BrauerAlgebra R δ 2) :
    wedderburnHomTwo R δ x =
      (x.coeff (permToBrauer 1) - x.coeff (permToBrauer (Equiv.swap 0 1)),
       x.coeff (permToBrauer 1) + x.coeff (permToBrauer (Equiv.swap 0 1)),
       x.coeff (permToBrauer 1) + x.coeff (permToBrauer (Equiv.swap 0 1)) +
         x.coeff (capCup 0 1) * δ) := by
  conv_lhs => rw [eq_smul_one_add_smul_swap_add_smul_capCup x]
  simp only [map_add, map_smul, wedderburnHomTwo_one, wedderburnHomTwo_of_permToBrauer_swap,
    wedderburnHomTwo_of_capCup]
  ext <;> simp [sub_eq_add_neg]

/-- Explicit `R`-linear inverse `R × R × R →ₗ[R] BrauerAlgebra R δ 2` when `2` and `δ` are units. -/
noncomputable def wedderburnInvTwo {δ : R} (h2 : IsUnit (2 : R)) (hδ : IsUnit δ) :
    R × R × R →ₗ[R] BrauerAlgebra R δ 2 where
  toFun p :=
    ((↑h2.unit⁻¹ : R) * (p.1 + p.2.1)) • 1 +
      ((↑h2.unit⁻¹ : R) * (p.2.1 - p.1)) • of (permToBrauer (Equiv.swap 0 1)) +
      ((↑hδ.unit⁻¹ : R) * (p.2.2 - p.2.1)) • of (capCup 0 1)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; module
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module

/-- Definitional expansion of `wedderburnInvTwo h2 hδ p` in the two-strand diagram basis. -/
theorem wedderburnInvTwo_def {δ : R} (h2 : IsUnit (2 : R)) (hδ : IsUnit δ) (p : R × R × R) :
    wedderburnInvTwo h2 hδ p =
      ((↑h2.unit⁻¹ : R) * (p.1 + p.2.1)) • 1 +
        ((↑h2.unit⁻¹ : R) * (p.2.1 - p.1)) • of (permToBrauer (Equiv.swap 0 1)) +
        ((↑hδ.unit⁻¹ : R) * (p.2.2 - p.2.1)) • of (capCup 0 1) := by rfl

/-- `wedderburnHomTwo R δ` is a left inverse to `wedderburnInvTwo h2 hδ`. -/
@[simp, grind =] theorem wedderburnHomTwo_wedderburnInvTwo {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ)
    (p : R × R × R) : wedderburnHomTwo R δ (wedderburnInvTwo h2 hδ p) = p := by
  have hi2 : (↑h2.unit⁻¹ : R) * 2 = 1 := h2.val_inv_mul
  have hiδ : (↑hδ.unit⁻¹ : R) * δ = 1 := hδ.val_inv_mul
  rw [wedderburnInvTwo_def]
  simp only [map_add, map_smul, wedderburnHomTwo_one, wedderburnHomTwo_of_permToBrauer_swap,
    wedderburnHomTwo_of_capCup]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_neg, mul_zero, add_zero]
    exact (by ring : _ = ((↑h2.unit⁻¹ : R) * 2) * p.1).trans (by rw [hi2, one_mul])
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one,
      mul_zero, add_zero]
    exact (by ring : _ = ((↑h2.unit⁻¹ : R) * 2) * p.2.1).trans (by rw [hi2, one_mul])
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    exact (by ring : _ = ((↑h2.unit⁻¹ : R) * 2) * p.2.1 +
      ((↑hδ.unit⁻¹ : R) * δ) * (p.2.2 - p.2.1)).trans (by rw [hi2, hiδ]; ring)

/-- `wedderburnInvTwo h2 hδ` is a left inverse to `wedderburnHomTwo R δ`. -/
@[simp, grind =] theorem wedderburnInvTwo_wedderburnHomTwo {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ)
    (x : BrauerAlgebra R δ 2) : wedderburnInvTwo h2 hδ (wedderburnHomTwo R δ x) = x := by
  have hi2 (a : R) : (↑h2.unit⁻¹ : R) * (2 * a) = a := by
    rw [← mul_assoc, h2.val_inv_mul, one_mul]
  have hiδ (a : R) : (↑hδ.unit⁻¹ : R) * (a * δ) = a := by
    rw [mul_comm a δ, ← mul_assoc, hδ.val_inv_mul, one_mul]
  rw [wedderburnHomTwo_apply, wedderburnInvTwo_def]
  have hc1 : x.coeff (permToBrauer 1) - x.coeff (permToBrauer (Equiv.swap 0 1)) +
      (x.coeff (permToBrauer 1) + x.coeff (permToBrauer (Equiv.swap 0 1))) =
      2 * x.coeff (permToBrauer 1) := by ring
  have hc2 : x.coeff (permToBrauer 1) + x.coeff (permToBrauer (Equiv.swap 0 1)) -
      (x.coeff (permToBrauer 1) - x.coeff (permToBrauer (Equiv.swap 0 1))) =
      2 * x.coeff (permToBrauer (Equiv.swap 0 1)) := by ring
  rw [hc1, hc2, add_sub_cancel_left, hi2, hi2, hiδ,
    ← eq_smul_one_add_smul_swap_add_smul_capCup x]

variable (R) in
/-- Four-way `List.TFAE` for `wedderburnHomTwo R δ`: bijective, surjective, `IsUnit 2 ∧ IsUnit δ`,
or `IsUnit (aeval δ (discr 2))`. -/
theorem wedderburnHomTwo_bijective_tfae (δ : R) :
    List.TFAE
      [Function.Bijective (wedderburnHomTwo R δ),
       Function.Surjective (wedderburnHomTwo R δ),
       IsUnit (2 : R) ∧ IsUnit δ,
       IsUnit (aeval δ (discr 2))] := by
  tfae_have 1 → 2 := Function.Bijective.surjective
  tfae_have 2 → 3 := fun hsurj ↦ by
    obtain ⟨x, hx⟩ := hsurj (0, 1, 1); obtain ⟨y, hy⟩ := hsurj (0, 0, 1)
    rw [wedderburnHomTwo_apply] at hx hy
    have hx1 := congrArg Prod.fst hx; have hx2 := congrArg (fun p ↦ p.2.1) hx
    have h2 : 2 * x.coeff (permToBrauer 1) = 1 :=
      (by ring : _ = (x.coeff (permToBrauer 1) - x.coeff (permToBrauer (Equiv.swap 0 1))) +
        (x.coeff (permToBrauer 1) + x.coeff (permToBrauer (Equiv.swap 0 1)))).trans
        (by dsimp only at hx1 hx2; rw [hx1, hx2, zero_add])
    have hy2 := congrArg (fun p ↦ p.2.1) hy; have hy3 := congrArg (fun p ↦ p.2.2) hy
    dsimp only at hy2 hy3
    have hδ : δ * y.coeff (capCup 0 1) = 1 := by rw [mul_comm]; rwa [hy2, zero_add] at hy3
    exact ⟨isUnit_iff_exists_inv.mpr ⟨_, h2⟩, isUnit_iff_exists_inv.mpr ⟨_, hδ⟩⟩
  tfae_have 3 → 4 := fun ⟨h2, hδ⟩ ↦ by
    rw [aeval_discr_two, show (4 : R) = 2 * 2 by norm_num]
    exact (h2.mul h2).mul (hδ.pow 2)
  tfae_have 4 → 3 := fun h4 ↦ by
    rw [aeval_discr_two, show (4 : R) * δ ^ 2 = 2 * (2 * δ ^ 2) by ring] at h4
    have h2 : IsUnit (2 : R) := isUnit_of_mul_isUnit_left h4
    have h4' : IsUnit (2 * (2 * (δ * δ))) := by simpa [sq] using h4
    have hδ2 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right h4')
    exact ⟨h2, isUnit_of_mul_isUnit_left hδ2⟩
  tfae_have 3 → 1 := fun ⟨h2, hδ⟩ ↦
    ⟨Function.LeftInverse.injective (wedderburnInvTwo_wedderburnHomTwo h2 hδ),
      Function.RightInverse.surjective (wedderburnHomTwo_wedderburnInvTwo h2 hδ)⟩
  tfae_finish

/-- `wedderburnHomTwo R δ` is bijective if and only if both `2` and `δ` are units in `R`. -/
theorem bijective_wedderburnHomTwo_iff {δ : R} :
    Function.Bijective (wedderburnHomTwo R δ) ↔ IsUnit (2 : R) ∧ IsUnit δ :=
  (wedderburnHomTwo_bijective_tfae R δ).out 1 3

/-- Artin–Wedderburn isomorphism `BrauerAlgebra R δ 2 ≃ₐ[R] R × R × R` when `2` and `δ` are units.
-/
noncomputable def wedderburnAlgEquivTwo {δ : R} (h2 : IsUnit (2 : R)) (hδ : IsUnit δ) :
    BrauerAlgebra R δ 2 ≃ₐ[R] R × R × R :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (wedderburnHomTwo R δ).toLinearMap (wedderburnInvTwo h2 hδ)
      (LinearMap.ext (wedderburnHomTwo_wedderburnInvTwo h2 hδ))
      (LinearMap.ext (wedderburnInvTwo_wedderburnHomTwo h2 hδ)))
    (wedderburnHomTwo_one δ) (map_mul (wedderburnHomTwo R δ))

/-- Forward evaluation of `wedderburnAlgEquivTwo h2 hδ` agrees with `wedderburnHomTwo R δ`. -/
@[simp, grind =] theorem wedderburnAlgEquivTwo_apply {δ : R} (h2 : IsUnit (2 : R)) (hδ : IsUnit δ)
    (x : BrauerAlgebra R δ 2) : wedderburnAlgEquivTwo h2 hδ x = wedderburnHomTwo R δ x := by rfl

/-- Inverse evaluation of `(wedderburnAlgEquivTwo h2 hδ).symm` agrees with
`wedderburnInvTwo h2 hδ`. -/
@[simp, grind =] theorem wedderburnAlgEquivTwo_symm_apply {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ) (p : R × R × R) :
    (wedderburnAlgEquivTwo h2 hδ).symm p = wedderburnInvTwo h2 hδ p := by rfl

/-- Evaluating `wedderburnInvTwo h2 hδ` at `(1, 0, 0)` yields the primitive idempotent
`(↑h2.unit⁻¹ : R) • 1 - (↑h2.unit⁻¹ : R) • of (permToBrauer (Equiv.swap 0 1))`. -/
@[simp, grind =] theorem wedderburnInvTwo_one_zero_zero {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ) : wedderburnInvTwo h2 hδ (1, 0, 0) =
      (↑h2.unit⁻¹ : R) • 1 - (↑h2.unit⁻¹ : R) • of (permToBrauer (Equiv.swap 0 1)) := by
  rw [wedderburnInvTwo_def]; simp [neg_smul, sub_eq_add_neg]

/-- Evaluating `wedderburnInvTwo h2 hδ` at `(0, 1, 0)` yields the primitive idempotent
`(↑h2.unit⁻¹ : R) • 1 + (↑h2.unit⁻¹ : R) • of (permToBrauer (Equiv.swap 0 1)) -
(↑hδ.unit⁻¹ : R) • of (capCup 0 1)`. -/
@[simp, grind =] theorem wedderburnInvTwo_zero_one_zero {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ) : wedderburnInvTwo h2 hδ (0, 1, 0) =
      (↑h2.unit⁻¹ : R) • 1 + (↑h2.unit⁻¹ : R) • of (permToBrauer (Equiv.swap 0 1)) -
        (↑hδ.unit⁻¹ : R) • of (capCup 0 1) := by
  rw [wedderburnInvTwo_def]; simp [neg_smul, sub_eq_add_neg]

/-- Evaluating `wedderburnInvTwo h2 hδ` at `(0, 0, 1)` yields the primitive idempotent
`(↑hδ.unit⁻¹ : R) • of (capCup 0 1)`. -/
@[simp, grind =] theorem wedderburnInvTwo_zero_zero_one {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ) : wedderburnInvTwo h2 hδ (0, 0, 1) = (↑hδ.unit⁻¹ : R) • of (capCup 0 1) := by
  rw [wedderburnInvTwo_def]; simp

/-- `(wedderburnAlgEquivTwo h2 hδ).symm (1, 0, 0)` equals
`(↑h2.unit⁻¹ : R) • 1 - (↑h2.unit⁻¹ : R) • of (permToBrauer (Equiv.swap 0 1))`. -/
@[grind =] theorem wedderburnAlgEquivTwo_symm_one_zero_zero {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ) : (wedderburnAlgEquivTwo h2 hδ).symm (1, 0, 0) =
      (↑h2.unit⁻¹ : R) • 1 - (↑h2.unit⁻¹ : R) • of (permToBrauer (Equiv.swap 0 1)) :=
  wedderburnInvTwo_one_zero_zero h2 hδ

/-- `(wedderburnAlgEquivTwo h2 hδ).symm (0, 1, 0)` equals
`(↑h2.unit⁻¹ : R) • 1 + (↑h2.unit⁻¹ : R) • of (permToBrauer (Equiv.swap 0 1)) -
(↑hδ.unit⁻¹ : R) • of (capCup 0 1)`. -/
@[grind =] theorem wedderburnAlgEquivTwo_symm_zero_one_zero {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ) : (wedderburnAlgEquivTwo h2 hδ).symm (0, 1, 0) =
      (↑h2.unit⁻¹ : R) • 1 + (↑h2.unit⁻¹ : R) • of (permToBrauer (Equiv.swap 0 1)) -
        (↑hδ.unit⁻¹ : R) • of (capCup 0 1) :=
  wedderburnInvTwo_zero_one_zero h2 hδ

/-- `(wedderburnAlgEquivTwo h2 hδ).symm (0, 0, 1)` equals
`(↑hδ.unit⁻¹ : R) • of (capCup 0 1)`. -/
@[grind =] theorem wedderburnAlgEquivTwo_symm_zero_zero_one {δ : R} (h2 : IsUnit (2 : R))
    (hδ : IsUnit δ) : (wedderburnAlgEquivTwo h2 hδ).symm (0, 0, 1) =
      (↑hδ.unit⁻¹ : R) • of (capCup 0 1) :=
  wedderburnInvTwo_zero_zero_one h2 hδ

end TwoStrandWedderburn

section TwoStrandSemisimple

/-- In semisimple `BrauerAlgebra K δ 2`, any `z` with `z * z = 0` vanishes via `Ring.jacobson`. -/
private theorem eq_zero_of_sq_eq_zero_of_isSemisimple {K : Type*} [Field K] {δ : K}
    [IsSemisimpleRing (BrauerAlgebra K δ 2)] {z : BrauerAlgebra K δ 2} (hz : z * z = 0) :
    z = 0 := by
  have hart : IsArtinianRing (BrauerAlgebra K δ 2) := IsArtinianRing.of_finite K _
  have hjac : Ring.jacobson (BrauerAlgebra K δ 2) = ⊥ :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mp inferInstance
  have hmem : z ∈ Ring.jacobson (BrauerAlgebra K δ 2) := by
    let Ac : CommRing (BrauerAlgebra K δ 2) :=
      { (inferInstance : Ring (BrauerAlgebra K δ 2)) with mul_comm := mul_comm_of_le_two le_rfl }
    refine @Ring.mem_jacobson_iff (BrauerAlgebra K δ 2) Ac z |>.mpr fun y ↦ ?_
    have hzy : (z * y) * (z * y) = 0 := by
      rw [mul_assoc, ← mul_assoc y z y, mul_comm_of_le_two le_rfl y z, mul_assoc, ← mul_assoc z z,
        hz, zero_mul]
    have hmul : (z * y + 1) * (1 - z * y) = 1 := by
      rw [add_mul, mul_sub, mul_sub, hzy, mul_one, one_mul, one_mul, sub_zero]; abel
    exact isUnit_iff_exists.mpr
      ⟨1 - z * y, hmul, mul_comm_of_le_two le_rfl (1 - z * y) (z * y + 1) ▸ hmul⟩
  rwa [hjac, Submodule.mem_bot] at hmem

/-- **Characteristic-free semisimplicity of the two-strand Brauer algebra**: over an arbitrary
field `K`, `BrauerAlgebra K δ 2` is semisimple if and only if `(2 : K) ≠ 0` and `δ ≠ 0`. -/
theorem isSemisimpleRing_two_iff {K : Type*} [Field K] {δ : K} :
    IsSemisimpleRing (BrauerAlgebra K δ 2) ↔ (2 : K) ≠ 0 ∧ δ ≠ 0 := by
  refine ⟨fun hss ↦ ?_, fun ⟨h2, hδ⟩ ↦
    (wedderburnAlgEquivTwo h2.isUnit hδ.isUnit).toRingEquiv.symm.isSemisimpleRing⟩
  have hss_swap : (of (permToBrauer (Equiv.swap (0 : Fin 2) 1)) *
      of (permToBrauer (Equiv.swap 0 1)) : BrauerAlgebra K δ 2) = 1 := by
    rw [of_permToBrauer_mul_of_permToBrauer, Equiv.swap_mul_self, one_def]
  refine ⟨fun h20 ↦ ?_, fun hδ0 ↦ ?_⟩
  · let z : BrauerAlgebra K δ 2 := 1 + of (permToBrauer (Equiv.swap 0 1))
    have hz2 : z * z = 0 := by
      have hcalc : z * z = (2 : K) • z := by
        dsimp only [z]
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hss_swap, two_smul]; abel
      rw [hcalc, h20, zero_smul]
    have hc := congrArg (·.coeff (permToBrauer 1)) (eq_zero_of_sq_eq_zero_of_isSemisimple hz2)
    simp [z, one_def, permToBrauer_one_ne_permToBrauer_swap] at hc
  · subst hδ0
    have he2 : (of (capCup (0 : Fin 2) 1) * of (capCup 0 1) : BrauerAlgebra K 0 2) = 0 := by
      rw [of_capCup_mul_of_capCup (by decide), zero_smul]
    have hc := congrArg (·.coeff (capCup 0 1)) (eq_zero_of_sq_eq_zero_of_isSemisimple he2)
    simp at hc

/-- **Characteristic-free discriminant criterion on two strands**: over an arbitrary field `K`,
`BrauerAlgebra K δ 2` is semisimple iff `aeval δ (discr 2) ≠ 0`. -/
theorem isSemisimpleRing_two_iff_aeval_discr_ne_zero {K : Type*} [Field K] {δ : K} :
    IsSemisimpleRing (BrauerAlgebra K δ 2) ↔ aeval δ (discr 2) ≠ 0 := by
  rw [isSemisimpleRing_two_iff, aeval_discr_two, show (4 : K) = 2 * 2 by norm_num, mul_assoc,
    mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff two_ne_zero]
  tauto

/-- Non-vacuity witness: over `ℚ` at `δ = 1`, `BrauerAlgebra ℚ δ 2` is semisimple. -/
theorem exists_isSemisimpleRing_two : ∃ δ : ℚ, IsSemisimpleRing (BrauerAlgebra ℚ δ 2) :=
  ⟨1, isSemisimpleRing_two_iff.mpr ⟨by norm_num, one_ne_zero⟩⟩

/-- Non-tautology witness: over `ℚ` at `δ = 0`, `BrauerAlgebra ℚ δ 2` is not semisimple. -/
theorem exists_not_isSemisimpleRing_two : ∃ δ : ℚ, ¬ IsSemisimpleRing (BrauerAlgebra ℚ δ 2) :=
  ⟨0, fun h ↦ (isSemisimpleRing_two_iff.mp h).2 rfl⟩

end TwoStrandSemisimple

end BrauerAlgebra

end PaperLib
