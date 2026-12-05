module

public import PaperLib.AlgebraicTopology.Cellular.ReidemeisterTorsion.FoxJacobian
public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import PaperLib.KnotTheory.JonesPolynomial.Basic
public import TauCeti.KnotTheory.Burau.Reduced.Basic

import PaperLib.KnotTheory.Burau.HeckeTower
import PaperLib.KnotTheory.Braid.HalfTwist

/-!
# Fox Free Differential Realization, Garside Twists, and Three-Strand Faithfulness

Birman–Magnus–Peluso Fox differential realization of the unreduced Burau representation, explicit
unreduced and reduced Burau matrices of Garside's half-twist and central full twist, and
Magnus–Peluso faithfulness of the reduced and unreduced Burau representations on `B₂` and `B₃`.

## Main declarations

- `TauCeti.KnotTheory.uniformCyclicGroupHom`, `TauCeti.KnotTheory.uniformCyclicRingHom`,
  `TauCeti.KnotTheory.endFoxJacobian`, `TauCeti.KnotTheory.artinFoxJacobian`.
- `TauCeti.KnotTheory.endFoxJacobian_comp`, `TauCeti.KnotTheory.artinFoxJacobian_mul`,
  `TauCeti.KnotTheory.artinFoxJacobian_sigma`,
  `TauCeti.KnotTheory.artinFoxJacobian_eq_burau_reverse`,
  `TauCeti.KnotTheory.coe_burau_eq_artinFoxJacobian_reverse`.
- `TauCeti.KnotTheory.coe_burau_halfTwist_apply`, `TauCeti.KnotTheory.coe_burau_fullTwist`,
  `TauCeti.KnotTheory.coe_reducedBurauCol_halfTwist_apply`,
  `TauCeti.KnotTheory.coe_reducedBurauCol_fullTwist`,
  `TauCeti.KnotTheory.coe_reducedBurauCol_fullTwist_zpow`.
- `TauCeti.KnotTheory.burau_injective_of_reducedBurauCol_injective`,
  `TauCeti.KnotTheory.reducedBurauCol_two_injective_iff`,
  `TauCeti.KnotTheory.ker_reducedBurauCol_three_neg_one`,
  `TauCeti.KnotTheory.reducedBurauCol_three_injective_of_map_neg_one`,
  `TauCeti.KnotTheory.burau_three_injective_of_map_neg_one`,
  `TauCeti.KnotTheory.reducedBurauCol_three_laurent_injective`,
  `TauCeti.KnotTheory.burau_three_laurent_injective`,
  `TauCeti.KnotTheory.not_injective_reducedBurauCol_three_neg_one`.
-/

public section

open scoped LaurentPolynomial

namespace TauCeti.KnotTheory

/-! ### 1. Uniform Cyclic Specialization and the Artin–Fox Jacobian -/

section FoxJacobianAndChainRule
variable {R : Type*} [Ring R]

/-- The uniform cyclic group homomorphism `FreeGroup (Fin n) →* Rˣ` sending `FreeGroup.of k ↦ t`. -/
def uniformCyclicGroupHom (n : ℕ) (t : Rˣ) : FreeGroup (Fin n) →* Rˣ := FreeGroup.lift fun _ ↦ t

/-- Defining equation for `TauCeti.KnotTheory.uniformCyclicGroupHom` via `FreeGroup.lift`. -/
theorem uniformCyclicGroupHom_def (n : ℕ) (t : Rˣ) :
    uniformCyclicGroupHom n t = FreeGroup.lift fun _ ↦ t := (rfl)

/-- Evaluation of `uniformCyclicGroupHom` on a standard free generator `FreeGroup.of k`. -/
@[simp, grind =] theorem uniformCyclicGroupHom_of (n : ℕ) (t : Rˣ) (k : Fin n) :
    uniformCyclicGroupHom n t (FreeGroup.of k) = t := by
  rw [uniformCyclicGroupHom_def, FreeGroup.lift_apply_of]

/-- The uniform cyclic group-ring specialization `ℤ[FreeGroup (Fin n)] →+* R` extending
`Units.coeHom R ∘ uniformCyclicGroupHom n t`. -/
noncomputable def uniformCyclicRingHom (n : ℕ) (t : Rˣ) :
    MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R :=
  (MonoidAlgebra.lift ℤ R (FreeGroup (Fin n))
    ((Units.coeHom R).comp (uniformCyclicGroupHom n t))).toRingHom

/-- Defining equation for `TauCeti.KnotTheory.uniformCyclicRingHom` via `MonoidAlgebra.lift`. -/
theorem uniformCyclicRingHom_def (n : ℕ) (t : Rˣ) :
    uniformCyclicRingHom n t = (MonoidAlgebra.lift ℤ R (FreeGroup (Fin n))
      ((Units.coeHom R).comp (uniformCyclicGroupHom n t))).toRingHom := (rfl)

/-- Evaluation of `uniformCyclicRingHom` on a group basis element `MonoidAlgebra.of ℤ _ w`. -/
@[grind =] theorem uniformCyclicRingHom_of (n : ℕ) (t : Rˣ) (w : FreeGroup (Fin n)) :
    uniformCyclicRingHom n t (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) w) =
      (uniformCyclicGroupHom n t w : R) := by simp [uniformCyclicRingHom_def]

/-- Evaluation of `uniformCyclicRingHom` on a monomial `MonoidAlgebra.single w c`. -/
@[simp, grind =] theorem uniformCyclicRingHom_single (n : ℕ) (t : Rˣ) (w : FreeGroup (Fin n))
    (c : ℤ) : uniformCyclicRingHom n t (MonoidAlgebra.single w c) =
      c • (uniformCyclicGroupHom n t w : R) := by simp [uniformCyclicRingHom_def]

private lemma uniformCyclicRingHom_mapDomain {n m : ℕ} (t : Rˣ)
    (φ : FreeGroup (Fin m) →* FreeGroup (Fin n))
    (hφ : ∀ w, uniformCyclicGroupHom n t (φ w) = uniformCyclicGroupHom m t w)
    (u : MonoidAlgebra ℤ (FreeGroup (Fin m))) :
    uniformCyclicRingHom n t (MonoidAlgebra.mapDomainRingHom ℤ φ u) =
      uniformCyclicRingHom m t u := by
  have h : (uniformCyclicRingHom n t).comp (MonoidAlgebra.mapDomainRingHom ℤ φ) =
      uniformCyclicRingHom m t := MonoidAlgebra.ringHom_ext (fun _ ↦ by simp) fun g ↦ by
    rw [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      uniformCyclicRingHom_single, uniformCyclicRingHom_single, hφ]
  exact RingHom.congr_fun h u

/-- The `ρ`-evaluated Fox Jacobian `n × n` matrix of `φ : FreeGroup (Fin n) →* FreeGroup (Fin n)`
under `ρ : ℤ[FreeGroup (Fin n)] →+* R`. -/
noncomputable def endFoxJacobian {n : ℕ} (ρ : MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R)
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) : Matrix (Fin n) (Fin n) R :=
  PaperLib.FreeGroup.foxJacobianMatrix (fun a ↦ φ (FreeGroup.of a)) ρ

/-- Defining equation for `TauCeti.KnotTheory.endFoxJacobian` via
`PaperLib.FreeGroup.foxJacobianMatrix`. -/
theorem endFoxJacobian_def {n : ℕ} (ρ : MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R)
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    endFoxJacobian ρ φ =
      PaperLib.FreeGroup.foxJacobianMatrix (fun a ↦ φ (FreeGroup.of a)) ρ := (rfl)

/-- Entrywise evaluation of `endFoxJacobian ρ φ` at `(a, b)`. -/
@[simp, grind =] theorem endFoxJacobian_apply {n : ℕ}
    (ρ : MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R)
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (a b : Fin n) :
    endFoxJacobian ρ φ a b = ρ (FreeGroup.foxGroupDeriv b (φ (FreeGroup.of a))) := by
  rw [endFoxJacobian_def, PaperLib.FreeGroup.foxJacobianMatrix_apply]

/-- The Artin–Fox Jacobian matrix `J_{n, t}(b) ∈ M_n(R)` of `b : BraidGroup n` at `t : Rˣ`. -/
noncomputable def artinFoxJacobian (n : ℕ) (t : Rˣ) (b : BraidGroup n) : Matrix (Fin n) (Fin n) R :=
  endFoxJacobian (uniformCyclicRingHom n t) (BraidGroup.artinRep n b).toMonoidHom

/-- Defining equation for `TauCeti.KnotTheory.artinFoxJacobian` via `endFoxJacobian`. -/
theorem artinFoxJacobian_def (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    artinFoxJacobian n t b =
      endFoxJacobian (uniformCyclicRingHom n t) (BraidGroup.artinRep n b).toMonoidHom := (rfl)

/-- Entrywise evaluation of `artinFoxJacobian n t b` at `(a, c)`. -/
@[simp, grind =] theorem artinFoxJacobian_apply (n : ℕ) (t : Rˣ) (b : BraidGroup n)
    (a c : Fin n) : artinFoxJacobian n t b a c = uniformCyclicRingHom n t
      (FreeGroup.foxGroupDeriv c (BraidGroup.artinRep n b (FreeGroup.of a))) := by
  rw [artinFoxJacobian_def, endFoxJacobian_apply, MulEquiv.coe_toMonoidHom]

/-- The evaluated Fox Jacobian of `MonoidHom.id` on `FreeGroup (Fin n)` is `1`. -/
@[simp, grind =] theorem endFoxJacobian_id {n : ℕ} (ρ : MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R) :
    endFoxJacobian ρ (MonoidHom.id (FreeGroup (Fin n))) = 1 := by
  ext a b; rw [endFoxJacobian_apply, MonoidHom.id_apply, FreeGroup.foxGroupDeriv_of,
    Matrix.one_apply]; split_ifs <;> simp

/-- **Contravariant Fox Chain Rule**: the Fox Jacobian of `φ.comp θ` factors as the product of the
`φ`-twisted Fox Jacobian of `θ` and the Fox Jacobian of `φ`. -/
theorem endFoxJacobian_comp {n : ℕ} (ρ : MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R)
    (φ θ : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    endFoxJacobian ρ (φ.comp θ) =
      endFoxJacobian (ρ.comp (MonoidAlgebra.mapDomainRingHom ℤ φ)) θ * endFoxJacobian ρ φ := by
  rw [endFoxJacobian_def, endFoxJacobian_def, endFoxJacobian_def]
  simpa only [show FreeGroup.lift (fun a ↦ φ (FreeGroup.of a)) = φ from
    FreeGroup.ext_hom _ _ fun _ ↦ by simp, MonoidHom.comp_apply] using
    PaperLib.FreeGroup.foxJacobianMatrix_lift (fun a : Fin n ↦ θ (FreeGroup.of a))
      (fun a : Fin n ↦ φ (FreeGroup.of a)) ρ

/-- Every braid `b : BraidGroup n` preserves `uniformCyclicGroupHom n t` under `artinRep n`. -/
@[simp, grind =] theorem uniformCyclicGroupHom_artinRep (n : ℕ) (t : Rˣ) (b : BraidGroup n)
    (w : FreeGroup (Fin n)) :
    uniformCyclicGroupHom n t (BraidGroup.artinRep n b w) = uniformCyclicGroupHom n t w := by
  induction b using BraidGroup.sigma_induction_on generalizing w with
  | sigma i =>
    refine DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun k ↦ ?_ :
      (uniformCyclicGroupHom n t).comp (BraidGroup.artinRep n (BraidGroup.sigma i)).toMonoidHom =
        uniformCyclicGroupHom n t) w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, BraidGroup.artinRep_sigma,
      BraidGroup.artinAut_of, uniformCyclicGroupHom_of]
    by_cases hk₁ : k = BraidGroup.strand i
    · subst hk₁; simp [BraidGroup.artinGen_strand]
    · by_cases hk₂ : k = BraidGroup.strandSucc i
      · subst hk₂; simp [BraidGroup.artinGen_strandSucc]
      · simp [BraidGroup.artinGen_of_ne i hk₁ hk₂]
  | one => simp
  | mul x y ihx ihy => rw [map_mul, MulAut.mul_apply, ihx, ihy]
  | inv x ihx =>
    rw [map_inv, MulAut.inv_def]
    exact (ihx ((BraidGroup.artinRep n x).symm w)).symm.trans (by simp)

/-- Every braid `b : BraidGroup n` preserves `uniformCyclicRingHom n t` under the induced group-ring
automorphism of `ℤ[FreeGroup (Fin n)]`. -/
@[grind =] theorem uniformCyclicRingHom_mapDomain_artinRep (n : ℕ) (t : Rˣ) (b : BraidGroup n)
    (u : MonoidAlgebra ℤ (FreeGroup (Fin n))) : uniformCyclicRingHom n t
      (MonoidAlgebra.mapDomainRingHom ℤ (BraidGroup.artinRep n b).toMonoidHom u) =
      uniformCyclicRingHom n t u :=
  uniformCyclicRingHom_mapDomain t _ (uniformCyclicGroupHom_artinRep n t b) u

/-- Coerced `MonoidAlgebra.mapDomain` form of `uniformCyclicRingHom_mapDomain_artinRep`. -/
@[simp, grind =] theorem uniformCyclicRingHom_mapDomain_coe_artinRep (n : ℕ) (t : Rˣ)
    (b : BraidGroup n) (u : MonoidAlgebra ℤ (FreeGroup (Fin n))) :
    uniformCyclicRingHom n t (MonoidAlgebra.mapDomain (BraidGroup.artinRep n b) u) =
      uniformCyclicRingHom n t u :=
  uniformCyclicRingHom_mapDomain_artinRep n t b u

private lemma uniformCyclicGroupHom_map_castSucc (m : ℕ) (t : Rˣ) (w : FreeGroup (Fin m)) :
    uniformCyclicGroupHom (m + 1) t (FreeGroup.map Fin.castSucc w) = uniformCyclicGroupHom m t w :=
  DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun _ ↦ by simp :
    (uniformCyclicGroupHom (m + 1) t).comp (FreeGroup.map Fin.castSucc) =
      uniformCyclicGroupHom m t) w

/-- On `orderedGenProd n = x_0 ⋯ x_{n - 1}`, `uniformCyclicGroupHom n t` evaluates to `t ^ n`. -/
@[simp, grind =] theorem uniformCyclicGroupHom_orderedGenProd (n : ℕ) (t : Rˣ) :
    uniformCyclicGroupHom n t (BraidGroup.orderedGenProd n) = t ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [BraidGroup.orderedGenProd_succ_castSucc, map_mul,
      uniformCyclicGroupHom_map_castSucc, uniformCyclicGroupHom_of, ih, pow_succ]

/-- Under `uniformCyclicRingHom n t`, the `k`-th Fox partial derivative of `orderedGenProd n`
evaluates to `(t : R) ^ (k : ℕ)`. -/
@[simp, grind =] theorem uniformCyclicRingHom_foxGroupDeriv_orderedGenProd (n : ℕ) (t : Rˣ)
    (k : Fin n) : uniformCyclicRingHom n t (FreeGroup.foxGroupDeriv k (BraidGroup.orderedGenProd n))
      = (t : R) ^ (k : ℕ) := by
  induction n with
  | zero => exact k.elim0
  | succ m ih =>
    rw [BraidGroup.orderedGenProd_succ_castSucc, FreeGroup.foxGroupDeriv_mul]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [FreeGroup.foxGroupDeriv_castSucc_last, FreeGroup.foxGroupDeriv_of_self, zero_add,
        mul_one, uniformCyclicRingHom_of, Fin.val_last, uniformCyclicGroupHom_map_castSucc,
        uniformCyclicGroupHom_orderedGenProd, Units.val_pow_eq_pow_val]
    · rw [FreeGroup.foxGroupDeriv_castSucc_self,
        FreeGroup.foxGroupDeriv_of_ne (Fin.castSucc_ne_last j).symm, mul_zero, add_zero,
        Fin.val_castSucc, uniformCyclicRingHom_mapDomain t _
          (uniformCyclicGroupHom_map_castSucc m t), ih j]

/-- The Artin–Fox Jacobian of `1 : BraidGroup n` is `1`. -/
@[simp, grind =] theorem artinFoxJacobian_one (n : ℕ) (t : Rˣ) : artinFoxJacobian n t 1 = 1 := by
  rw [artinFoxJacobian_def, show (BraidGroup.artinRep n 1).toMonoidHom = .id _ from
    MonoidHom.ext fun _ ↦ by simp, endFoxJacobian_id]

/-- Contravariant multiplicativity:
`artinFoxJacobian n t (b₁ * b₂) = artinFoxJacobian n t b₂ * artinFoxJacobian n t b₁`. -/
theorem artinFoxJacobian_mul (n : ℕ) (t : Rˣ) (b₁ b₂ : BraidGroup n) :
    artinFoxJacobian n t (b₁ * b₂) = artinFoxJacobian n t b₂ * artinFoxJacobian n t b₁ := by
  rw [artinFoxJacobian_def, show (BraidGroup.artinRep n (b₁ * b₂)).toMonoidHom =
      (BraidGroup.artinRep n b₁).toMonoidHom.comp (BraidGroup.artinRep n b₂).toMonoidHom from
    MonoidHom.ext fun _ ↦ by rw [map_mul]; rfl, endFoxJacobian_comp,
    show (uniformCyclicRingHom n t).comp
        (MonoidAlgebra.mapDomainRingHom ℤ (BraidGroup.artinRep n b₁).toMonoidHom) =
      uniformCyclicRingHom n t from
    RingHom.ext (uniformCyclicRingHom_mapDomain_artinRep n t b₁),
    ← artinFoxJacobian_def, ← artinFoxJacobian_def]

/-- On each elementary crossing `sigma i`, `artinFoxJacobian n t (sigma i)` equals
`burauMatrix (t : R) i`. -/
@[simp, grind =] theorem artinFoxJacobian_sigma (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    artinFoxJacobian n t (BraidGroup.sigma i) = burauMatrix (t : R) i := by
  ext a b; rw [artinFoxJacobian_apply, BraidGroup.artinRep_sigma, BraidGroup.artinAut_of]
  have hne := BraidGroup.strand_ne_strandSucc i
  by_cases ha₁ : a = BraidGroup.strand i
  · subst ha₁; rw [BraidGroup.artinGen_strand, FreeGroup.foxGroupDeriv_conj]
    by_cases hb₁ : b = BraidGroup.strand i
    · subst hb₁; simp [FreeGroup.foxGroupDeriv_of_ne hne.symm, mul_inv_cancel_right]
    · by_cases hb₂ : b = BraidGroup.strandSucc i
      · subst hb₂; simp [FreeGroup.foxGroupDeriv_of_ne hne]
      · simp [FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₁),
          FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₂), burauMatrix_apply, burauRow_apply,
          hb₁, hb₂, Ne.symm hb₁]
  · by_cases ha₂ : a = BraidGroup.strandSucc i
    · subst ha₂; rw [BraidGroup.artinGen_strandSucc]
      by_cases hb₁ : b = BraidGroup.strand i
      · subst hb₁; simp
      · rw [FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₁), map_zero]
        by_cases hb₂ : b = BraidGroup.strandSucc i
        · subst hb₂; simp
        · simp [burauMatrix_apply, burauRow_apply, hb₁, hb₂, Ne.symm hb₂]
    · rw [BraidGroup.artinGen_of_ne i ha₁ ha₂, FreeGroup.foxGroupDeriv_of,
        burauMatrix_apply_of_ne (t : R) i ha₁ ha₂]; split_ifs <;> simp
end FoxJacobianAndChainRule

/-! ### 2. Birman–Magnus–Peluso Identification and Garside Twists -/

section IdentificationAndGarsideTwists
variable {R : Type*} [CommRing R]

/-- **Birman–Magnus–Peluso Identification**: for every braid `b : BraidGroup n` and `t : Rˣ`,
`artinFoxJacobian n t b` equals the unreduced Burau matrix of `BraidGroup.reverse b`. -/
theorem artinFoxJacobian_eq_burau_reverse (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    artinFoxJacobian n t b = (burau n t (BraidGroup.reverse b) : Matrix (Fin n) (Fin n) R) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => rw [artinFoxJacobian_sigma, BraidGroup.reverse_sigma, burau_sigma, coe_burauGL]
  | one => rw [artinFoxJacobian_one, BraidGroup.reverse_one, map_one, Units.val_one]
  | mul x y ihx ihy =>
    rw [artinFoxJacobian_mul, BraidGroup.reverse_mul, map_mul, Units.val_mul, ihx, ihy]
  | inv x ihx =>
    have hmul : artinFoxJacobian n t x * artinFoxJacobian n t x⁻¹ = 1 := by
      rw [← artinFoxJacobian_mul, inv_mul_cancel, artinFoxJacobian_one]
    have hbur : (burau n t (BraidGroup.reverse x⁻¹) : Matrix (Fin n) (Fin n) R) *
        (burau n t (BraidGroup.reverse x) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [BraidGroup.reverse_inv, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one]
    rw [ihx] at hmul; exact (left_inv_eq_right_inv hbur hmul).symm

/-- Dual form of the Birman–Magnus–Peluso identification: the unreduced Burau matrix of
`b : BraidGroup n` equals `artinFoxJacobian n t (BraidGroup.reverse b)`. -/
theorem coe_burau_eq_artinFoxJacobian_reverse (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    (burau n t b : Matrix (Fin n) (Fin n) R) = artinFoxJacobian n t (BraidGroup.reverse b) := by
  rw [artinFoxJacobian_eq_burau_reverse, BraidGroup.reverse_reverse]

private lemma coe_burau_strandIncl_entries {n : ℕ} (t : Rˣ) (g : BraidGroup (n + 1)) :
    (∀ i j : Fin (n + 1), (burau (n + 2) t (BraidGroup.strandIncl g) : Matrix _ _ R)
        i.castSucc j.castSucc = (burau (n + 1) t g : Matrix _ _ R) i j) ∧
    (∀ j : Fin (n + 1), (burau (n + 2) t (BraidGroup.strandIncl g) : Matrix _ _ R)
        (Fin.last (n + 1)) j.castSucc = 0) ∧
    (∀ a : Fin (n + 2), (burau (n + 2) t (BraidGroup.strandIncl g) : Matrix _ _ R)
        a (Fin.last (n + 1)) = if a = Fin.last (n + 1) then 1 else 0) := by
  have hcc (i j : Fin (n + 1)) : (burau (n + 2) t (BraidGroup.strandIncl g) :
      Matrix (Fin (n + 2)) (Fin (n + 2)) R) i.castSucc j.castSucc =
      (burau (n + 1) t g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j := by
    simpa only [Matrix.submatrix_apply] using
      congrArg (fun M : Matrix _ _ R ↦ M i j) (submatrix_burau_strandIncl t g)
  refine ⟨hcc, fun j ↦ ?_, fun a ↦ ?_⟩
  · have h1 := congrFun (vecMul_burau_geom t (BraidGroup.strandIncl g)) j.castSucc
    have h0 := congrFun (vecMul_burau_geom t g) j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] at h1
    rw [Matrix.vecMul, dotProduct] at h0; simp_rw [Fin.val_castSucc, hcc] at h1; rw [h0] at h1
    exact ((Units.isUnit t).pow (Fin.last (n + 1) : ℕ)).mul_right_eq_zero.mp
      (by linear_combination h1)
  · simpa only [Matrix.col_apply, Pi.single_apply, eq_comm] using
      congrFun (col_burau_strandIncl_last t g) a

private lemma coe_burau_fullDescSweep_apply :
    ∀ (m : ℕ) (t : Rˣ) (c b : Fin (m + 1)),
      (burau (m + 1) t (PaperLib.BraidGroup.fullDescSweep m) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) R) c b =
        if (b : ℕ) = 0 then if (c : ℕ) < m then 1 - (t : R) else 1
        else if (c : ℕ) + 1 = (b : ℕ) then (t : R) else 0
  | 0, _, c, b => by
    fin_cases c; fin_cases b; simp [PaperLib.BraidGroup.fullDescSweep_zero]
  | m + 1, t, c, b => by
    obtain ⟨hcc, hlc, hlr⟩ :=
      coe_burau_strandIncl_entries t (PaperLib.BraidGroup.fullDescSweep m)
    rw [PaperLib.BraidGroup.fullDescSweep_succ, map_mul, Units.val_mul, burau_sigma, coe_burauGL,
      ← Matrix.col_apply (burauMatrix _ _ * _) b c, Matrix.col_mul_eq_mulVec_col,
      burauMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, burauRow_dotProduct,
      Matrix.col_apply, Matrix.col_apply, Matrix.col_apply, mul_comm, burauCol_apply]
    simp only [show BraidGroup.strand (n := m + 2) (Fin.last m) = (Fin.last m).castSucc from
        Fin.ext (by simp),
      show BraidGroup.strandSucc (n := m + 2) (Fin.last m) = Fin.last (m + 1) from
        Fin.ext (by simp)]
    induction b using Fin.lastCases with
    | last =>
      rw [hlr, hlr, hlr]
      simp only [Fin.castSucc_ne_last, ↓reduceIte,
        show ¬ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = 0 by simp]
      refine Fin.lastCases (by simp [(Fin.castSucc_ne_last _).symm]) (fun k ↦ ?_) c
      by_cases hk : k = Fin.last m
      · subst hk; simp
      · simp [hk, show (k : ℕ) ≠ m from fun heq ↦ hk (Fin.ext heq)]
    | cast d =>
      rw [hcc, hlc, sub_zero, coe_burau_fullDescSweep_apply m t (Fin.last m) d]
      induction c using Fin.lastCases with
      | last =>
        rw [hlc]; simp only [(Fin.castSucc_ne_last _).symm, ↓reduceIte, Fin.val_last,
          Fin.val_castSucc]
        by_cases hd0 : (d : ℕ) = 0
        · simp [hd0]
        · simp [hd0, show m + 1 ≠ (d : ℕ) by have := d.isLt; omega,
            show m + 1 + 1 ≠ (d : ℕ) by have := d.isLt; omega]
      | cast k =>
        rw [hcc, coe_burau_fullDescSweep_apply m t k d]
        simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte, sub_zero,
          Fin.val_castSucc, Fin.val_last]
        by_cases hk : k = Fin.last m
        · subst hk; by_cases hd0 : (d : ℕ) = 0
          · simp [hd0, Nat.lt_succ_self m]
          · simp [hd0, show m + 1 ≠ (d : ℕ) by have := d.isLt; omega]
        · have hlt_k : (k : ℕ) < m := by
            have := k.isLt; have hne : (k : ℕ) ≠ m := fun heq ↦ hk (Fin.ext heq); omega
          simp [hk, hlt_k, show (k : ℕ) < m + 1 by omega]

/-- Entrywise formula for the unreduced Burau matrix of Garside's positive half-twist
`BraidGroup.halfTwist n`: `(1 - t) t^b` above the anti-diagonal (`a + b < n - 1`), `t^b` on the
anti-diagonal (`a + b = n - 1`), and `0` below the anti-diagonal (`a + b > n - 1`). -/
theorem coe_burau_halfTwist_apply :
    ∀ (n : ℕ) (t : Rˣ) (a b : Fin n),
      (burau n t (BraidGroup.halfTwist n) : Matrix (Fin n) (Fin n) R) a b =
        if (a : ℕ) + (b : ℕ) < n - 1 then (1 - (t : R)) * (t : R) ^ (b : ℕ)
        else if (a : ℕ) + (b : ℕ) = n - 1 then (t : R) ^ (b : ℕ) else 0
  | 0, _, a, _ => a.elim0
  | 1, _, a, b => by fin_cases a; fin_cases b; simp [BraidGroup.halfTwist_one]
  | n + 2, t, a, b => by
    obtain ⟨hcc, hlc, hlr⟩ := coe_burau_strandIncl_entries t (BraidGroup.halfTwist (n + 1))
    rw [PaperLib.BraidGroup.halfTwist_succ_succ, map_mul, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_castSucc]
    induction a using Fin.lastCases with
    | last =>
      rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hlc, zero_mul]), zero_add, hlr, ite_eq_left rfl,
        one_mul, coe_burau_fullDescSweep_apply (n + 1) t (Fin.last (n + 1)) b]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, show n + 2 - 1 = n + 1 by omega]
      by_cases hb0 : (b : ℕ) = 0
      · simp [hb0]
      · simp [hb0, show ¬ (n + 1 + (b : ℕ) < n + 1) by omega,
          show n + 1 + 1 ≠ (b : ℕ) by have := b.isLt; omega]
    | cast i =>
      rw [hlr, ite_eq_right (Fin.castSucc_ne_last i), zero_mul, add_zero]; simp_rw [hcc]
      induction b using Fin.cases with
      | zero =>
        have hdesc (k : Fin (n + 1)) :
            (burau (n + 2) t (PaperLib.BraidGroup.fullDescSweep (n + 1)) :
              Matrix (Fin (n + 2)) (Fin (n + 2)) R) k.castSucc 0 = 1 - (t : R) := by
          rw [coe_burau_fullDescSweep_apply (n + 1) t k.castSucc 0]; simp [k.isLt]
        have hrow : ∑ k : Fin (n + 1), (burau (n + 1) t (BraidGroup.halfTwist (n + 1)) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k = 1 := by
          simpa [Matrix.mulVec, dotProduct] using
            congrFun (burau_mulVec_one t (BraidGroup.halfTwist (n + 1))) i
        simp_rw [hdesc, ← Finset.sum_mul]; rw [hrow, one_mul, Fin.val_castSucc, Fin.val_zero]
        simp [show n + 2 - 1 = n + 1 by omega, i.isLt]
      | succ d =>
        have hd_ne : ¬ ((d.succ : Fin (n + 2)) : ℕ) = 0 := by simp
        rw [Finset.sum_eq_single d
          (fun k _ hkd ↦ by
            rw [coe_burau_fullDescSweep_apply (n + 1) t k.castSucc d.succ, ite_eq_right hd_ne,
              ite_eq_right (by simp only [Fin.val_castSucc, Fin.val_succ]; intro heq
                               exact hkd (Fin.ext (by omega))), mul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
          coe_burau_fullDescSweep_apply (n + 1) t d.castSucc d.succ, ite_eq_right hd_ne,
          ite_eq_left (by simp : (d.castSucc : ℕ) + 1 = (d.succ : ℕ)),
          coe_burau_halfTwist_apply (n + 1) t i d, Fin.val_castSucc, Fin.val_succ]
        simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, pow_succ]
        split_ifs <;> first | omega | ring

/-- Entrywise formula for the reduced Burau matrix of Garside's half-twist `BraidGroup.halfTwist n`
in the Burau-column basis: anti-diagonal monomial entries `-t ^ (j + 1)` when `i + j = n - 2` and
`0` otherwise. -/
theorem coe_reducedBurauCol_halfTwist_apply (n : ℕ) (t : Rˣ) (i j : Fin (n - 1)) :
    (reducedBurauCol n t (BraidGroup.halfTwist n) :
        Matrix (Fin (n - 1)) (Fin (n - 1)) R) i j =
      if (i : ℕ) + (j : ℕ) = n - 2 then -((t : R) ^ ((j : ℕ) + 1)) else 0 := by
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) R := Matrix.of fun k l : Fin (n - 1) ↦
    if (k : ℕ) + (l : ℕ) = n - 2 then -((t : R) ^ ((l : ℕ) + 1)) else 0
  suffices hM : (reducedBurauCol n t (BraidGroup.halfTwist n) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) R) = A by
    simpa only [A, Matrix.of_apply] using congrArg (fun M : Matrix _ _ R ↦ M i j) hM
  have hinter : (burau n t (BraidGroup.halfTwist n) : Matrix (Fin n) (Fin n) R) *
      burauColMatrix n (t : R) = burauColMatrix n (t : R) * A := by
    ext a k
    rw [mul_burauColMatrix_apply, dotProduct_burauCol, coe_burau_halfTwist_apply,
      coe_burau_halfTwist_apply, BraidGroup.val_strand, BraidGroup.val_strandSucc]
    set k_rev : Fin (n - 1) := ⟨n - 2 - (k : ℕ), by have := k.isLt; omega⟩
    have hmulA : (burauColMatrix n (t : R) * A) a k =
        -(burauCol (t : R) k_rev a * (t : R) ^ ((k : ℕ) + 1)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k_rev
        (fun l _ hlk ↦ by
          simp [A, show (l : ℕ) + (k : ℕ) ≠ n - 2 from fun heq ↦
            hlk (Fin.ext (by simp [k_rev]; have := k.isLt; omega))])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [A, show (k_rev : ℕ) + (k : ℕ) = n - 2 by simp [k_rev]; have := k.isLt; omega]
    rw [hmulA, burauCol_apply]
    have hst : (BraidGroup.strand k_rev : ℕ) = n - 2 - (k : ℕ) := by simp [k_rev]
    have hss : (BraidGroup.strandSucc k_rev : ℕ) = n - 1 - (k : ℕ) := by
      simp [k_rev]; have := k.isLt; omega
    by_cases ha1 : a = BraidGroup.strand k_rev
    · subst ha1; rw [ite_eq_left rfl, ite_eq_right (BraidGroup.strand_ne_strandSucc k_rev), hst]
      have := k.isLt; simp only [pow_succ]; split_ifs <;> first | omega | ring
    · rw [ite_eq_right ha1]; by_cases ha2 : a = BraidGroup.strandSucc k_rev
      · subst ha2; rw [ite_eq_left rfl, hss]
        have := k.isLt; simp only [pow_succ]; split_ifs <;> first | omega | ring
      · rw [ite_eq_right ha2, sub_zero, zero_mul, neg_zero]
        have hane1 : (a : ℕ) ≠ n - 2 - (k : ℕ) := fun heq ↦ ha1 (Fin.ext (heq.trans hst.symm))
        have hane2 : (a : ℕ) ≠ n - 1 - (k : ℕ) := fun heq ↦ ha2 (Fin.ext (heq.trans hss.symm))
        have := k.isLt; simp only [pow_succ]; split_ifs <;> first | omega | ring
  rw [reducedBurauCol_eq, Matrix.mul_assoc, hinter, ← Matrix.mul_assoc,
    burauCoordMatrix_mul_burauColMatrix, Matrix.one_mul]

/-- In the Burau-column basis of the reduced Burau representation, the central full twist
`BraidGroup.fullTwist n` acts by pure scalar multiplication `(t : R) ^ n • 1`. -/
@[simp, grind =] theorem coe_reducedBurauCol_fullTwist (n : ℕ) (t : Rˣ) :
    (reducedBurauCol n t (BraidGroup.fullTwist n) :
        Matrix (Fin (n - 1)) (Fin (n - 1)) R) = ((t : R) ^ n) • 1 := by
  rw [BraidGroup.fullTwist_def, sq, map_mul, Units.val_mul]; ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  set i_rev : Fin (n - 1) := ⟨n - 2 - (i : ℕ), by have := i.isLt; omega⟩
  rw [Finset.sum_eq_single i_rev
    (fun k _ hki ↦ by
      rw [coe_reducedBurauCol_halfTwist_apply, ite_eq_right (fun heq ↦
        hki (Fin.ext (by simp [i_rev]; have := i.isLt; omega))), zero_mul])
    (fun h ↦ (h (Finset.mem_univ _)).elim),
    coe_reducedBurauCol_halfTwist_apply, coe_reducedBurauCol_halfTwist_apply,
    ite_eq_left (by simp [i_rev]; have := i.isLt; omega)]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left (by simp [i_rev]; have := i.isLt; omega), ite_eq_left rfl, mul_one,
      neg_mul_neg, ← pow_add]; congr 1; simp [i_rev]; have := i.isLt; omega
  · rw [ite_eq_right (fun heq ↦ hij (Fin.ext (by
      simp [i_rev] at heq; have := i.isLt; have := j.isLt; omega))),
      ite_eq_right hij, mul_zero, mul_zero]

/-- Every integer power `fullTwist n ^ k` (`k : ℤ`) acts in the reduced Burau representation by
scalar multiplication by `t ^ ((n : ℤ) * k)`. -/
theorem coe_reducedBurauCol_fullTwist_zpow (n : ℕ) (t : Rˣ) (k : ℤ) :
    (reducedBurauCol n t (BraidGroup.fullTwist n ^ k) :
        Matrix (Fin (n - 1)) (Fin (n - 1)) R) = ((t ^ ((n : ℤ) * k) : Rˣ) : R) • 1 := by
  have hf : reducedBurauCol n t (BraidGroup.fullTwist n) =
      Matrix.GeneralLinearGroup.scalar (Fin (n - 1)) (t ^ n) := Units.ext (by
    rw [coe_reducedBurauCol_fullTwist, Matrix.GeneralLinearGroup.coe_scalar]
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply])
  rw [map_zpow, hf, ← map_zpow, ← zpow_natCast t n, ← zpow_mul,
    Matrix.GeneralLinearGroup.coe_scalar]; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- Matrix form of the unreduced Burau matrix of the central full twist `BraidGroup.fullTwist n`:
`β_{n, t}(Δ_n²) = t^n I_n + (1 - t) 1_n γ_n(t)`. -/
theorem coe_burau_fullTwist (n : ℕ) (t : Rˣ) :
    (burau n t (BraidGroup.fullTwist n) : Matrix (Fin n) (Fin n) R) =
      ((t : R) ^ n) • (1 : Matrix (Fin n) (Fin n) R) + (1 - (t : R)) •
        Matrix.vecMulVec (1 : Fin n → R) (fun k : Fin n ↦ (t : R) ^ (k : ℕ)) := by
  cases n with
  | zero => ext a; exact a.elim0
  | succ m =>
    let F : Matrix (Fin (m + 1)) (Fin (m + 1)) R := burau (m + 1) t (BraidGroup.fullTwist (m + 1))
    let H : Matrix (Fin (m + 1)) (Fin (m + 1)) R := burau (m + 1) t (BraidGroup.halfTwist (m + 1))
    have hMC : F * (burauColMatrix (m + 1) (t : R) * burauCoordMatrix (m + 1) (t : R)) =
        ((t : R) ^ (m + 1)) •
          (burauColMatrix (m + 1) (t : R) * burauCoordMatrix (m + 1) (t : R)) := by
      rw [← Matrix.mul_assoc, show F * burauColMatrix (m + 1) (t : R) = _ from
        burau_mul_burauColMatrix t (BraidGroup.fullTwist (m + 1)), coe_reducedBurauCol_fullTwist,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [burauColMatrix_mul_burauCoordMatrix, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_vecMulVec, smul_sub] at hMC
    have hcol0 : F.mulVec (Pi.single 0 1) = (1 - (t : R)) • (1 : Fin (m + 1) → R) +
        ((t : R) ^ (m + 1)) • Pi.single (0 : Fin (m + 1)) 1 := by
      funext a
      have hFH : F = H * H := by simp [F, H, BraidGroup.fullTwist_def, sq]
      rw [Matrix.mulVec_single_one, Matrix.col_apply, hFH, Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : ∑ k : Fin m, H a k.castSucc * H k.castSucc 0 =
          (1 - (t : R)) * (1 - H a (Fin.last m)) := by
        have hk0 (k : Fin m) : H k.castSucc 0 = 1 - (t : R) := by
          simp [H, coe_burau_halfTwist_apply, show m + 1 - 1 = m by omega, k.isLt]
        have hone : ∑ j : Fin (m + 1), H a j = 1 := by
          simpa [H, Matrix.mulVec, dotProduct] using
            congrFun (burau_mulVec_one t (BraidGroup.halfTwist (m + 1))) a
        rw [Fin.sum_univ_castSucc] at hone; simp_rw [hk0, ← Finset.sum_mul]
        linear_combination (1 - (t : R)) * hone
      rw [hsum]; simp only [H, coe_burau_halfTwist_apply, Fin.val_last, Fin.val_zero, add_zero,
        pow_zero, mul_one, lt_self_iff_false, ↓reduceIte, show m + 1 - 1 = m by omega,
        Pi.add_apply, Pi.smul_apply, Pi.one_apply, Pi.single_apply, smul_eq_mul]
      by_cases ha0 : a = 0
      · subst ha0; simp only [Fin.val_zero, zero_add, lt_self_iff_false, ↓reduceIte, pow_succ']
        ring
      · have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
        simp [ha0, show ¬ (a : ℕ) + m < m by omega]
    rw [hcol0, Matrix.add_vecMulVec, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec] at hMC
    ext a b; have hab := congrArg (fun X : Matrix _ _ R ↦ X a b) hMC
    simp only [F, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
    linear_combination hab

/-- Entrywise unreduced Burau matrix of the central full twist `BraidGroup.fullTwist n`:
`β_{n, t}(Δ_n²)_{a, b} = t^n δ_{a, b} + (1 - t) t^b`. -/
theorem coe_burau_fullTwist_apply (n : ℕ) (t : Rˣ) (a b : Fin n) :
    (burau n t (BraidGroup.fullTwist n) : Matrix (Fin n) (Fin n) R) a b =
      (t : R) ^ n * (if a = b then 1 else 0) + (1 - (t : R)) * (t : R) ^ (b : ℕ) := by
  simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, one_mul, smul_eq_mul] using
    congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M a b) (coe_burau_fullTwist n t)
end IdentificationAndGarsideTwists

/-! ### 3. Magnus–Peluso Faithfulness on `B₂` and `B₃` -/

section Faithfulness
section GeneralCommRing
variable {R : Type*} [CommRing R]

/-- Injectivity of the reduced Burau representation `reducedBurauCol n t` implies injectivity of
the unreduced Burau representation `burau n t` for every `n : ℕ`. -/
theorem burau_injective_of_reducedBurauCol_injective {n : ℕ} {t : Rˣ}
    (h : Function.Injective (reducedBurauCol n t)) : Function.Injective (burau n t) :=
  (injective_iff_map_eq_one (burau n t)).mpr fun _ hb ↦ h <| by
    rw [map_one]; exact Units.ext (by
      rw [Units.val_one, reducedBurauCol_eq, hb, Units.val_one, Matrix.mul_one,
        burauCoordMatrix_mul_burauColMatrix])

/-- On two strands, `reducedBurauCol 2 t` is injective if and only if `-t : Rˣ` has infinite
multiplicative order (`(-t) ^ k = 1 → k = 0` for all `k : ℤ`). -/
theorem reducedBurauCol_two_injective_iff (t : Rˣ) :
    Function.Injective (reducedBurauCol 2 t) ↔ ∀ k : ℤ, (-t) ^ k = 1 → k = 0 := by
  refine ⟨fun hinj k hk ↦ ?_, fun hord ↦ ?_⟩
  · have hdet := det_reducedBurauCol t (BraidGroup.sigma (0 : Fin (2 - 1)) ^ k)
    rw [map_zpow (ArtinGroup.exponentSum _), BraidGroup.exponentSum_sigma, toAdd_zpow,
      toAdd_ofAdd, smul_eq_mul, mul_one, hk] at hdet
    have hd : ((reducedBurauCol 2 t (BraidGroup.sigma 0 ^ k) :
        Matrix (Fin (2 - 1)) (Fin (2 - 1)) R)).det = 1 := by
      change ((Matrix.GeneralLinearGroup.det (reducedBurauCol 2 t (BraidGroup.sigma 0 ^ k)) : Rˣ) :
        R) = 1; rw [hdet, Units.val_one]
    rw [Matrix.det_fin_one] at hd
    exact (BraidGroup.sigma_zpow_eq_one_iff 0 k).mp <| hinj <| by
      rw [map_one]; exact Units.ext (by ext i j; fin_cases i; fin_cases j; exact hd)
  · have hzpow_all (b : BraidGroup 2) : ∃ k : ℤ, b = BraidGroup.sigma (0 : Fin (2 - 1)) ^ k := by
      induction b using BraidGroup.sigma_induction_on with
      | sigma i => fin_cases i; exact ⟨1, (zpow_one _).symm⟩
      | one => exact ⟨0, (zpow_zero _).symm⟩
      | mul _ _ ihx ihy =>
        rcases ihx with ⟨kx, rfl⟩; rcases ihy with ⟨ky, rfl⟩
        exact ⟨kx + ky, (zpow_add _ kx ky).symm⟩
      | inv _ ihx => rcases ihx with ⟨kx, rfl⟩; exact ⟨-kx, (zpow_neg _ kx).symm⟩
    refine (injective_iff_map_eq_one (reducedBurauCol 2 t)).mpr fun b hb ↦ ?_
    rcases hzpow_all b with ⟨k, rfl⟩
    have hdet := det_reducedBurauCol t (BraidGroup.sigma (0 : Fin (2 - 1)) ^ k)
    rw [hb, map_one, map_zpow (ArtinGroup.exponentSum _), BraidGroup.exponentSum_sigma,
      toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at hdet
    rw [hord k hdet.symm, zpow_zero]
end GeneralCommRing

section ThreeStrandSL2
private abbrev s0Three : BraidGroup 3 := BraidGroup.sigma 0

private abbrev s1Three : BraidGroup 3 := BraidGroup.sigma 1

private abbrev braidU : BraidGroup 3 := BraidGroup.halfTwist 3

private abbrev braidV : BraidGroup 3 := s0Three * s1Three

private lemma s0_s1_s0_eq : s0Three * s1Three * s0Three = s1Three * s0Three * s1Three :=
  BraidGroup.sigma_braid (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Or.inl rfl)

private lemma halfTwist_three_eq : BraidGroup.halfTwist 3 = s0Three * s1Three * s0Three := by
  rw [PaperLib.BraidGroup.halfTwist_succ_succ 1, BraidGroup.halfTwist_two,
    BraidGroup.strandIncl_sigma, PaperLib.BraidGroup.fullDescSweep_succ 1,
    PaperLib.BraidGroup.fullDescSweep_succ 0, PaperLib.BraidGroup.fullDescSweep_zero,
    map_one, mul_one, BraidGroup.strandIncl_sigma, ← mul_assoc]; rfl

private lemma sigma_zero_mul_sigma_one_cube :
    (s0Three * s1Three) ^ 3 = BraidGroup.fullTwist 3 := by
  rw [BraidGroup.fullTwist_def, sq, halfTwist_three_eq, pow_succ, pow_succ, pow_one,
    show s0Three * s1Three * (s0Three * s1Three) * (s0Three * s1Three) =
      (s0Three * s1Three * s0Three) * (s1Three * s0Three * s1Three) by group, ← s0_s1_s0_eq]

private def uvMid : List Bool → BraidGroup 3
  | [] => 1 | false :: bs => (braidU * braidV) * uvMid bs
  | true :: bs => (braidU * braidV ^ 2) * uvMid bs

private def uvWord (lead : Option Bool) (mid : List Bool) (trail : Bool) : BraidGroup 3 :=
  (match lead with | none => 1 | some false => braidV | some true => braidV ^ 2) *
    uvMid mid * (if trail then braidU else 1)

private def InUVNormalForm (x : BraidGroup 3) : Prop :=
  ∃ (m : ℤ) (lead : Option Bool) (mid : List Bool) (trail : Bool),
    x = BraidGroup.fullTwist 3 ^ m * uvWord lead mid trail

private lemma inUVNormalForm_fullTwist_zpow_mul (r : ℤ) {x : BraidGroup 3}
    (hx : InUVNormalForm x) : InUVNormalForm (BraidGroup.fullTwist 3 ^ r * x) := by
  rcases hx with ⟨m, l, mid, t, rfl⟩; exact ⟨r + m, l, mid, t, by rw [zpow_add, mul_assoc]⟩

private lemma inUVNormalForm_mul_left_u {x : BraidGroup 3} (hx : InUVNormalForm x) :
    InUVNormalForm (braidU * x) := by
  rcases hx with ⟨m, lead, mid, trail, rfl⟩
  have hu2 : braidU * braidU = BraidGroup.fullTwist 3 := by rw [← sq, ← BraidGroup.fullTwist_def]
  rw [← mul_assoc, ((BraidGroup.commute_fullTwist 3 braidU).zpow_left m).symm.eq, mul_assoc]
  rcases lead with _ | b
  · rcases mid with _ | ⟨b, bs⟩
    · cases trail with
      | false => exact ⟨m, none, [], true, by simp [uvWord, uvMid]⟩
      | true => exact ⟨m + 1, none, [], false, by simp [uvWord, uvMid, hu2, zpow_add_one]⟩
    · refine ⟨m + 1, some b, bs, trail, ?_⟩
      have hstep (y : BraidGroup 3) : BraidGroup.fullTwist 3 ^ m * (braidU * (braidU * y)) =
          BraidGroup.fullTwist 3 ^ (m + 1) * y := by
        rw [show BraidGroup.fullTwist 3 ^ m * (braidU * (braidU * y)) =
          (BraidGroup.fullTwist 3 ^ m * (braidU * braidU)) * y by group, hu2, zpow_add_one]
      cases b <;> simp only [uvWord, uvMid, one_mul] <;> simpa only [mul_assoc] using hstep _
  · exact ⟨m, none, b :: mid, trail, by cases b <;> simp [uvWord, uvMid, mul_assoc]⟩

private lemma inUVNormalForm_mul_left_v {x : BraidGroup 3} (hx : InUVNormalForm x) :
    InUVNormalForm (braidV * x) := by
  rcases hx with ⟨m, lead, mid, trail, rfl⟩
  rw [← mul_assoc, ((BraidGroup.commute_fullTwist 3 braidV).zpow_left m).symm.eq, mul_assoc]
  rcases lead with _ | b
  · exact ⟨m, some false, mid, trail, by simp [uvWord, mul_assoc]⟩
  · cases b with
    | false => exact ⟨m, some true, mid, trail, by simp [uvWord, sq, mul_assoc]⟩
    | true =>
      refine ⟨m + 1, none, mid, trail, ?_⟩; simp only [uvWord, one_mul]
      rw [show BraidGroup.fullTwist 3 ^ m *
          (braidV * (braidV ^ 2 * uvMid mid * if trail then braidU else 1)) =
          (BraidGroup.fullTwist 3 ^ m * (braidV * braidV ^ 2)) *
          (uvMid mid * if trail then braidU else 1) by group,
        ← pow_succ', sigma_zero_mul_sigma_one_cube, zpow_add_one]

private lemma exists_uvNormalWord (b : BraidGroup 3) : InUVNormalForm b := by
  have hact (x : BraidGroup 3) :
      ∀ y, InUVNormalForm y → InUVNormalForm (x * y) ∧ InUVNormalForm (x⁻¹ * y) := by
    induction x using BraidGroup.sigma_induction_on with
    | one => exact fun _ hy ↦ by simpa
    | mul a c iha ihc =>
      exact fun y hy ↦ ⟨by rw [mul_assoc]; exact (iha _ (ihc _ hy).1).1,
        by rw [mul_inv_rev, mul_assoc]; exact (ihc _ (iha _ hy).2).2⟩
    | inv a iha => exact fun y hy ↦ by rw [inv_inv]; exact ⟨(iha y hy).2, (iha y hy).1⟩
    | sigma i =>
      intro y hy; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · refine ⟨?_, ?_⟩
        · rw [show BraidGroup.sigma (0 : Fin 2) =
              BraidGroup.fullTwist 3 ^ (-1 : ℤ) * (braidV * (braidV * braidU)) by
            rw [zpow_neg_one, show braidV * (braidV * braidU) = (s0Three * s1Three) ^ 3 * s0Three by
              rw [braidU, braidV, halfTwist_three_eq, pow_succ, pow_succ, pow_one]; group,
              sigma_zero_mul_sigma_one_cube, inv_mul_cancel_left],
            mul_assoc, mul_assoc braidV, mul_assoc braidV]
          exact inUVNormalForm_fullTwist_zpow_mul (-1)
            (inUVNormalForm_mul_left_v (inUVNormalForm_mul_left_v (inUVNormalForm_mul_left_u hy)))
        · rw [show (BraidGroup.sigma (0 : Fin 2))⁻¹ =
              BraidGroup.fullTwist 3 ^ (-1 : ℤ) * (braidU * braidV) by
            rw [zpow_neg_one, braidU, braidV, BraidGroup.fullTwist_def, sq, halfTwist_three_eq]
            group, mul_assoc, mul_assoc braidU]
          exact inUVNormalForm_fullTwist_zpow_mul (-1)
            (inUVNormalForm_mul_left_u (inUVNormalForm_mul_left_v hy))
      · obtain rfl : j = 0 := Subsingleton.elim j 0; refine ⟨?_, ?_⟩
        · rw [show BraidGroup.sigma ((0 : Fin 1).succ : Fin 2) =
              BraidGroup.fullTwist 3 ^ (-1 : ℤ) * (braidU * (braidV * braidV)) by
            change s1Three = _; rw [zpow_neg_one, show braidU * (braidV * braidV) =
                s1Three * (s0Three * s1Three) ^ 3 by
              rw [braidU, braidV, halfTwist_three_eq, s0_s1_s0_eq, pow_succ, pow_succ, pow_one]
              group, sigma_zero_mul_sigma_one_cube, ← mul_assoc,
              (BraidGroup.commute_fullTwist 3 s1Three).inv_left.eq, inv_mul_cancel_right],
            mul_assoc, mul_assoc braidU, mul_assoc braidV]
          exact inUVNormalForm_fullTwist_zpow_mul (-1)
            (inUVNormalForm_mul_left_u (inUVNormalForm_mul_left_v (inUVNormalForm_mul_left_v hy)))
        · rw [show (BraidGroup.sigma ((0 : Fin 1).succ : Fin 2))⁻¹ =
              BraidGroup.fullTwist 3 ^ (-1 : ℤ) * (braidV * braidU) by
            change s1Three⁻¹ = _; rw [zpow_neg_one, show braidV * braidU =
                BraidGroup.fullTwist 3 * s1Three⁻¹ by
              rw [braidU, braidV, BraidGroup.fullTwist_def, sq, halfTwist_three_eq]
              nth_rw 3 [s0_s1_s0_eq]; group, inv_mul_cancel_left], mul_assoc, mul_assoc braidV]
          exact inUVNormalForm_fullTwist_zpow_mul (-1)
            (inUVNormalForm_mul_left_v (inUVNormalForm_mul_left_u hy))
  simpa only [mul_one] using (hact b 1 ⟨0, none, [], false, by simp [uvWord, uvMid]⟩).1

private lemma mul_fin_two_apply {α : Type*} [Semiring α] (A B : Matrix (Fin 2) (Fin 2) α)
    (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `2 × 2` matrix of `sigma 0` under `reducedBurauCol 3 (-1 : ℤˣ)`:
`[[1, -1], [0, 1]]`. -/
theorem coe_reducedBurauCol_three_neg_one_sigma_zero :
    (reducedBurauCol 3 (-1 : ℤˣ) (BraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0 := by
  rw [coe_reducedBurauCol_sigma]; ext i j; rw [reducedBurauColMatrix_apply]
  have h01 := reducedBurauColRow_of_succ (n := 3) (-1 : ℤ) (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl
  fin_cases i <;> fin_cases j <;> simp [reducedBurauColRow_self, h01]

/-- Explicit `2 × 2` matrix of `sigma 1` under `reducedBurauCol 3 (-1 : ℤˣ)`: `[[1, 0], [1, 1]]`. -/
theorem coe_reducedBurauCol_three_neg_one_sigma_one :
    (reducedBurauCol 3 (-1 : ℤˣ) (BraidGroup.sigma 1) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0 := by
  rw [coe_reducedBurauCol_sigma]; ext i j; rw [reducedBurauColMatrix_apply]
  have h10 := reducedBurauColRow_of_succ_rev (n := 3) (-1 : ℤ)
    (i := (1 : Fin 2)) (j := (0 : Fin 2)) rfl
  fin_cases i <;> fin_cases j <;> simp [reducedBurauColRow_self, h10]

/-- Explicit `2 × 2` matrix of `halfTwist 3` under `reducedBurauCol 3 (-1 : ℤˣ)`:
`[[0, -1], [1, 0]]`. -/
theorem coe_reducedBurauCol_three_neg_one_halfTwist :
    (reducedBurauCol 3 (-1 : ℤˣ) (BraidGroup.halfTwist 3) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  ext i j; rw [coe_reducedBurauCol_halfTwist_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `2 × 2` matrix of `sigma 0 * sigma 1` under `reducedBurauCol 3 (-1 : ℤˣ)`:
`[[0, -1], [1, 1]]`. -/
theorem coe_reducedBurauCol_three_neg_one_sigma_zero_mul_sigma_one :
    (reducedBurauCol 3 (-1 : ℤˣ) (BraidGroup.sigma 0 * BraidGroup.sigma 1) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 0 else if i = 0 ∧ j = 1 then -1 else 1 := by
  rw [map_mul, Units.val_mul, coe_reducedBurauCol_three_neg_one_sigma_zero,
    coe_reducedBurauCol_three_neg_one_sigma_one]
  ext i j; rw [mul_fin_two_apply]; fin_cases i <;> fin_cases j <;> decide

private def sl2P1 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0

private def sl2P2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0

private def sl2U : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private def sl2Mid : List Bool → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1 | false :: bs => sl2P1 * sl2Mid bs | true :: bs => sl2P2 * sl2Mid bs

private lemma sl2Mid_bounds :
    ∀ bs : List Bool, 0 ≤ sl2Mid bs 0 1 ∧ 0 ≤ sl2Mid bs 1 0 ∧ 1 ≤ sl2Mid bs 0 0 ∧
      1 ≤ sl2Mid bs 1 1 ∧ (bs ≠ [] → 1 ≤ sl2Mid bs 0 1 + sl2Mid bs 1 0)
  | [] => ⟨by decide, by decide, by decide, by decide, fun h ↦ (h rfl).elim⟩
  | false :: bs => by
    obtain ⟨_, _, _, _, _⟩ := sl2Mid_bounds bs; simp only [sl2Mid, mul_fin_two_apply]
    change 0 ≤ 1 * sl2Mid bs 0 1 + 1 * sl2Mid bs 1 1 ∧ 0 ≤ 0 * sl2Mid bs 0 0 + 1 * sl2Mid bs 1 0 ∧
      1 ≤ 1 * sl2Mid bs 0 0 + 1 * sl2Mid bs 1 0 ∧ 1 ≤ 0 * sl2Mid bs 0 1 + 1 * sl2Mid bs 1 1 ∧
      (false :: bs ≠ [] → 1 ≤ (1 * sl2Mid bs 0 1 + 1 * sl2Mid bs 1 1) +
        (0 * sl2Mid bs 0 0 + 1 * sl2Mid bs 1 0))
    exact ⟨by omega, by omega, by omega, by omega, fun _ ↦ by omega⟩
  | true :: bs => by
    obtain ⟨_, _, _, _, _⟩ := sl2Mid_bounds bs; simp only [sl2Mid, mul_fin_two_apply]
    change 0 ≤ 1 * sl2Mid bs 0 1 + 0 * sl2Mid bs 1 1 ∧ 0 ≤ 1 * sl2Mid bs 0 0 + 1 * sl2Mid bs 1 0 ∧
      1 ≤ 1 * sl2Mid bs 0 0 + 0 * sl2Mid bs 1 0 ∧ 1 ≤ 1 * sl2Mid bs 0 1 + 1 * sl2Mid bs 1 1 ∧
      (true :: bs ≠ [] → 1 ≤ (1 * sl2Mid bs 0 1 + 0 * sl2Mid bs 1 1) +
        (1 * sl2Mid bs 0 0 + 1 * sl2Mid bs 1 0))
    exact ⟨by omega, by omega, by omega, by omega, fun _ ↦ by omega⟩

private lemma not_sl2Mid_smul_eq_smul_one {bs : List Bool} (hbs : bs ≠ []) (s ε : ℤ)
    (hs : s ≠ 0) (h : s • sl2Mid bs = ε • 1) : False := by
  have h01 : s * sl2Mid bs 0 1 = 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h
  have h10 : s * sl2Mid bs 1 0 = 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) h
  have := (sl2Mid_bounds bs).2.2.2.2 hbs
  have := (mul_eq_zero.mp h01).resolve_left hs; have := (mul_eq_zero.mp h10).resolve_left hs; omega

private lemma not_sl2Mid_mul_sl2U_smul_eq_smul_one (bs : List Bool) (s ε : ℤ)
    (hs : s ≠ 0) (h : s • (sl2Mid bs * sl2U) = ε • 1) : False := by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h
  simp only [Matrix.smul_apply, smul_eq_mul, mul_fin_two_apply] at h01
  have h01' : s * (sl2Mid bs 0 0 * (-1) + sl2Mid bs 0 1 * 0) = 0 := by
    simpa [sl2U, Matrix.one_apply] using h01
  have := (sl2Mid_bounds bs).2.2.1; have := (mul_eq_zero.mp h01').resolve_left hs; omega

private lemma coe_reducedBurauCol_uvMid (bs : List Bool) :
    (reducedBurauCol 3 (-1 : ℤˣ) (uvMid bs) : Matrix (Fin 2) (Fin 2) ℤ) =
      ((-1 : ℤ) ^ bs.length) • sl2Mid bs := by
  induction bs with
  | nil => simp [uvMid, sl2Mid]
  | cons b bs ih =>
    have hstep (x : BraidGroup 3) (P : Matrix (Fin 2) (Fin 2) ℤ)
        (hx : (reducedBurauCol 3 (-1 : ℤˣ) x : Matrix _ _ ℤ) = -P) :
        (reducedBurauCol 3 (-1 : ℤˣ) (x * uvMid bs) : Matrix _ _ ℤ) =
          ((-1 : ℤ) ^ (bs.length + 1)) • (P * sl2Mid bs) := by
      rw [map_mul, Units.val_mul, hx, ih, pow_succ, Matrix.neg_mul, Matrix.mul_smul, ← neg_smul]
      congr 1; ring
    cases b with
    | false =>
      refine hstep _ sl2P1 ?_
      rw [map_mul, Units.val_mul, coe_reducedBurauCol_three_neg_one_halfTwist,
        coe_reducedBurauCol_three_neg_one_sigma_zero_mul_sigma_one]
      ext i j; rw [mul_fin_two_apply]; fin_cases i <;> fin_cases j <;> decide
    | true =>
      refine hstep _ sl2P2 ?_
      rw [sq, ← mul_assoc, map_mul, Units.val_mul, map_mul, Units.val_mul,
        coe_reducedBurauCol_three_neg_one_halfTwist,
        coe_reducedBurauCol_three_neg_one_sigma_zero_mul_sigma_one]
      ext i j; rw [mul_fin_two_apply, mul_fin_two_apply]; fin_cases i <;> fin_cases j <;> decide

private lemma uvWord_eq_none_nil_false_of_smul_one
    {lead : Option Bool} {mid : List Bool} {trail : Bool} {ε : ℤ}
    (hM : (reducedBurauCol 3 (-1 : ℤˣ) (uvWord lead mid trail) :
      Matrix (Fin 2) (Fin 2) ℤ) = ε • 1) : lead = none ∧ mid = [] ∧ trail = false := by
  have hU_coe : (reducedBurauCol 3 (-1 : ℤˣ) braidU : Matrix _ _ ℤ) = sl2U :=
    coe_reducedBurauCol_three_neg_one_halfTwist
  have hU_inv : sl2U * (-sl2U) = 1 := by
    ext i j; rw [Matrix.mul_neg, Matrix.neg_apply, mul_fin_two_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hs_ne : (-1 : ℤ) ^ mid.length ≠ 0 := pow_ne_zero _ (by decide)
  rcases lead with _ | b
  · simp only [uvWord, one_mul, map_mul, Units.val_mul, coe_reducedBurauCol_uvMid] at hM
    cases trail with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_one, Units.val_one, Matrix.mul_one] at hM
      exact ⟨rfl, by_contra fun hmid ↦ not_sl2Mid_smul_eq_smul_one hmid _ ε hs_ne hM, rfl⟩
    | true =>
      simp only [↓reduceIte, hU_coe, Matrix.smul_mul] at hM
      exact (not_sl2Mid_mul_sl2U_smul_eq_smul_one mid _ ε hs_ne hM).elim
  · exfalso
    have hconj : sl2U * (reducedBurauCol 3 (-1 : ℤˣ) (uvWord (some b) mid trail) :
        Matrix (Fin 2) (Fin 2) ℤ) * (-sl2U) = ε • 1 := by
      rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_inv]
    have hlead_eq : sl2U * (reducedBurauCol 3 (-1 : ℤˣ)
        (match (some b : Option Bool) with
          | none => 1 | some false => braidV | some true => braidV ^ 2) : Matrix _ _ ℤ) =
        -(sl2Mid [b]) := by
      cases b with
      | false =>
        rw [coe_reducedBurauCol_three_neg_one_sigma_zero_mul_sigma_one, sl2Mid, sl2Mid,
          Matrix.mul_one]; ext i j; rw [mul_fin_two_apply]; fin_cases i <;> fin_cases j <;> decide
      | true =>
        rw [sq, map_mul, Units.val_mul, coe_reducedBurauCol_three_neg_one_sigma_zero_mul_sigma_one,
          sl2Mid, sl2Mid, Matrix.mul_one]
        ext i j; rw [mul_fin_two_apply, mul_fin_two_apply]; fin_cases i <;> fin_cases j <;> decide
    have hmid_comb : sl2Mid [b] * sl2Mid mid = sl2Mid (b :: mid) := by cases b <;> simp [sl2Mid]
    simp only [uvWord, map_mul, Units.val_mul, coe_reducedBurauCol_uvMid] at hconj
    rw [← Matrix.mul_assoc sl2U, ← Matrix.mul_assoc sl2U, hlead_eq] at hconj
    cases trail with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_one, Units.val_one, Matrix.mul_one] at hconj
      rw [Matrix.neg_mul, Matrix.mul_smul, hmid_comb, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.smul_mul] at hconj
      exact not_sl2Mid_mul_sl2U_smul_eq_smul_one (b :: mid) _ ε hs_ne hconj
    | true =>
      simp only [↓reduceIte, hU_coe] at hconj
      rw [Matrix.neg_mul, Matrix.mul_smul, hmid_comb, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (sl2Mid (b :: mid)),
        hU_inv, Matrix.mul_one, ← neg_smul] at hconj
      exact not_sl2Mid_smul_eq_smul_one (List.cons_ne_nil b mid) _ ε (neg_ne_zero.mpr hs_ne) hconj

/-- Exact `SL₂(ℤ)` specialization kernel on three strands: at `t = -1 : ℤˣ`, the kernel of
`reducedBurauCol 3 (-1 : ℤˣ)` is the infinite cyclic subgroup generated by `halfTwist 3 ^ 4`. -/
theorem ker_reducedBurauCol_three_neg_one :
    (reducedBurauCol 3 (-1 : ℤˣ)).ker = Subgroup.zpowers (BraidGroup.halfTwist 3 ^ 4) := by
  ext b; rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  have hpow4 : BraidGroup.halfTwist 3 ^ 4 = BraidGroup.fullTwist 3 ^ 2 := by
    rw [BraidGroup.fullTwist_def, ← pow_mul]
  refine ⟨fun hb ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨m, lead, mid, trail, rfl⟩ := exists_uvNormalWord b
    have hval := congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ)) hb
    rw [map_mul, Units.val_mul, Units.val_one, coe_reducedBurauCol_fullTwist_zpow] at hval
    change (((-1 : ℤˣ) ^ ((3 : ℤ) * m) : ℤˣ) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) *
      (reducedBurauCol 3 (-1 : ℤˣ) (uvWord lead mid trail) : Matrix (Fin 2) (Fin 2) ℤ) = 1 at hval
    set ε : ℤ := (((-1 : ℤˣ) ^ ((3 : ℤ) * m) : ℤˣ) : ℤ)
    have hε_sq : ε * ε = 1 := by
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ ((3 : ℤ) * m)) with h1 | h1 <;> simp [ε, h1]
    rw [Matrix.smul_mul, Matrix.one_mul] at hval
    set M := (reducedBurauCol 3 (-1 : ℤˣ) (uvWord lead mid trail) : Matrix (Fin 2) (Fin 2) ℤ)
    have hM : M = ε • 1 := by rw [← one_smul ℤ M, ← hε_sq, mul_smul, hval]
    obtain ⟨rfl, rfl, rfl⟩ := uvWord_eq_none_nil_false_of_smul_one hM
    simp only [M, uvWord, uvMid, Bool.false_eq_true, ↓reduceIte, mul_one, map_one,
      Units.val_one] at hval
    have hε1 : ε = 1 := by
      simpa only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 0 0) hval
    have hm_even : Even m := by_contra fun hodd ↦ by
      rcases Int.not_even_iff_odd.mp hodd with ⟨k, rfl⟩
      have h3m : (-1 : ℤˣ) ^ ((3 : ℤ) * (2 * k + 1)) = -1 := by
        rw [show (3 : ℤ) * (2 * k + 1) = 2 * (3 * k + 1) + 1 by ring, zpow_add, zpow_mul]; norm_num
      exact absurd (hε1.symm.trans (by simp [ε, h3m] : ε = -1)) (by decide)
    rcases hm_even with ⟨k, rfl⟩
    exact ⟨k, by rw [show uvWord none [] false = 1 by simp [uvWord, uvMid], mul_one, hpow4,
      ← zpow_natCast (BraidGroup.fullTwist 3) 2, ← zpow_mul,
      show ((2 : ℕ) : ℤ) * k = k + k by push_cast; ring]⟩
  · subst hk; rw [hpow4, ← zpow_natCast _ 2, ← zpow_mul]; apply Units.ext
    rw [Units.val_one, coe_reducedBurauCol_fullTwist_zpow,
      show (-1 : ℤˣ) ^ (((3 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) * k)) = 1 by
        rw [show ((3 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) * k) = 2 * (3 * k) by ring, zpow_mul]; norm_num,
      Units.val_one, one_smul]

/-- Non-vacuity witness on three strands: at `t = -1 : ℤˣ`, `reducedBurauCol 3 (-1 : ℤˣ)` is
not injective because `halfTwist 3 ^ 4 ≠ 1` lies in its kernel. -/
theorem not_injective_reducedBurauCol_three_neg_one :
    ¬ Function.Injective (reducedBurauCol 3 (-1 : ℤˣ)) := fun hinj ↦ by
  have hker : BraidGroup.halfTwist 3 ^ 4 ∈ (reducedBurauCol 3 (-1 : ℤˣ)).ker := by
    rw [ker_reducedBurauCol_three_neg_one]; exact Subgroup.mem_zpowers _
  have hexp := congrArg (fun b ↦ Multiplicative.toAdd (ArtinGroup.exponentSum _ b))
    (hinj (MonoidHom.mem_ker.mp hker |>.trans (map_one _).symm))
  rw [show BraidGroup.halfTwist 3 ^ 4 = BraidGroup.fullTwist 3 ^ 2 by
      rw [BraidGroup.fullTwist_def, ← pow_mul],
    map_pow, toAdd_pow, PaperLib.BraidGroup.toAdd_exponentSum_fullTwist, map_one,
    toAdd_one] at hexp
  norm_num at hexp

/-- **Magnus–Peluso Faithfulness on `B₃` (Reduced)**: if there exists a ring homomorphism
`φ : R →+* ℤ` sending `(t : R) ↦ -1` and `t ^ (6 * k) = 1 → k = 0` for all `k : ℤ`, then
`reducedBurauCol 3 t` is injective. -/
theorem reducedBurauCol_three_injective_of_map_neg_one {R : Type*} [CommRing R] {t : Rˣ}
    (φ : R →+* ℤ) (hφ : φ (t : R) = -1) (hord : ∀ k : ℤ, t ^ (6 * k) = 1 → k = 0) :
    Function.Injective (reducedBurauCol 3 t) :=
  (injective_iff_map_eq_one (reducedBurauCol 3 t)).mpr fun b hb ↦ by
    have hunit : Units.map φ.toMonoidHom t = (-1 : ℤˣ) := Units.ext (by simpa using hφ)
    have hker : b ∈ (reducedBurauCol 3 (-1 : ℤˣ)).ker := MonoidHom.mem_ker.mpr <| Units.ext <| by
      rw [← hunit, ← map_coe_reducedBurauCol φ 3 t b, hb, Units.val_one, Units.val_one]
      ext i j; simp [Matrix.one_apply]
    rw [ker_reducedBurauCol_three_neg_one, Subgroup.mem_zpowers_iff] at hker
    rcases hker with ⟨k, rfl⟩
    have h4 : (BraidGroup.halfTwist 3 ^ 4) ^ k = BraidGroup.fullTwist 3 ^ (2 * k) := by
      rw [show BraidGroup.halfTwist 3 ^ 4 = BraidGroup.fullTwist 3 ^ 2 by
        rw [BraidGroup.fullTwist_def, ← pow_mul],
        ← zpow_natCast (BraidGroup.fullTwist 3) 2, ← zpow_mul]; congr 1
    rw [h4] at hb ⊢
    have hmat := congrArg (fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R) 0 0) hb
    rw [coe_reducedBurauCol_fullTwist_zpow] at hmat
    simp only [Units.val_one, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one] at hmat
    rw [hord k (Units.ext (by rw [show 6 * k = ((3 : ℕ) : ℤ) * (2 * k) by ring]; exact hmat)),
      mul_zero, zpow_zero]

/-- **Magnus–Peluso Faithfulness on `B₃` (Unreduced)**: under the hypotheses of
`reducedBurauCol_three_injective_of_map_neg_one`, `burau 3 t` is also injective. -/
theorem burau_three_injective_of_map_neg_one {R : Type*} [CommRing R] {t : Rˣ}
    (φ : R →+* ℤ) (hφ : φ (t : R) = -1) (hord : ∀ k : ℤ, t ^ (6 * k) = 1 → k = 0) :
    Function.Injective (burau 3 t) :=
  burau_injective_of_reducedBurauCol_injective
    (reducedBurauCol_three_injective_of_map_neg_one φ hφ hord)

private lemma laurent_T_zpow_six_eq_one {k : ℤ}
    (hk : ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit) ^ (6 * k) = 1) : k = 0 := by
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let ev := Units.map (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) u2).toMonoidHom
  have hev := congrArg ev hk
  have hu : ev (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit = u2 := Units.ext (by
    change LaurentPolynomial.eval₂ (Int.castRingHom ℚ) u2
      ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = 2
    rw [IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]; rfl)
  rw [map_zpow, map_one, hu] at hev
  have hq : (2 : ℚ) ^ (6 * k) = 1 := by simpa [u2] using congrArg (Units.val : ℚˣ → ℚ) hev
  have := (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp hq; omega

/-- Faithfulness of the three-strand reduced Burau representation over `ℤ[T;T⁻¹]` at `t = T`. -/
theorem reducedBurauCol_three_laurent_injective :
    Function.Injective (reducedBurauCol 3 (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit) := by
  refine reducedBurauCol_three_injective_of_map_neg_one
    (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ)) ?_
    (fun _ hk ↦ laurent_T_zpow_six_eq_one hk)
  rw [IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one, Units.val_neg, Units.val_one]

/-- Faithfulness of the three-strand unreduced Burau representation over `ℤ[T;T⁻¹]` at `t = T`. -/
theorem burau_three_laurent_injective :
    Function.Injective (burau 3 (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit) :=
  burau_injective_of_reducedBurauCol_injective reducedBurauCol_three_laurent_injective
end ThreeStrandSL2
end Faithfulness
end TauCeti.KnotTheory
