/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PermutationTriple.Clean
public import PaperLib.Combinatorics.PermutationTriple.GaloisClosure
public import PaperLib.Combinatorics.PermutationTriple.Ramification

/-!
# Relabeling-Class Invariants and Structural Predicates of Permutation Triples

This module defines the rational orbifold Euler characteristic on `TauCeti.PermutationTriple`,
establishes sheet-transport invariance for `orbifoldEulerChar`, `monodromyGroup`, `IsConnected`,
`IsRegular`, and relabeling classes, and lifts all relabeling-invariant numerical quantities and
structural predicates of permutation triples to `TauCeti.PermutationTriple.IsoClass` and
`TauCeti.ConnectedIsoClass`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.PermutationTriple.orbifoldEulerChar`,
  `PaperLib.PermutationTriple.orbifoldEulerChar_eq_inv_sum`,
  `PaperLib.PermutationTriple.monodromyGroup_transport`,
  `PaperLib.PermutationTriple.isConnected_transport_iff`,
  `PaperLib.PermutationTriple.isRegular_transport_iff`,
  `PaperLib.PermutationTriple.transport_smul`,
  `PaperLib.PermutationTriple.isoClass_transport_eq_of_isoClass_eq`: orbifold Euler characteristic
  and sheet-transport invariance on `TauCeti.PermutationTriple`.
* `PaperLib.PermutationTriple.IsoClass.cycleCounts`, `eulerChar`, `genus`, `totalRamification`,
  `orderTriple`, `orbifoldEulerChar`, `geometryType`, `IsRegular`, `IsUniformlyRamified`,
  `IsPolynomialTriple`, `IsPlaneTree`, `IsPreclean`, `IsClean`: relabeling-class lifts on
  `TauCeti.PermutationTriple.IsoClass`.
* `PaperLib.ConnectedIsoClass.cycleCounts`, `eulerChar`, `genus`, `totalRamification`,
  `orderTriple`, `orbifoldEulerChar`, `geometryType`, `IsRegular`, `IsUniformlyRamified`,
  `IsPolynomialTriple`, `IsPlaneTree`, `IsPreclean`, `IsClean`: lifts to
  `TauCeti.ConnectedIsoClass`.

## References

* A. Grothendieck, *Esquisse d'un Programme*, in *Geometric Galois Actions*, London Mathematical
  Society Lecture Note Series 242, Cambridge University Press (1997),
  DOI 10.1017/cbo9780511758874.003.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications* (2004),
  Springer-Verlag, DOI 10.1007/978-3-540-38361-1.

## Tags

permutation triple, dessin d'enfant, orbifold Euler characteristic, relabeling class
-/

public section

open Equiv TauCeti

namespace PaperLib

/-! ### 1. Orbifold Euler characteristic and relabeling-class lifts on permutation triples -/

namespace PermutationTriple

section TransportAndOrbifold

open TauCeti.PermutationTriple

variable {m n : ℕ}

/-- The rational orbifold Euler characteristic `1/a + 1/b + 1/c - 1` of `t.orderTriple`. -/
@[expose] noncomputable def orbifoldEulerChar (t : TauCeti.PermutationTriple n) : ℚ :=
  TauCeti.orbifoldEulerChar t.orderTriple.1 t.orderTriple.2.1 t.orderTriple.2.2

/-- Defining equation for `PaperLib.PermutationTriple.orbifoldEulerChar`. -/
theorem orbifoldEulerChar_def (t : TauCeti.PermutationTriple n) :
    orbifoldEulerChar t =
      TauCeti.orbifoldEulerChar t.orderTriple.1 t.orderTriple.2.1 t.orderTriple.2.2 := rfl

/-- Explicit reciprocal-order formula for `orbifoldEulerChar t`. -/
theorem orbifoldEulerChar_eq_inv_sum (t : TauCeti.PermutationTriple n) :
    orbifoldEulerChar t =
      (orderOf t.σ0 : ℚ)⁻¹ + (orderOf t.σ1 : ℚ)⁻¹ + (orderOf t.σinf : ℚ)⁻¹ - 1 := by
  simp [orbifoldEulerChar_def]

/-- Sheet relabeling preserves `PaperLib.PermutationTriple.orbifoldEulerChar`. -/
@[simp, grind =] theorem orbifoldEulerChar_smul (τ : Perm (Fin n))
    (t : TauCeti.PermutationTriple n) :
    orbifoldEulerChar (τ • t) = orbifoldEulerChar t := by
  rw [orbifoldEulerChar_def, orbifoldEulerChar_def, orderTriple_smul]

/-- Relabeling-equivalent permutation triples have equal `orbifoldEulerChar`. -/
theorem orbifoldEulerChar_eq_of_equivalent {t t' : TauCeti.PermutationTriple n}
    (h : Equivalent t t') :
    orbifoldEulerChar t = orbifoldEulerChar t' := by
  rw [orbifoldEulerChar_def, orbifoldEulerChar_def, orderTriple_eq_of_equivalent h]

/-- Sheet transport along an equivalence `e : Fin n ≃ Fin m` preserves `orbifoldEulerChar`. -/
@[simp, grind =] theorem orbifoldEulerChar_transport (e : Fin n ≃ Fin m)
    (t : TauCeti.PermutationTriple n) :
    orbifoldEulerChar (transport e t) = orbifoldEulerChar t := by
  rw [orbifoldEulerChar_def, orbifoldEulerChar_def, orderTriple_transport]

/-- Transporting `t` along `e` maps `t.monodromyGroup` by `e.permCongrHom`. -/
theorem monodromyGroup_transport (e : Fin n ≃ Fin m) (t : TauCeti.PermutationTriple n) :
    (transport e t).monodromyGroup = t.monodromyGroup.map e.permCongrHom.toMonoidHom := by
  rw [← closure_pair_eq_monodromyGroup, ← closure_pair_eq_monodromyGroup,
    transport_apply_σ0, transport_apply_σ1, MonoidHom.map_closure]
  congr 1; simp [Set.image_insert_eq]

/-- Sheet transport along an equivalence preserves connectedness of permutation triples. -/
@[simp, grind =] theorem isConnected_transport_iff (e : Fin n ≃ Fin m)
    (t : TauCeti.PermutationTriple n) :
    (transport e t).IsConnected ↔ t.IsConnected := by
  obtain rfl : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [isConnected_iff, isConnected_iff, monodromyGroup_transport,
    Equiv.isPretransitive_map_permCongrHom_iff]

/-- Sheet transport along an equivalence preserves regularity of permutation triples. -/
@[simp, grind =] theorem isRegular_transport_iff (e : Fin n ≃ Fin m)
    (t : TauCeti.PermutationTriple n) :
    (transport e t).IsRegular ↔ t.IsRegular := by
  obtain rfl : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [isRegular_iff_card_monodromyGroup, isRegular_iff_card_monodromyGroup,
    isConnected_transport_iff, monodromyGroup_transport,
    Subgroup.card_map_of_injective e.permCongrHom.injective]

/-- Sheet transport intertwines relabeling by `τ` with relabeling by `e.permCongr τ`. -/
theorem transport_smul (e : Fin n ≃ Fin m) (τ : Perm (Fin n))
    (t : TauCeti.PermutationTriple n) :
    transport e (τ • t) = e.permCongr τ • transport e t := by
  apply ext_of_two
  · rw [transport_apply_σ0, smul_σ0, smul_σ0, transport_apply_σ0, map_mul, map_mul, map_inv]; rfl
  · rw [transport_apply_σ1, smul_σ1, smul_σ1, transport_apply_σ1, map_mul, map_mul, map_inv]; rfl

/-- Transporting along `e` preserves equality in `TauCeti.PermutationTriple.IsoClass`. -/
theorem isoClass_transport_eq_of_isoClass_eq (e : Fin n ≃ Fin m)
    {t t' : TauCeti.PermutationTriple n}
    (h : TauCeti.PermutationTriple.IsoClass.mk t = TauCeti.PermutationTriple.IsoClass.mk t') :
    TauCeti.PermutationTriple.IsoClass.mk (transport e t) =
      TauCeti.PermutationTriple.IsoClass.mk (transport e t') := by
  obtain ⟨τ, rfl⟩ := equivalent_iff_exists_smul_eq.mp
    (TauCeti.PermutationTriple.IsoClass.mk_eq_mk_iff.mp h)
  rw [transport_smul, TauCeti.PermutationTriple.IsoClass.mk_eq_mk_iff,
    equivalent_iff_exists_smul_eq]
  exact ⟨e.permCongr τ, rfl⟩

end TransportAndOrbifold

/-! ### 2. Invariants and structural predicates on `TauCeti.PermutationTriple.IsoClass` -/

namespace IsoClass

open TauCeti.PermutationTriple TauCeti.PermutationTriple.IsoClass

variable {n : ℕ}

/-- Ordered branch-point cycle counts of an isomorphism class of permutation triples. -/
@[expose] noncomputable def cycleCounts : TauCeti.PermutationTriple.IsoClass n → ℕ × ℕ × ℕ :=
  lift TauCeti.PermutationTriple.cycleCounts fun _ _ h ↦ cycleCounts_eq_of_equivalent h

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.cycleCounts`. -/
theorem cycleCounts_def (c : TauCeti.PermutationTriple.IsoClass n) :
    cycleCounts c =
      lift TauCeti.PermutationTriple.cycleCounts
        (fun _ _ h ↦ cycleCounts_eq_of_equivalent h) c := rfl

/-- Evaluation of `PaperLib.PermutationTriple.IsoClass.cycleCounts` on a representative. -/
@[simp, grind =] theorem cycleCounts_mk (t : TauCeti.PermutationTriple n) :
    cycleCounts (mk t) = t.cycleCounts := by rw [cycleCounts_def, lift_mk]

/-- Combinatorial Euler characteristic of an isomorphism class of permutation triples. -/
@[expose] noncomputable def eulerChar : TauCeti.PermutationTriple.IsoClass n → ℤ :=
  lift TauCeti.PermutationTriple.eulerChar fun _ _ h ↦ eulerChar_eq_of_equivalent h

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.eulerChar`. -/
theorem eulerChar_def (c : TauCeti.PermutationTriple.IsoClass n) :
    eulerChar c =
      lift TauCeti.PermutationTriple.eulerChar
        (fun _ _ h ↦ eulerChar_eq_of_equivalent h) c := rfl

/-- Evaluation of `PaperLib.PermutationTriple.IsoClass.eulerChar` on a representative. -/
@[simp, grind =] theorem eulerChar_mk (t : TauCeti.PermutationTriple n) :
    eulerChar (mk t) = t.eulerChar := by rw [eulerChar_def, lift_mk]

/-- Combinatorial genus of an isomorphism class of permutation triples. -/
@[expose] noncomputable def genus : TauCeti.PermutationTriple.IsoClass n → ℕ :=
  lift TauCeti.PermutationTriple.genus fun _ _ h ↦ genus_eq_of_equivalent h

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.genus`. -/
theorem genus_def (c : TauCeti.PermutationTriple.IsoClass n) :
    genus c =
      lift TauCeti.PermutationTriple.genus (fun _ _ h ↦ genus_eq_of_equivalent h) c := rfl

/-- Evaluation of `PaperLib.PermutationTriple.IsoClass.genus` on a representative. -/
@[simp, grind =] theorem genus_mk (t : TauCeti.PermutationTriple n) :
    genus (mk t) = t.genus := by rw [genus_def, lift_mk]

/-- Total ramification excess of an isomorphism class of permutation triples. -/
@[expose] noncomputable def totalRamification : TauCeti.PermutationTriple.IsoClass n → ℕ :=
  lift TauCeti.PermutationTriple.totalRamification fun _ _ h ↦
    totalRamification_eq_of_equivalent h

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.totalRamification`. -/
theorem totalRamification_def (c : TauCeti.PermutationTriple.IsoClass n) :
    totalRamification c =
      lift TauCeti.PermutationTriple.totalRamification
        (fun _ _ h ↦ totalRamification_eq_of_equivalent h) c := rfl

/-- Evaluation of `PaperLib.PermutationTriple.IsoClass.totalRamification` on a representative. -/
@[simp, grind =] theorem totalRamification_mk (t : TauCeti.PermutationTriple n) :
    totalRamification (mk t) = t.totalRamification := by rw [totalRamification_def, lift_mk]

/-- Ordered triple of component orders of an isomorphism class of permutation triples. -/
@[expose] noncomputable def orderTriple : TauCeti.PermutationTriple.IsoClass n → ℕ × ℕ × ℕ :=
  lift TauCeti.PermutationTriple.orderTriple fun _ _ h ↦ orderTriple_eq_of_equivalent h

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.orderTriple`. -/
theorem orderTriple_def (c : TauCeti.PermutationTriple.IsoClass n) :
    orderTriple c =
      lift TauCeti.PermutationTriple.orderTriple
        (fun _ _ h ↦ orderTriple_eq_of_equivalent h) c := rfl

/-- Evaluation of `PaperLib.PermutationTriple.IsoClass.orderTriple` on a representative. -/
@[simp, grind =] theorem orderTriple_mk (t : TauCeti.PermutationTriple n) :
    orderTriple (mk t) = t.orderTriple := by rw [orderTriple_def, lift_mk]

/-- Rational orbifold Euler characteristic of an isomorphism class of permutation triples. -/
@[expose] noncomputable def orbifoldEulerChar : TauCeti.PermutationTriple.IsoClass n → ℚ :=
  lift PaperLib.PermutationTriple.orbifoldEulerChar fun _ _ h ↦
    orbifoldEulerChar_eq_of_equivalent h

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.orbifoldEulerChar`. -/
theorem orbifoldEulerChar_def (c : TauCeti.PermutationTriple.IsoClass n) :
    orbifoldEulerChar c =
      lift PaperLib.PermutationTriple.orbifoldEulerChar
        (fun _ _ h ↦ orbifoldEulerChar_eq_of_equivalent h) c := rfl

/-- Evaluation of `PaperLib.PermutationTriple.IsoClass.orbifoldEulerChar` on a representative. -/
@[simp, grind =] theorem orbifoldEulerChar_mk (t : TauCeti.PermutationTriple n) :
    orbifoldEulerChar (mk t) = PaperLib.PermutationTriple.orbifoldEulerChar t := by
  rw [orbifoldEulerChar_def, lift_mk]

/-- Spherical, Euclidean, or hyperbolic geometry type of an isomorphism class of triples. -/
@[expose] noncomputable def geometryType : TauCeti.PermutationTriple.IsoClass n → GeometryType :=
  lift TauCeti.PermutationTriple.geometryType fun _ _ h ↦ geometryType_eq_of_equivalent h

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.geometryType`. -/
theorem geometryType_def (c : TauCeti.PermutationTriple.IsoClass n) :
    geometryType c =
      lift TauCeti.PermutationTriple.geometryType
        (fun _ _ h ↦ geometryType_eq_of_equivalent h) c := rfl

/-- Evaluation of `PaperLib.PermutationTriple.IsoClass.geometryType` on a representative. -/
@[simp, grind =] theorem geometryType_mk (t : TauCeti.PermutationTriple n) :
    geometryType (mk t) = t.geometryType := by rw [geometryType_def, lift_mk]

/-- Regularity (Galois property) of an isomorphism class of permutation triples. -/
@[expose] def IsRegular : TauCeti.PermutationTriple.IsoClass n → Prop :=
  lift TauCeti.PermutationTriple.IsRegular fun _ _ h ↦ propext (isRegular_iff_of_equivalent h)

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.IsRegular`. -/
theorem isRegular_def (c : TauCeti.PermutationTriple.IsoClass n) :
    IsRegular c =
      lift TauCeti.PermutationTriple.IsRegular
        (fun _ _ h ↦ propext (isRegular_iff_of_equivalent h)) c := rfl

/-- Characterization of `PaperLib.PermutationTriple.IsoClass.IsRegular` on a representative. -/
@[simp, grind =] theorem isRegular_mk (t : TauCeti.PermutationTriple n) :
    IsRegular (mk t) ↔ t.IsRegular := by rw [isRegular_def, lift_mk]

/-- Uniform ramification of an isomorphism class of permutation triples. -/
@[expose] def IsUniformlyRamified : TauCeti.PermutationTriple.IsoClass n → Prop :=
  lift TauCeti.PermutationTriple.IsUniformlyRamified fun _ _ h ↦
    propext (isUniformlyRamified_iff_of_equivalent h)

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.IsUniformlyRamified`. -/
theorem isUniformlyRamified_def (c : TauCeti.PermutationTriple.IsoClass n) :
    IsUniformlyRamified c =
      lift TauCeti.PermutationTriple.IsUniformlyRamified
        (fun _ _ h ↦ propext (isUniformlyRamified_iff_of_equivalent h)) c := rfl

/-- Characterization of `PaperLib.PermutationTriple.IsoClass.IsUniformlyRamified`. -/
@[simp, grind =] theorem isUniformlyRamified_mk (t : TauCeti.PermutationTriple n) :
    IsUniformlyRamified (mk t) ↔ t.IsUniformlyRamified := by
  rw [isUniformlyRamified_def, lift_mk]

/-- Polynomial (Shabat) property of an isomorphism class of permutation triples. -/
@[expose] def IsPolynomialTriple : TauCeti.PermutationTriple.IsoClass n → Prop :=
  lift TauCeti.PermutationTriple.IsPolynomialTriple fun _ _ h ↦ propext h.isPolynomialTriple_iff

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.IsPolynomialTriple`. -/
theorem isPolynomialTriple_def (c : TauCeti.PermutationTriple.IsoClass n) :
    IsPolynomialTriple c =
      lift TauCeti.PermutationTriple.IsPolynomialTriple
        (fun _ _ h ↦ propext h.isPolynomialTriple_iff) c := rfl

/-- Characterization of `PaperLib.PermutationTriple.IsoClass.IsPolynomialTriple`. -/
@[simp, grind =] theorem isPolynomialTriple_mk (t : TauCeti.PermutationTriple n) :
    IsPolynomialTriple (mk t) ↔ t.IsPolynomialTriple := by rw [isPolynomialTriple_def, lift_mk]

/-- Bicolored plane-tree property of an isomorphism class of permutation triples. -/
@[expose] def IsPlaneTree : TauCeti.PermutationTriple.IsoClass n → Prop :=
  lift TauCeti.PermutationTriple.IsPlaneTree fun _ _ h ↦ propext h.isPlaneTree_iff

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.IsPlaneTree`. -/
theorem isPlaneTree_def (c : TauCeti.PermutationTriple.IsoClass n) :
    IsPlaneTree c =
      lift TauCeti.PermutationTriple.IsPlaneTree
        (fun _ _ h ↦ propext h.isPlaneTree_iff) c := rfl

/-- Characterization of `PaperLib.PermutationTriple.IsoClass.IsPlaneTree` on a representative. -/
@[simp, grind =] theorem isPlaneTree_mk (t : TauCeti.PermutationTriple n) :
    IsPlaneTree (mk t) ↔ t.IsPlaneTree := by rw [isPlaneTree_def, lift_mk]

/-- Pre-cleanliness (`σ₁² = 1`) of an isomorphism class of permutation triples. -/
@[expose] def IsPreclean : TauCeti.PermutationTriple.IsoClass n → Prop :=
  lift TauCeti.PermutationTriple.IsPreclean fun _ _ h ↦ propext h.isPreclean_iff

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.IsPreclean`. -/
theorem isPreclean_def (c : TauCeti.PermutationTriple.IsoClass n) :
    IsPreclean c =
      lift TauCeti.PermutationTriple.IsPreclean
        (fun _ _ h ↦ propext h.isPreclean_iff) c := rfl

/-- Characterization of `PaperLib.PermutationTriple.IsoClass.IsPreclean` on a representative. -/
@[simp, grind =] theorem isPreclean_mk (t : TauCeti.PermutationTriple n) :
    IsPreclean (mk t) ↔ t.IsPreclean := by rw [isPreclean_def, lift_mk]

/-- Cleanliness (fixed-point-free involution `σ₁`) of an isomorphism class of triples. -/
@[expose] def IsClean : TauCeti.PermutationTriple.IsoClass n → Prop :=
  lift TauCeti.PermutationTriple.IsClean fun _ _ h ↦ propext h.isClean_iff

/-- Defining equation for `PaperLib.PermutationTriple.IsoClass.IsClean`. -/
theorem isClean_def (c : TauCeti.PermutationTriple.IsoClass n) :
    IsClean c =
      lift TauCeti.PermutationTriple.IsClean (fun _ _ h ↦ propext h.isClean_iff) c := rfl

/-- Characterization of `PaperLib.PermutationTriple.IsoClass.IsClean` on a representative. -/
@[simp, grind =] theorem isClean_mk (t : TauCeti.PermutationTriple n) :
    IsClean (mk t) ↔ t.IsClean := by rw [isClean_def, lift_mk]

/-- Non-vacuity witness on nontrivial `Fin 3`: `mk (cyclicTriple 3)` satisfies
`PaperLib.PermutationTriple.IsoClass.IsPolynomialTriple`. -/
theorem exists_isPolynomialTriple_three :
    ∃ c : TauCeti.PermutationTriple.IsoClass 3, IsPolynomialTriple c :=
  ⟨mk (cyclicTriple 3),
    (isPolynomialTriple_mk _).mpr isPlaneTree_cyclicTriple_three.isPolynomialTriple⟩

/-- Non-tautology witness on nontrivial `Fin 3`: `mk s3Triple` does not satisfy
`PaperLib.PermutationTriple.IsoClass.IsPolynomialTriple` (two cycles over `∞`). -/
theorem exists_not_isPolynomialTriple_three :
    ∃ c : TauCeti.PermutationTriple.IsoClass 3, ¬ IsPolynomialTriple c :=
  ⟨mk s3Triple, mt (isPolynomialTriple_mk s3Triple).mp not_isPolynomialTriple_s3Triple.2⟩

end IsoClass

end PermutationTriple

/-! ### 3. Invariants and structural predicates on `TauCeti.ConnectedIsoClass` -/

namespace ConnectedIsoClass

open TauCeti.ConnectedIsoClass

variable {n : ℕ}

/-- Ordered branch-point cycle counts of a connected isomorphism class of permutation triples. -/
@[expose] noncomputable def cycleCounts (c : TauCeti.ConnectedIsoClass n) : ℕ × ℕ × ℕ :=
  PermutationTriple.IsoClass.cycleCounts c.forget

/-- Defining equation for `PaperLib.ConnectedIsoClass.cycleCounts`. -/
theorem cycleCounts_def (c : TauCeti.ConnectedIsoClass n) :
    cycleCounts c = PermutationTriple.IsoClass.cycleCounts c.forget := rfl

/-- Evaluation of `PaperLib.ConnectedIsoClass.cycleCounts` on a representative. -/
@[simp, grind =] theorem cycleCounts_mk (t : ConnectedTriple n) :
    cycleCounts (mk t) = t.1.cycleCounts := by simp [cycleCounts_def]

/-- Combinatorial Euler characteristic of a connected isomorphism class of triples. -/
@[expose] noncomputable def eulerChar (c : TauCeti.ConnectedIsoClass n) : ℤ :=
  PermutationTriple.IsoClass.eulerChar c.forget

/-- Defining equation for `PaperLib.ConnectedIsoClass.eulerChar`. -/
theorem eulerChar_def (c : TauCeti.ConnectedIsoClass n) :
    eulerChar c = PermutationTriple.IsoClass.eulerChar c.forget := rfl

/-- Evaluation of `PaperLib.ConnectedIsoClass.eulerChar` on a representative. -/
@[simp, grind =] theorem eulerChar_mk (t : ConnectedTriple n) :
    eulerChar (mk t) = t.1.eulerChar := by simp [eulerChar_def]

/-- Genus of a connected isomorphism class of permutation triples. -/
@[expose] noncomputable def genus (c : TauCeti.ConnectedIsoClass n) : ℕ :=
  PermutationTriple.IsoClass.genus c.forget

/-- Defining equation for `PaperLib.ConnectedIsoClass.genus`. -/
theorem genus_def (c : TauCeti.ConnectedIsoClass n) :
    genus c = PermutationTriple.IsoClass.genus c.forget := rfl

/-- Evaluation of `PaperLib.ConnectedIsoClass.genus` on a representative. -/
@[simp, grind =] theorem genus_mk (t : ConnectedTriple n) :
    genus (mk t) = t.1.genus := by simp [genus_def]

/-- Total ramification excess of a connected isomorphism class of permutation triples. -/
@[expose] noncomputable def totalRamification (c : TauCeti.ConnectedIsoClass n) : ℕ :=
  PermutationTriple.IsoClass.totalRamification c.forget

/-- Defining equation for `PaperLib.ConnectedIsoClass.totalRamification`. -/
theorem totalRamification_def (c : TauCeti.ConnectedIsoClass n) :
    totalRamification c = PermutationTriple.IsoClass.totalRamification c.forget := rfl

/-- Evaluation of `PaperLib.ConnectedIsoClass.totalRamification` on a representative. -/
@[simp, grind =] theorem totalRamification_mk (t : ConnectedTriple n) :
    totalRamification (mk t) = t.1.totalRamification := by simp [totalRamification_def]

/-- Ordered triple of component orders of a connected isomorphism class of triples. -/
@[expose] noncomputable def orderTriple (c : TauCeti.ConnectedIsoClass n) : ℕ × ℕ × ℕ :=
  PermutationTriple.IsoClass.orderTriple c.forget

/-- Defining equation for `PaperLib.ConnectedIsoClass.orderTriple`. -/
theorem orderTriple_def (c : TauCeti.ConnectedIsoClass n) :
    orderTriple c = PermutationTriple.IsoClass.orderTriple c.forget := rfl

/-- Evaluation of `PaperLib.ConnectedIsoClass.orderTriple` on a representative. -/
@[simp, grind =] theorem orderTriple_mk (t : ConnectedTriple n) :
    orderTriple (mk t) = t.1.orderTriple := by simp [orderTriple_def]

/-- Rational orbifold Euler characteristic of a connected isomorphism class of triples. -/
@[expose] noncomputable def orbifoldEulerChar (c : TauCeti.ConnectedIsoClass n) : ℚ :=
  PermutationTriple.IsoClass.orbifoldEulerChar c.forget

/-- Defining equation for `PaperLib.ConnectedIsoClass.orbifoldEulerChar`. -/
theorem orbifoldEulerChar_def (c : TauCeti.ConnectedIsoClass n) :
    orbifoldEulerChar c = PermutationTriple.IsoClass.orbifoldEulerChar c.forget := rfl

/-- Evaluation of `PaperLib.ConnectedIsoClass.orbifoldEulerChar` on a representative. -/
@[simp, grind =] theorem orbifoldEulerChar_mk (t : ConnectedTriple n) :
    orbifoldEulerChar (mk t) = PermutationTriple.orbifoldEulerChar t.1 := by
  simp [orbifoldEulerChar_def]

/-- Geometry type of a connected isomorphism class of permutation triples. -/
@[expose] noncomputable def geometryType (c : TauCeti.ConnectedIsoClass n) : GeometryType :=
  PermutationTriple.IsoClass.geometryType c.forget

/-- Defining equation for `PaperLib.ConnectedIsoClass.geometryType`. -/
theorem geometryType_def (c : TauCeti.ConnectedIsoClass n) :
    geometryType c = PermutationTriple.IsoClass.geometryType c.forget := rfl

/-- Evaluation of `PaperLib.ConnectedIsoClass.geometryType` on a representative. -/
@[simp, grind =] theorem geometryType_mk (t : ConnectedTriple n) :
    geometryType (mk t) = t.1.geometryType := by simp [geometryType_def]

/-- Regularity (Galois property) of a connected isomorphism class of permutation triples. -/
def IsRegular (c : TauCeti.ConnectedIsoClass n) : Prop :=
  PermutationTriple.IsoClass.IsRegular c.forget

/-- Characterization of `PaperLib.ConnectedIsoClass.IsRegular` via `c.forget`. -/
@[grind =] theorem isRegular_iff (c : TauCeti.ConnectedIsoClass n) :
    IsRegular c ↔ PermutationTriple.IsoClass.IsRegular c.forget := Iff.rfl

/-- Characterization of `PaperLib.ConnectedIsoClass.IsRegular` on a representative. -/
@[simp, grind =] theorem isRegular_mk (t : ConnectedTriple n) :
    IsRegular (mk t) ↔ t.1.IsRegular := by simp [isRegular_iff]

/-- Uniform ramification of a connected isomorphism class of permutation triples. -/
def IsUniformlyRamified (c : TauCeti.ConnectedIsoClass n) : Prop :=
  PermutationTriple.IsoClass.IsUniformlyRamified c.forget

/-- Characterization of `PaperLib.ConnectedIsoClass.IsUniformlyRamified` via `c.forget`. -/
@[grind =] theorem isUniformlyRamified_iff (c : TauCeti.ConnectedIsoClass n) :
    IsUniformlyRamified c ↔ PermutationTriple.IsoClass.IsUniformlyRamified c.forget := Iff.rfl

/-- Characterization of `PaperLib.ConnectedIsoClass.IsUniformlyRamified` on a representative. -/
@[simp, grind =] theorem isUniformlyRamified_mk (t : ConnectedTriple n) :
    IsUniformlyRamified (mk t) ↔ t.1.IsUniformlyRamified := by simp [isUniformlyRamified_iff]

/-- Polynomial (Shabat) property of a connected isomorphism class of permutation triples. -/
def IsPolynomialTriple (c : TauCeti.ConnectedIsoClass n) : Prop :=
  PermutationTriple.IsoClass.IsPolynomialTriple c.forget

/-- Characterization of `PaperLib.ConnectedIsoClass.IsPolynomialTriple` via `c.forget`. -/
@[grind =] theorem isPolynomialTriple_iff (c : TauCeti.ConnectedIsoClass n) :
    IsPolynomialTriple c ↔ PermutationTriple.IsoClass.IsPolynomialTriple c.forget := Iff.rfl

/-- Characterization of `PaperLib.ConnectedIsoClass.IsPolynomialTriple` on a representative. -/
@[simp, grind =] theorem isPolynomialTriple_mk (t : ConnectedTriple n) :
    IsPolynomialTriple (mk t) ↔ t.1.IsPolynomialTriple := by simp [isPolynomialTriple_iff]

/-- Bicolored plane-tree property of a connected isomorphism class of permutation triples. -/
def IsPlaneTree (c : TauCeti.ConnectedIsoClass n) : Prop :=
  PermutationTriple.IsoClass.IsPlaneTree c.forget

/-- Characterization of `PaperLib.ConnectedIsoClass.IsPlaneTree` via `c.forget`. -/
@[grind =] theorem isPlaneTree_iff (c : TauCeti.ConnectedIsoClass n) :
    IsPlaneTree c ↔ PermutationTriple.IsoClass.IsPlaneTree c.forget := Iff.rfl

/-- Characterization of `PaperLib.ConnectedIsoClass.IsPlaneTree` on a representative. -/
@[simp, grind =] theorem isPlaneTree_mk (t : ConnectedTriple n) :
    IsPlaneTree (mk t) ↔ t.1.IsPlaneTree := by simp [isPlaneTree_iff]

/-- Pre-cleanliness of a connected isomorphism class of permutation triples. -/
def IsPreclean (c : TauCeti.ConnectedIsoClass n) : Prop :=
  PermutationTriple.IsoClass.IsPreclean c.forget

/-- Characterization of `PaperLib.ConnectedIsoClass.IsPreclean` via `c.forget`. -/
@[grind =] theorem isPreclean_iff (c : TauCeti.ConnectedIsoClass n) :
    IsPreclean c ↔ PermutationTriple.IsoClass.IsPreclean c.forget := Iff.rfl

/-- Characterization of `PaperLib.ConnectedIsoClass.IsPreclean` on a representative. -/
@[simp, grind =] theorem isPreclean_mk (t : ConnectedTriple n) :
    IsPreclean (mk t) ↔ t.1.IsPreclean := by simp [isPreclean_iff]

/-- Cleanliness of a connected isomorphism class of permutation triples. -/
def IsClean (c : TauCeti.ConnectedIsoClass n) : Prop :=
  PermutationTriple.IsoClass.IsClean c.forget

/-- Characterization of `PaperLib.ConnectedIsoClass.IsClean` via `c.forget`. -/
@[grind =] theorem isClean_iff (c : TauCeti.ConnectedIsoClass n) :
    IsClean c ↔ PermutationTriple.IsoClass.IsClean c.forget := Iff.rfl

/-- Characterization of `PaperLib.ConnectedIsoClass.IsClean` on a representative. -/
@[simp, grind =] theorem isClean_mk (t : ConnectedTriple n) :
    IsClean (mk t) ↔ t.1.IsClean := by simp [isClean_iff]

/-- Non-vacuity witness on nontrivial `Fin 3`: the connected class of `cyclicTriple 3` satisfies
`PaperLib.ConnectedIsoClass.IsPolynomialTriple`. -/
theorem exists_isPolynomialTriple_three :
    ∃ c : TauCeti.ConnectedIsoClass 3, IsPolynomialTriple c :=
  ⟨mk ⟨TauCeti.PermutationTriple.cyclicTriple 3,
      TauCeti.PermutationTriple.isConnected_cyclicTriple_iff.mpr three_ne_zero⟩,
    (isPolynomialTriple_mk _).mpr
      TauCeti.PermutationTriple.isPlaneTree_cyclicTriple_three.isPolynomialTriple⟩

/-- Non-tautology witness on nontrivial `Fin 3`: the connected class of `s3Triple` fails
`PaperLib.ConnectedIsoClass.IsPolynomialTriple` (two cycles over `∞`). -/
theorem exists_not_isPolynomialTriple_three :
    ∃ c : TauCeti.ConnectedIsoClass 3, ¬ IsPolynomialTriple c :=
  ⟨mk ⟨TauCeti.PermutationTriple.s3Triple, TauCeti.PermutationTriple.isConnected_s3Triple⟩,
    mt (isPolynomialTriple_mk _).mp
      TauCeti.PermutationTriple.not_isPolynomialTriple_s3Triple.2⟩

end ConnectedIsoClass

end PaperLib
