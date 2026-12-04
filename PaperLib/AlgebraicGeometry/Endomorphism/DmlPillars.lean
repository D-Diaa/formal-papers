module

public import PaperLib.AlgebraicGeometry.Endomorphism.GhiocaScanlon
public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Witnesses

import PaperLib.AlgebraicGeometry.Morphisms.EtaleDML.SmoothAtlas

/-!
# Bell–Ghioca–Tucker Étale DML Theorem, Base Cases, and Sharpness

This module proves the published Bell–Ghioca–Tucker étale Dynamical Mordell–Lang theorem over `ℂ`
directly under standard Lean axioms (via `PaperLib.AlgebraicGeometry.Morphisms.EtaleDML`),
together with its closed-subset and arbitrary-closed-immersion corollaries and unmarked base cases
and hypothesis-sharpness counterexamples:

1. **Bell–Ghioca–Tucker étale Dynamical Mordell–Lang theorem** (`bell_ghioca_tucker_etale_dml`;
   Bell–Ghioca–Tucker 2010, Theorem 1.3): for every quasi-projective `ℂ`-scheme `X`
   (`[IsQuasiProjective (X ↘ Spec (.of ℂ))]`) and every étale `ℂ`-endomorphism `f : X ⟶ X`,
   `f.HasDMLProperty ℂ` holds (`\label{thm:ag-endo-bgt-etale-dml}`).
2. **Ergonomic corollaries**: closed-subset and arbitrary-closed-subscheme return-time theorems
   (`bell_ghioca_tucker_etale_dml_isClosed`, `bell_ghioca_tucker_etale_dml_returnTimeSet`).
3. **Unmarked base cases and hypothesis-sharpness counterexamples (under standard Lean axioms)**
   (`\label{def:ag-endo-affine-translation}`, `\label{prop:ag-endo-dml-pillars-witnesses}`):
   - *Finite-order base case*: `Scheme.Hom.hasDMLProperty_of_iterateHom_eq_id` proves under standard
     Lean axioms that every finite-order `K`-endomorphism (`f.iterateHom d = 𝟙 X`, `0 < d`) is an
     étale automorphism satisfying `HasDMLProperty K`.
   - *Affine-translation base case*: `hasDMLProperty_affineSpaceTrans` proves under standard Lean
     axioms that every translation `x ↦ x + c` on `𝔸ⁿ_K = Spec (.of (MvPolynomial (Fin n) K))` over
     a characteristic-zero field `K` is an étale automorphism satisfying `HasDMLProperty K`.
   - *Necessity of quasi-compactness in Bell–Ghioca–Tucker (2010)*: on
     `Scheme.countableSpecCoprod ℂ` (which is locally of finite type and separated over
     `Spec (.of ℂ)`, with `Scheme.countableSpecShift ℂ` an open-and-closed immersion and hence
     étale), `not_hasDMLProperty_countableSpecShift` refutes `HasDMLProperty ℂ` via the discrete
     closed subset `⋃ k : ℕ, Set.range (ι_{2^k})`.
   - *Necessity of characteristic zero even for étale automorphisms*: `isIso_lechDiagEnd` and
     `etale_lechDiagEnd` prove under standard Lean axioms that Lech's counterexample `lechDiagEnd`
     on `𝔸³_{𝔽₂(T)}` is an étale `𝔽₂(T)`-automorphism of a smooth quasi-projective
     `𝔽₂(T)`-variety failing `HasDMLProperty (RatFunc (ZMod 2))`
     (`exists_etale_charP_not_hasDMLProperty`).

## Main definitions

* `AlgebraicGeometry.affineSpaceTransAlgHom`, `AlgebraicGeometry.affineSpaceTrans`.

## Main results

* `AlgebraicGeometry.bell_ghioca_tucker_etale_dml`,
  `AlgebraicGeometry.bell_ghioca_tucker_etale_dml_isClosed`,
  `AlgebraicGeometry.bell_ghioca_tucker_etale_dml_returnTimeSet`.
* `AlgebraicGeometry.Scheme.Hom.isIso_of_iterateHom_eq_id`,
  `AlgebraicGeometry.Scheme.Hom.etale_of_iterateHom_eq_id`,
  `AlgebraicGeometry.Scheme.Hom.hasDMLProperty_of_iterateHom_eq_id`,
  `AlgebraicGeometry.etale_affineSpaceTrans`,
  `AlgebraicGeometry.hasDMLProperty_affineSpaceTrans`.
* `AlgebraicGeometry.not_isQuasiProjective_countableSpecCoprodToSpec`,
  `AlgebraicGeometry.not_hasDMLProperty_countableSpecShift`,
  `AlgebraicGeometry.isIso_lechDiagEnd`, `AlgebraicGeometry.etale_lechDiagEnd`,
  `AlgebraicGeometry.exists_etale_charP_not_hasDMLProperty`.

## References

* J. P. Bell, D. Ghioca, and T. J. Tucker, *The dynamical Mordell-Lang problem for étale maps*,
  Amer. J. Math. **132** (2010), no. 6, 1655–1675, Theorem 1.3, `doi:10.1353/ajm.2010.a404144`.
* J. P. Bell, D. Ghioca, and T. J. Tucker, *The Dynamical Mordell–Lang Conjecture*,
  Mathematical Surveys and Monographs **210**, American Mathematical Society, Providence, RI,
  2016, `doi:10.1090/surv/210`.
* D. Ghioca and T. J. Tucker, *Periodic points, linearizing maps, and the dynamical Mordell–Lang
  problem*, J. Number Theory **129** (2009), no. 6, 1392–1403, `doi:10.1016/j.jnt.2008.09.014`.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics **241**,
  Springer, New York, 2007, `doi:10.1007/978-0-387-69904-2`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Characteristic-Zero Étale Dynamical Mordell–Lang Theorem -/

/-- **Bell–Ghioca–Tucker Étale Dynamical Mordell–Lang Theorem**
(J. P. Bell, D. Ghioca, and T. J. Tucker, *The dynamical Mordell-Lang problem for étale maps*,
*Amer. J. Math.* **132** (2010), no. 6, 1655–1675, Theorem 1.3, `doi:10.1353/ajm.2010.a404144`;
see also *The Dynamical Mordell–Lang Conjecture*, Math. Surveys Monogr. **210**, AMS, 2016,
`doi:10.1090/surv/210`): for every quasi-projective scheme `X` over `ℂ`
(`[IsQuasiProjective (X ↘ Spec (.of ℂ))]`) and every étale `ℂ`-endomorphism `f : X ⟶ X`,
`f` satisfies `HasDMLProperty ℂ`. -/
theorem bell_ghioca_tucker_etale_dml
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsQuasiProjective (X ↘ Spec (.of ℂ))]
    (f : X ⟶ X) [f.IsOver (Spec (.of ℂ))] [Etale f] :
    f.HasDMLProperty ℂ :=
  PaperLib.EtaleDML.hasDMLProperty_of_etale_complex X f

/-! ### 2. Standard Consequences -/

/-- Closed-subset form of `bell_ghioca_tucker_etale_dml`: for any étale `ℂ`-endomorphism `f` of a
quasi-projective `ℂ`-scheme `X`, any `x ∈ X(ℂ)`, and any Zariski-closed `Z : Set X`, the return-time
set `{n : ℕ | f.iterateHom n (x.hom (IsLocalRing.closedPoint ℂ)) ∈ Z}` is a finite union of
arithmetic progressions. -/
theorem bell_ghioca_tucker_etale_dml_isClosed
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsQuasiProjective (X ↘ Spec (.of ℂ))]
    (f : X ⟶ X) [f.IsOver (Spec (.of ℂ))] [Etale f]
    (x : (X ↘ Spec (.of ℂ)).RationalPoint ℂ) (Z : Set X) (hZ : IsClosed Z) :
    IsFiniteUnionArithProg {n : ℕ | f.iterateHom n (x.hom (IsLocalRing.closedPoint ℂ)) ∈ Z} :=
  (f.hasDMLProperty_iff_isClosed ℂ).mp (bell_ghioca_tucker_etale_dml X f) x Z hZ

/-- Arbitrary-closed-immersion return-time form of `bell_ghioca_tucker_etale_dml`: for any étale
`ℂ`-endomorphism `f : X ⟶ X` of a quasi-projective `ℂ`-scheme `X`, any `ℂ`-point
`α : Spec (.of ℂ) ⟶ X`, and any closed immersion `ιV : V ⟶ X` (without requiring `[IsReduced V]`),
`f.returnTimeSet ℂ α ιV` is a finite union of arithmetic progressions. -/
theorem bell_ghioca_tucker_etale_dml_returnTimeSet
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsQuasiProjective (X ↘ Spec (.of ℂ))]
    (f : X ⟶ X) [Scheme.Hom.IsOver f (Spec (.of ℂ))] [Etale f]
    (α : Spec (.of ℂ) ⟶ X) [Scheme.Hom.IsOver α (Spec (.of ℂ))]
    (V : Scheme.{0}) (ιV : V ⟶ X) [IsClosedImmersion ιV] :
    IsFiniteUnionArithProg (f.returnTimeSet ℂ α ιV) :=
  (f.hasDMLProperty_iff_forall_isClosedImmersion ℂ).mp (bell_ghioca_tucker_etale_dml X f) α V ιV

/-! ### 3. Base Cases (under standard Lean axioms): Finite-Order and Affine Translations -/

namespace Scheme.Hom

/-- Any scheme endomorphism `f : X ⟶ X` of finite positive order `d > 0` (`f.iterateHom d = 𝟙 X`)
is an isomorphism with inverse `f.iterateHom (d - 1)`. -/
theorem isIso_of_iterateHom_eq_id {X : Scheme.{u}} (f : X ⟶ X) {d : ℕ} (hd : 0 < d)
    (hf : f.iterateHom d = 𝟙 X) : IsIso f :=
  ⟨f.iterateHom (d - 1),
    by rw [← f.iterateHom_succ', Nat.sub_add_cancel hd, hf],
    by rw [← f.iterateHom_succ, Nat.sub_add_cancel hd, hf]⟩

/-- Any scheme endomorphism `f : X ⟶ X` of finite positive order `d > 0` (`f.iterateHom d = 𝟙 X`)
is étale. -/
theorem etale_of_iterateHom_eq_id {X : Scheme.{u}} (f : X ⟶ X) {d : ℕ} (hd : 0 < d)
    (hf : f.iterateHom d = 𝟙 X) : Etale f := by
  have : IsIso f := f.isIso_of_iterateHom_eq_id hd hf
  infer_instance

/-- **Finite-order base case (under standard Lean axioms)**: for any field `K`, any `K`-scheme `X`,
and any `K`-endomorphism `f : X ⟶ X` satisfying `f.iterateHom d = 𝟙 X` for some `d > 0`,
`f.HasDMLProperty K` holds unconditionally. -/
theorem hasDMLProperty_of_iterateHom_eq_id {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (f : X ⟶ X) [f.IsOver (Spec (.of K))] {d : ℕ} (hd : 0 < d)
    (hf : f.iterateHom d = 𝟙 X) : f.HasDMLProperty K := by
  refine hasDMLProperty_of_iterate hd ?_
  rw [hasDMLProperty_iff_isClosed K]
  intro x Z _
  have hid (n : ℕ) : (f.iterateHom d).iterateHom n = 𝟙 X := by
    rw [hf]
    induction n with
    | zero => rfl
    | succ n ih => rw [iterateHom_succ, ih, Category.id_comp]
  set S : Set ℕ :=
    {n : ℕ | (f.iterateHom d).iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∈ Z}
  by_cases hx : x.hom (IsLocalRing.closedPoint K) ∈ Z
  · rw [Set.eq_univ_of_forall (s := S) fun n ↦ by
      change (f.iterateHom d).iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∈ Z
      rw [hid n]; exact hx]
    exact isFiniteUnionArithProg_univ
  · rw [Set.eq_empty_of_forall_notMem (s := S) fun n ↦ by
      change (f.iterateHom d).iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∉ Z
      rw [hid n]; exact hx]
    exact isFiniteUnionArithProg_empty

end Scheme.Hom

section AffineSpaceTranslation

/-- Coordinate translation `K`-algebra endomorphism `Xᵢ ↦ Xᵢ + cᵢ` on `MvPolynomial (Fin n) K`. -/
@[expose]
noncomputable def affineSpaceTransAlgHom {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)

/-- Definitional unfolding of `affineSpaceTransAlgHom`. -/
theorem affineSpaceTransAlgHom_def {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K) :
    affineSpaceTransAlgHom c =
      MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i) := rfl

@[simp, grind =]
theorem affineSpaceTransAlgHom_X {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K) (i : Fin n) :
    affineSpaceTransAlgHom c (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (c i) := by
  simp [affineSpaceTransAlgHom]

/-- Translation `K`-endomorphism `x ↦ x + c` on affine `n`-space
`Spec (.of (MvPolynomial (Fin n) K))`. -/
@[expose]
noncomputable def affineSpaceTrans {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K) :
    Spec (.of (MvPolynomial (Fin n) K)) ⟶ Spec (.of (MvPolynomial (Fin n) K)) :=
  Spec.map (CommRingCat.ofHom (affineSpaceTransAlgHom c).toRingHom)

/-- Definitional unfolding of `affineSpaceTrans`. -/
theorem affineSpaceTrans_def {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K) :
    affineSpaceTrans c = Spec.map (CommRingCat.ofHom (affineSpaceTransAlgHom c).toRingHom) := rfl

/-- `affineSpaceTrans c` is a morphism over `Spec (.of K)`. -/
instance instIsOverAffineSpaceTrans {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K) :
    (affineSpaceTrans c).IsOver (Spec (.of K)) where
  comp_over := by
    rw [specOverSpec_over, affineSpaceTrans_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact (affineSpaceTransAlgHom c).comp_algebraMap

/-- Every affine translation `affineSpaceTrans c` is an isomorphism (with inverse
`affineSpaceTrans (-c)`), hence étale. -/
theorem etale_affineSpaceTrans {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K) :
    Etale (affineSpaceTrans c) := by
  have hcomp (v w : Fin n → K) (hvw : ∀ i, v i + w i = 0) :
      affineSpaceTrans v ≫ affineSpaceTrans w = 𝟙 (Spec (.of (MvPolynomial (Fin n) K))) := by
    rw [affineSpaceTrans_def, affineSpaceTrans_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : (affineSpaceTransAlgHom v).toRingHom.comp (affineSpaceTransAlgHom w).toRingHom =
        RingHom.id (MvPolynomial (Fin n) K) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [affineSpaceTransAlgHom]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
          affineSpaceTransAlgHom_X, map_add, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
        rw [add_assoc, ← map_add, hvw i, map_zero, add_zero]
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (affineSpaceTrans c) :=
    ⟨affineSpaceTrans (-c),
      hcomp c (-c) fun i ↦ add_neg_cancel (c i),
      hcomp (-c) c fun i ↦ neg_add_cancel (c i)⟩
  infer_instance

/-- Iterating the coordinate translation `K`-algebra endomorphism `affineSpaceTransAlgHom c` `t`
times sends `MvPolynomial.X i` to `MvPolynomial.X i + MvPolynomial.C ((t : K) * c i)`. -/
theorem affineSpaceTransAlgHom_pow_X {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K)
    (t : ℕ) (i : Fin n) :
    ((affineSpaceTransAlgHom c ^ t) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
      (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C ((t : K) * c i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, map_add, affineSpaceTransAlgHom_X,
      MvPolynomial.C_eq_algebraMap, AlgHom.commutes, Nat.cast_succ, add_mul, one_mul, add_assoc,
      ← map_add, add_comm (c i)]

/-- The `t`-fold scheme iterate of `affineSpaceTrans c` is `Spec.map` of
`affineSpaceTransAlgHom c ^ t`. -/
theorem affineSpaceTrans_iterateHom {K : Type u} [CommRing K] {n : ℕ} (c : Fin n → K)
    (t : ℕ) :
    (affineSpaceTrans c).iterateHom t =
      Spec.map (CommRingCat.ofHom (affineSpaceTransAlgHom c ^ t).toRingHom) := by
  induction t with
  | zero => rw [Scheme.Hom.iterateHom_zero]; exact (Spec.map_id _).symm
  | succ t ih =>
    rw [Scheme.Hom.iterateHom_succ, ih, affineSpaceTrans_def, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl

/-- **Affine-translation base case (under standard Lean axioms)**: over any field `K` of
characteristic zero, every translation `affineSpaceTrans c` on
`Spec (.of (MvPolynomial (Fin n) K))` satisfies `HasDMLProperty K` unconditionally. -/
theorem hasDMLProperty_affineSpaceTrans {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (c : Fin n → K) :
    (affineSpaceTrans c).HasDMLProperty K := by
  classical
  rw [Scheme.Hom.hasDMLProperty_iff_isClosed K]
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  have hptK : ptK.asIdeal = ⊥ :=
    eq_bot_iff.mpr fun a ha ↦ by_contra fun ha0 ↦
      ptK.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
        (mul_inv_cancel₀ ha0 ▸ ptK.asIdeal.mul_mem_right a⁻¹ ha))
  intro x Z hZ
  have hZ' : IsClosed (Z : Set (PrimeSpectrum (MvPolynomial (Fin n) K))) := hZ
  obtain ⟨S, hZ_eq⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZ'
  obtain ⟨φ₀, hx_eq⟩ := Spec.map_surjective x.hom
  have hφ₀_comm : ∀ r : K, φ₀.hom (algebraMap K (MvPolynomial (Fin n) K) r) = r := by
    have hx := x.comp_eq
    rw [← hx_eq, specOverSpec_over, ← Spec.map_comp] at hx
    exact fun r ↦ congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of K ↦ g r)
      (Spec.map_injective hx)
  let α' : MvPolynomial (Fin n) K →ₐ[K] K := { φ₀.hom with commutes' := hφ₀_comm }
  let a : Fin n → K := fun i ↦ α' (MvPolynomial.X i)
  let polyOf : MvPolynomial (Fin n) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval fun i ↦ Polynomial.C (a i) + Polynomial.C (c i) * Polynomial.X
  have heval (t : ℕ) (f : MvPolynomial (Fin n) K) :
      α' ((affineSpaceTransAlgHom c ^ t) f) = (polyOf f).eval (t : K) := by
    have hcomp : α'.comp (affineSpaceTransAlgHom c ^ t) =
        (Polynomial.aeval (t : K)).comp polyOf := by
      apply MvPolynomial.algHom_ext; intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, affineSpaceTransAlgHom_pow_X, map_add,
        MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      simp only [polyOf, MvPolynomial.aeval_X, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, a, mul_comm]
    have happ := AlgHom.congr_fun hcomp f
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at happ
  have hset : {t : ℕ | (affineSpaceTrans c).iterateHom t (x.hom (IsLocalRing.closedPoint K)) ∈ Z} =
      {t : ℕ | ∀ f ∈ S, (polyOf f).eval (t : K) = 0} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    have hlhs : ((affineSpaceTrans c).iterateHom t (x.hom (IsLocalRing.closedPoint K)) ∈ Z) ↔
        PrimeSpectrum.comap (φ₀.hom.comp (affineSpaceTransAlgHom c ^ t).toRingHom) ptK ∈
          PrimeSpectrum.zeroLocus S := by
      have hp : (affineSpaceTrans c).iterateHom t (x.hom ptK) =
          (Spec.map (CommRingCat.ofHom (φ₀.hom.comp (affineSpaceTransAlgHom c ^ t).toRingHom)))
            ptK := by
        rw [← hx_eq, affineSpaceTrans_iterateHom, ← Scheme.Hom.comp_apply, ← Spec.map_comp]
        rfl
      change (affineSpaceTrans c).iterateHom t (x.hom ptK) ∈ Z ↔ _
      rw [hp]
      exact Eq.to_iff (congrArg (fun U : Set (PrimeSpectrum _) ↦ _ ∈ U) hZ_eq)
    rw [hlhs, PrimeSpectrum.mem_zeroLocus]
    refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
    · have hmem := h hf
      rw [SetLike.mem_coe, PrimeSpectrum.comap_asIdeal, hptK, Ideal.mem_comap,
        Ideal.mem_bot, RingHom.comp_apply] at hmem
      exact (heval t f).symm.trans hmem
    · rw [SetLike.mem_coe, PrimeSpectrum.comap_asIdeal, hptK, Ideal.mem_comap,
        Ideal.mem_bot, RingHom.comp_apply]
      exact (heval t f).trans (h f hf)
  rw [hset]
  set T : Set ℕ := {t : ℕ | ∀ f ∈ S, (polyOf f).eval (t : K) = 0}
  by_cases hall : ∀ f ∈ S, polyOf f = 0
  · rw [Set.eq_univ_of_forall (s := T) fun t f hf ↦ by rw [hall f hf, Polynomial.eval_zero]]
    exact isFiniteUnionArithProg_univ
  · push Not at hall
    obtain ⟨f₀, hf₀S, hf₀_ne⟩ := hall
    have hKfin : ({z : K | z ∈ (polyOf f₀).roots}).Finite :=
      (polyOf f₀).roots.toFinset.finite_toSet.subset fun z hz ↦ Multiset.mem_toFinset.mpr hz
    refine IsFiniteUnionArithProg.of_finite ((hKfin.preimage Nat.cast_injective.injOn).subset ?_)
    intro t ht
    change (t : K) ∈ (polyOf f₀).roots
    rw [Polynomial.mem_roots hf₀_ne, Polynomial.IsRoot.def]
    exact ht f₀ hf₀S

end AffineSpaceTranslation

/-! ### 4. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- Canonical `Spec (.of k)`-scheme structure on `Scheme.countableSpecCoprod k` via
`Scheme.countableSpecCoprodToSpec k`. -/
noncomputable local instance instOverCountableSpecCoprod (k : Type u) [CommRing k] :
    (Scheme.countableSpecCoprod k).Over (Spec (.of k)) :=
  ⟨Scheme.countableSpecCoprodToSpec k⟩

/-- `Scheme.countableSpecShift k` is a morphism over `Spec (.of k)`. -/
local instance instIsOverCountableSpecShift (k : Type u) [CommRing k] :
    (Scheme.countableSpecShift k).IsOver (Spec (.of k)) :=
  ⟨Scheme.countableSpecShift_comp_toSpec k⟩

/-- Over any nontrivial commutative ring `k`, `Scheme.countableSpecCoprodToSpec k` is **not**
quasi-compact, hence **not** quasi-projective (`¬ IsQuasiProjective`), even though it is locally
of finite type over `Spec (.of k)`. -/
theorem not_isQuasiProjective_countableSpecCoprodToSpec (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ QuasiCompact (Scheme.countableSpecCoprodToSpec k) ∧
      ¬ IsQuasiProjective (Scheme.countableSpecCoprodToSpec k) := by
  have hnotQC : ¬ QuasiCompact (Scheme.countableSpecCoprodToSpec k) := by
    intro hQC
    have hcomp : CompactSpace (Scheme.countableSpecCoprod k) :=
      (quasiCompact_iff_compactSpace (Scheme.countableSpecCoprodToSpec k)).mp hQC
    let g : ℕ → Scheme.{u} := fun _ ↦ Spec (.of k)
    let U : ℕ → Set (Scheme.countableSpecCoprod k) := fun n ↦ Set.range (Sigma.ι g n)
    have hopen (n : ℕ) : IsOpen (U n) := (Sigma.ι g n).isOpenEmbedding.isOpen_range
    have hcov : (Set.univ : Set (Scheme.countableSpecCoprod k)) ⊆ ⋃ n : ℕ, U n := by
      intro x _
      obtain ⟨n, y, rfl⟩ := (sigmaOpenCover g).exists_eq x
      exact Set.mem_iUnion.mpr ⟨n, y, rfl⟩
    obtain ⟨s, hs⟩ := hcomp.isCompact_univ.elim_finite_subcover U hopen hcov
    let pt : Spec (.of k) := Classical.arbitrary _
    let m : ℕ := s.sup id + 1
    have hm_mem : Sigma.ι g m pt ∈ ⋃ n ∈ s, U n := hs (Set.mem_univ _)
    obtain ⟨n, hns, z, hz⟩ := Set.mem_iUnion₂.mp hm_mem
    have hmn : m = n := congrArg Sigma.fst ((sigmaι_eq_iff g n m z pt).mp hz).symm
    have hle : n ≤ s.sup id := Finset.le_sup (f := id) hns
    omega
  exact ⟨hnotQC, fun hQP ↦ hnotQC hQP.toQuasiCompact⟩

private lemma iterateHom_countableSpecShift_comp_ι (k : Type u) [CommRing k] (m n : ℕ) :
    Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) m ≫ (Scheme.countableSpecShift k).iterateHom n =
      Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) (m + n) := by
  induction n with
  | zero => rw [Scheme.Hom.iterateHom_zero, Category.comp_id, Nat.add_zero]
  | succ n ih =>
    rw [Scheme.Hom.iterateHom_succ, ← Category.assoc, ih, Scheme.sigma_ι_countableSpecShift,
      Nat.add_assoc]

private lemma not_isFiniteUnionArithProg_range_pow_two :
    ¬ IsFiniteUnionArithProg (Set.range fun k : ℕ ↦ 2 ^ k) := by
  rw [← lechZeroSet_eq_range_pow_two]
  exact not_isFiniteUnionArithProg_lechZeroSet

/-- **Necessity of quasi-compactness (`IsQuasiProjective`) in `bell_ghioca_tucker_etale_dml`**:
over any field `K` (in particular `K = ℂ`), `Scheme.countableSpecCoprod K` is locally of finite
type over `Spec (.of K)` and `Scheme.countableSpecShift K` is an open immersion (hence `Etale`),
yet `Scheme.countableSpecShift K` fails `HasDMLProperty K` along the closed subset
`⋃ r : ℕ, Set.range (Sigma.ι _ (2 ^ r))`. -/
theorem not_hasDMLProperty_countableSpecShift (K : Type u) [Field K] :
    Etale (Scheme.countableSpecShift K) ∧
      LocallyOfFiniteType (Scheme.countableSpecCoprod K ↘ Spec (.of K)) ∧
      ¬ (Scheme.countableSpecShift K).HasDMLProperty K := by
  refine ⟨inferInstance, Scheme.instLocallyOfFiniteTypeCountableSpecCoprodToSpec K, ?_⟩
  rw [Scheme.Hom.hasDMLProperty_iff_isClosed K]
  intro hDML
  let g : ℕ → Scheme.{u} := fun _ ↦ Spec (.of K)
  let cK : Spec (.of K) := IsLocalRing.closedPoint K
  let x₀ : (Scheme.countableSpecCoprod K ↘ Spec (.of K)).RationalPoint K :=
    Scheme.Hom.RationalPoint.mk (Sigma.ι g 0) <| by
      change Sigma.ι g 0 ≫ Scheme.countableSpecCoprodToSpec K =
        Spec.map (CommRingCat.ofHom (algebraMap K K))
      rw [Scheme.sigma_ι_countableSpecCoprodToSpec, Algebra.algebraMap_self, CommRingCat.ofHom_id,
        Spec.map_id]
  let Z : Set (Scheme.countableSpecCoprod K) := ⋃ r : ℕ, Set.range (Sigma.ι g (2 ^ r))
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨n₀, z, rfl⟩ := (sigmaOpenCover g).exists_eq y
    let n : ℕ := n₀
    change (Sigma.ι g n) z ∉ Z at hy
    refine ⟨Set.range (Sigma.ι g n), ?_, (Sigma.ι g n).isOpenEmbedding.isOpen_range, ⟨z, rfl⟩⟩
    rintro _ ⟨w, rfl⟩ hmem
    obtain ⟨r, u, hu⟩ := Set.mem_iUnion.mp hmem
    have hnr : 2 ^ r = n := congrArg Sigma.fst ((sigmaι_eq_iff g (2 ^ r) n u w).mp hu)
    apply hy
    exact Set.mem_iUnion.mpr ⟨r, z, hnr ▸ rfl⟩
  have hret : {n : ℕ | (Scheme.countableSpecShift K).iterateHom n (x₀.hom cK) ∈ Z} =
      Set.range fun r : ℕ ↦ 2 ^ r := by
    ext n
    simp only [Set.mem_ofPred_eq, x₀, Scheme.Hom.RationalPoint.mk_hom, Z, Set.mem_iUnion,
      Set.mem_range]
    have happ : (Scheme.countableSpecShift K).iterateHom n ((Sigma.ι g 0) cK) =
        (Sigma.ι g n) cK := by
      rw [← Scheme.Hom.comp_apply, iterateHom_countableSpecShift_comp_ι, Nat.zero_add]
    rw [happ]
    constructor
    · rintro ⟨r, u, hu⟩
      exact ⟨r, congrArg Sigma.fst ((sigmaι_eq_iff g (2 ^ r) n u cK).mp hu)⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, cK, rfl⟩
  have hfin := hDML x₀ Z hZ_closed
  rw [hret] at hfin
  exact not_isFiniteUnionArithProg_range_pow_two hfin

/-- Lech's diagonal morphism `lechDiagEnd` on `𝔸³_{𝔽₂(T)}` is an isomorphism of schemes. -/
theorem isIso_lechDiagEnd : IsIso lechDiagEnd := by
  have hT0 : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
  have hT1 : (RatFunc.X + 1 : RatFunc (ZMod 2)) ≠ 0 := by
    intro h
    have hinj := IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
    have hp : (Polynomial.X + 1 : Polynomial (ZMod 2)) = 0 := hinj (by simpa using h)
    have hc := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 1) hp
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one,
      ite_eq_right one_ne_zero, ite_eq_left rfl, add_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  let invAlg : MvPolynomial (Fin 3) (RatFunc (ZMod 2)) →ₐ[RatFunc (ZMod 2)]
      MvPolynomial (Fin 3) (RatFunc (ZMod 2)) :=
    MvPolynomial.aeval
      ![MvPolynomial.C (RatFunc.X + 1)⁻¹ * MvPolynomial.X 0,
        MvPolynomial.C (RatFunc.X)⁻¹ * MvPolynomial.X 1,
        MvPolynomial.X 2]
  have hinvC (r) : invAlg (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.aeval_C _ r
  have hlechC (r) : lechAlgEnd (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.aeval_C _ r
  have hinvX0 : invAlg (MvPolynomial.X 0) = MvPolynomial.C (RatFunc.X + 1)⁻¹ * MvPolynomial.X 0 :=
    MvPolynomial.aeval_X _ 0
  have hinvX1 : invAlg (MvPolynomial.X 1) = MvPolynomial.C RatFunc.X⁻¹ * MvPolynomial.X 1 :=
    MvPolynomial.aeval_X _ 1
  have hinvX2 : invAlg (MvPolynomial.X 2) = MvPolynomial.X 2 := MvPolynomial.aeval_X _ 2
  have hlechX0 : lechAlgEnd (MvPolynomial.X 0) =
      MvPolynomial.C (RatFunc.X + 1) * MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
  have hlechX1 : lechAlgEnd (MvPolynomial.X 1) = MvPolynomial.C RatFunc.X * MvPolynomial.X 1 :=
    MvPolynomial.aeval_X _ 1
  have hlechX2 : lechAlgEnd (MvPolynomial.X 2) = MvPolynomial.X 2 := MvPolynomial.aeval_X _ 2
  have hcomp₁ : lechAlgEnd.toRingHom.comp invAlg.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change lechAlgEnd (invAlg (MvPolynomial.C r)) = MvPolynomial.C r
      rw [hinvC, hlechC]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      fin_cases i
      · change lechAlgEnd (invAlg (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [hinvX0, map_mul, hlechC, hlechX0, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hT1,
          map_one, one_mul]
      · change lechAlgEnd (invAlg (MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [hinvX1, map_mul, hlechC, hlechX1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hT0,
          map_one, one_mul]
      · change lechAlgEnd (invAlg (MvPolynomial.X 2)) = MvPolynomial.X 2
        rw [hinvX2, hlechX2]
  have hcomp₂ : invAlg.toRingHom.comp lechAlgEnd.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change invAlg (lechAlgEnd (MvPolynomial.C r)) = MvPolynomial.C r
      rw [hlechC, hinvC]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      fin_cases i
      · change invAlg (lechAlgEnd (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [hlechX0, map_mul, hinvC, hinvX0, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hT1,
          map_one, one_mul]
      · change invAlg (lechAlgEnd (MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [hlechX1, map_mul, hinvC, hinvX1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hT0,
          map_one, one_mul]
      · change invAlg (lechAlgEnd (MvPolynomial.X 2)) = MvPolynomial.X 2
        rw [hlechX2, hinvX2]
  refine ⟨Spec.map (CommRingCat.ofHom invAlg.toRingHom), ?_, ?_⟩
  · rw [lechDiagEnd_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp₁,
      CommRingCat.ofHom_id, Spec.map_id]
  · rw [lechDiagEnd_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp₂,
      CommRingCat.ofHom_id, Spec.map_id]

/-- Lech's diagonal morphism `lechDiagEnd` on `𝔸³_{𝔽₂(T)}` is étale. -/
instance etale_lechDiagEnd : Etale lechDiagEnd := by
  have : IsIso lechDiagEnd := isIso_lechDiagEnd
  infer_instance

/-- **Necessity of characteristic zero even for étale automorphisms**: in positive characteristic
`p = 2`, there exist a field `K` (`CharP K 2`), a `[Nontrivial]` quasi-projective `K`-variety `X`
(`[IsQuasiProjective (X ↘ Spec (.of K))]`), and an **étale** `K`-automorphism `f : X ⟶ X` failing
`f.HasDMLProperty K` (`bell_ghioca_tucker_etale_dml` fails without characteristic zero). -/
theorem exists_etale_charP_not_hasDMLProperty :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (X : Scheme.{0}) (_ : X.Over (Spec (.of K)))
      (_ : Nontrivial X) (_ : X.IsQuasiProjectiveVarietyOver K)
      (_ : IsQuasiProjective (X ↘ Spec (.of K))) (f : X ⟶ X) (_ : f.IsOver (Spec (.of K)))
      (_ : IsIso f) (_ : Etale f), ¬ f.HasDMLProperty K := by
  let K := RatFunc (ZMod 2)
  let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 3) K))
  have hNontriv : Nontrivial X := by
    let p₀ : MvPolynomial (Fin 3) K →+* K := (MvPolynomial.aeval (0 : Fin 3 → K)).toRingHom
    let p₁ : MvPolynomial (Fin 3) K →+* K := (MvPolynomial.aeval (1 : Fin 3 → K)).toRingHom
    have hc : (IsLocalRing.closedPoint K).asIdeal = ⊥ :=
      eq_bot_iff.mpr fun a ha ↦ by_contra fun ha0 ↦
        (IsLocalRing.closedPoint K).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          (mul_inv_cancel₀ ha0 ▸ (IsLocalRing.closedPoint K).asIdeal.mul_mem_right a⁻¹ ha))
    refine ⟨⟨PrimeSpectrum.comap p₀ (IsLocalRing.closedPoint K),
      PrimeSpectrum.comap p₁ (IsLocalRing.closedPoint K), fun h ↦ ?_⟩⟩
    have hmem : MvPolynomial.X 0 ∈ (PrimeSpectrum.comap p₀ (IsLocalRing.closedPoint K)).asIdeal :=
      by rw [PrimeSpectrum.comap_asIdeal, hc, Ideal.mem_comap, Ideal.mem_bot]; simp [p₀]
    rw [h, PrimeSpectrum.comap_asIdeal, hc, Ideal.mem_comap, Ideal.mem_bot] at hmem
    simp [p₁] at hmem
  exact ⟨K, inferInstance,
    charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial (ZMod 2)) K) 2,
    X, inferInstance, hNontriv, inferInstance, inferInstance, lechDiagEnd, inferInstance,
    isIso_lechDiagEnd, etale_lechDiagEnd, not_hasDMLProperty_lechDiagEnd⟩

end SharpnessCounterexamples

end AlgebraicGeometry

end
