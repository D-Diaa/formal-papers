module

public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Basic
public import PaperLib.RingTheory.Noetherian.Hopfian
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Rigidity

/-!
# Sharpness Witnesses for Closed-Immersion Rigidity and Endomorphisms of the Affine Line

Counterexamples witnessing the sharpness of Noetherian and Vasconcelos closed-immersion rigidity,
together with the explicit endomorphism monoid and automorphism computations on the relative affine
line $\mathbb{A}^1_k = \mathrm{Spec}(k[X])$:

* Binary coproduct injections `coprod.inl` and `coprod.inr` in `Scheme.{u}` are closed immersions.
* The countable coproduct `∐ (_ : ℕ), Spec (.of k)` (`Scheme.countableSpecCoprod`) and its
  unilateral shift `Scheme.countableSpecShift` show that both quasi-compactness (in Noetherian
  rigidity) and affineness (in Vasconcelos rigidity) are essential.
* The polynomial shift on `Spec (.of (MvPolynomial ℕ k))` (`Scheme.mvPolynomialShiftLeftHom`) shows
  that `LocallyOfFiniteType` is essential, and `Scheme.affineLine_mvPolynomial_nat_int_separation`
  separates relative closed-immersion rigidity from both `IsNoetherian` and absolute
  `IsClosedImmersionRigid`.
* `Scheme.affineLineEndEquivPolynomial` identifies `End (𝔸¹_k / k)` with `k[X]` under polynomial
  composition, with affine-linear automorphisms (`Scheme.affineLineLinearAut`), the finite
  surjective non-isomorphism squaring map (`Scheme.affineLineSquareHom`), and the positive
  `[Nontrivial]` closed-immersion rigidity witness on $\mathbb{A}^1_k$ over any field `k`
  (`Scheme.isClosedImmersionRigid_and_nontrivial_affineLine`).

## Main declarations

* `AlgebraicGeometry.instIsClosedImmersionCoprodInl` and
  `AlgebraicGeometry.instIsClosedImmersionCoprodInr`.
* `AlgebraicGeometry.Scheme.countableSpecCoprod`,
  `AlgebraicGeometry.Scheme.countableSpecCoprodToSpec`,
  `AlgebraicGeometry.Scheme.countableSpecShift`, `AlgebraicGeometry.Scheme.countableSpecSplitIso`,
  `AlgebraicGeometry.Scheme.not_isClosedImmersionRigid_countableSpecCoprod`, and
  `AlgebraicGeometry.Scheme.not_isRelClosedImmersionRigid_countableSpecCoprodToSpec`.
* `AlgebraicGeometry.Scheme.mvPolynomialShiftLeftHom`,
  `AlgebraicGeometry.Scheme.not_isRelClosedImmersionRigid_mvPolynomial_nat`,
  `AlgebraicGeometry.Scheme.not_isClosedImmersionRigid_mvPolynomial_nat`, and
  `AlgebraicGeometry.Scheme.affineLine_mvPolynomial_nat_int_separation`.
* `AlgebraicGeometry.Scheme.affineLineEndEquivPolynomial`,
  `AlgebraicGeometry.Scheme.affineLineEndEquivPolynomial_mul`,
  `AlgebraicGeometry.Scheme.affineLineLinearAut`, `AlgebraicGeometry.Scheme.affineLineSquareEnd`,
  `AlgebraicGeometry.Scheme.affineLineSquareHom`,
  `AlgebraicGeometry.Scheme.isFinite_affineLineSquareHom`,
  `AlgebraicGeometry.Scheme.surjective_affineLineSquareHom`,
  `AlgebraicGeometry.Scheme.not_isIso_affineLineSquareHom`, and
  `AlgebraicGeometry.Scheme.isClosedImmersionRigid_and_nontrivial_affineLine`.
-/

@[expose] public section
open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
universe u
noncomputable section

namespace AlgebraicGeometry
/-- In `Scheme.{u}`, the left coproduct injection `coprod.inl : X ⟶ X ⨿ Y` is a closed immersion. -/
instance instIsClosedImmersionCoprodInl (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Y) := by
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [(isCompl_range_inl_inr X Y).eq_compl]
  exact (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl

/-- In `Scheme.{u}`, the right coproduct injection `coprod.inr : Y ⟶ X ⨿ Y` is a closed immersion.
-/
instance instIsClosedImmersionCoprodInr (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inr : Y ⟶ X ⨿ Y) := by
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [(isCompl_range_inl_inr X Y).symm.eq_compl]
  exact (coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl

namespace Scheme
section CountableCoprodWitness
variable (k : Type u) [CommRing k]
/-- The countable coproduct `∐ (_ : ℕ), Spec (.of k)` in `Scheme.{u}`. -/
abbrev countableSpecCoprod : Scheme.{u} := ∐ fun _ : ℕ ↦ Spec (.of k)

/-- Explicit unfolding equation for `Scheme.countableSpecCoprod`. -/
theorem countableSpecCoprod_def : countableSpecCoprod k = ∐ fun _ : ℕ ↦ Spec (.of k) := rfl

/-- Canonical `Spec (.of k)`-scheme projection `countableSpecCoprod k ⟶ Spec (.of k)` folding every
summand identically to `Spec (.of k)`. -/
def countableSpecCoprodToSpec : countableSpecCoprod k ⟶ Spec (.of k) :=
  Sigma.desc fun _ : ℕ ↦ 𝟙 (Spec (.of k))

/-- Explicit unfolding equation for `Scheme.countableSpecCoprodToSpec`. -/
theorem countableSpecCoprodToSpec_def :
    countableSpecCoprodToSpec k = Sigma.desc fun _ : ℕ ↦ 𝟙 (Spec (.of k)) := rfl

/-- Precomposing `countableSpecCoprodToSpec k` with the `n`-th summand inclusion gives
`𝟙 (Spec (.of k))`. -/
@[simp, grind =] theorem sigma_ι_countableSpecCoprodToSpec (n : ℕ) :
    Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) n ≫ countableSpecCoprodToSpec k = 𝟙 (Spec (.of k)) :=
  Sigma.ι_comp_desc _ n

/-- When `k` is nontrivial, `countableSpecCoprod k` has at least two distinct points. -/
scoped instance instNontrivialCountableSpecCoprod [Nontrivial k] :
    Nontrivial ↥(countableSpecCoprod k) := by
  let g : ℕ → Scheme.{u} := fun _ ↦ Spec (.of k)
  let pt : Spec (.of k) := Classical.arbitrary _
  refine ⟨Sigma.ι g 0 pt, Sigma.ι g 1 pt, fun h ↦ ?_⟩
  exact Nat.zero_ne_one (congrArg Sigma.fst ((sigmaι_eq_iff g 0 1 pt pt).mp h))

/-- When `k` is a Noetherian ring, `countableSpecCoprod k` is locally Noetherian. -/
scoped instance instIsLocallyNoetherianCountableSpecCoprod [IsNoetherianRing k] :
    IsLocallyNoetherian (countableSpecCoprod k) := by
  rw [isLocallyNoetherian_iff_openCover (sigmaOpenCover (fun _ : ℕ ↦ Spec (.of k)))]
  intro _; change IsLocallyNoetherian (Spec (.of k)); infer_instance

/-- `countableSpecCoprodToSpec k` is locally of finite type for every commutative ring `k`. -/
instance instLocallyOfFiniteTypeCountableSpecCoprodToSpec :
    LocallyOfFiniteType (countableSpecCoprodToSpec k) := by
  have : ∀ i : (sigmaOpenCover (fun _ : ℕ ↦ Spec (.of k))).I₀,
      IsAffine ((sigmaOpenCover (fun _ : ℕ ↦ Spec (.of k))).X i) :=
    fun _ ↦ inferInstanceAs (IsAffine (Spec (.of k)))
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType)
    (sigmaOpenCover (fun _ : ℕ ↦ Spec (.of k))) fun n ↦ ?_
  let m : ℕ := n
  change RingHom.FiniteType
    (Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) m ≫ countableSpecCoprodToSpec k).appTop.hom
  rw [sigma_ι_countableSpecCoprodToSpec, Scheme.Hom.id_appTop]
  exact RingHom.FiniteType.id _

/-- The unilateral successor shift `n ↦ n + 1` on `countableSpecCoprod k`, sending the `n`-th
copy of `Spec (.of k)` identically onto the `(n + 1)`-st copy. -/
def countableSpecShift : countableSpecCoprod k ⟶ countableSpecCoprod k :=
  Sigma.desc fun n : ℕ ↦ Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) (n + 1)

/-- Explicit unfolding equation for `Scheme.countableSpecShift`. -/
theorem countableSpecShift_def :
    countableSpecShift k = Sigma.desc fun n : ℕ ↦ Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) (n + 1) := rfl

/-- Precomposing `countableSpecShift k` with the `n`-th summand inclusion gives the `(n + 1)`-st
summand inclusion. -/
@[simp, grind =] theorem sigma_ι_countableSpecShift (n : ℕ) :
    Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) n ≫ countableSpecShift k =
      Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) (n + 1) :=
  Sigma.ι_comp_desc _ n

/-- `countableSpecShift k` is a morphism over `Spec (.of k)`. -/
@[simp, grind =] theorem countableSpecShift_comp_toSpec :
    countableSpecShift k ≫ countableSpecCoprodToSpec k = countableSpecCoprodToSpec k := by
  refine Sigma.hom_ext _ _ fun n ↦ ?_
  rw [← Category.assoc, sigma_ι_countableSpecShift, sigma_ι_countableSpecCoprodToSpec,
    sigma_ι_countableSpecCoprodToSpec]

/-- Canonical binary coproduct splitting
`countableSpecCoprod k ≅ Spec (.of k) ⨿ countableSpecCoprod k` separating the `0`-th summand from
the positive summands. -/
def countableSpecSplitIso :
    countableSpecCoprod k ≅ Spec (.of k) ⨿ countableSpecCoprod k where
  hom := Sigma.desc fun n : ℕ ↦
    match n with
    | 0 => coprod.inl
    | m + 1 => Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) m ≫ coprod.inr
  inv := coprod.desc (Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) 0) (countableSpecShift k)
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun n ↦ ?_
    cases n with
    | zero => rw [Sigma.ι_comp_desc_assoc, coprod.inl_desc, Category.comp_id]
    | succ m =>
      rw [Sigma.ι_comp_desc_assoc, Category.assoc, coprod.inr_desc, countableSpecShift_def,
        Sigma.ι_comp_desc, Category.comp_id]
  inv_hom_id := by
    ext1
    · rw [coprod.inl_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
    · refine Sigma.hom_ext _ _ fun m ↦ ?_
      rw [coprod.inr_desc_assoc, countableSpecShift_def, Sigma.ι_comp_desc_assoc,
        Sigma.ι_comp_desc, Category.comp_id]

/-- Under `countableSpecSplitIso k`, `countableSpecShift k` corresponds to `coprod.inr`. -/
@[simp, grind =] theorem countableSpecShift_comp_splitIso :
    countableSpecShift k ≫ (countableSpecSplitIso k).hom = coprod.inr := by
  refine Sigma.hom_ext _ _ fun n ↦ ?_
  rw [countableSpecShift_def, countableSpecSplitIso, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]

/-- `countableSpecShift k` is an open immersion of schemes. -/
instance isOpenImmersion_countableSpecShift : IsOpenImmersion (countableSpecShift k) := by
  have h : countableSpecShift k = coprod.inr ≫ (countableSpecSplitIso k).inv := by
    rw [← countableSpecShift_comp_splitIso k, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]; infer_instance

/-- `countableSpecShift k` is a closed immersion of schemes. -/
instance isClosedImmersion_countableSpecShift : IsClosedImmersion (countableSpecShift k) := by
  have h : countableSpecShift k = coprod.inr ≫ (countableSpecSplitIso k).inv := by
    rw [← countableSpecShift_comp_splitIso k, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]; infer_instance

/-- Over any nontrivial commutative ring `k`, `countableSpecShift k` is not surjective on points. -/
theorem not_surjective_countableSpecShift [Nontrivial k] :
    ¬ Function.Surjective (countableSpecShift k) := by
  intro hsurj
  let pt : Spec (.of k) := Classical.arbitrary _
  obtain ⟨z, hz⟩ := hsurj (Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) 0 pt)
  have hz' := congrArg (countableSpecSplitIso k).hom hz
  rw [← Scheme.Hom.comp_apply, countableSpecShift_comp_splitIso] at hz'
  have h0 : (countableSpecSplitIso k).hom (Sigma.ι (fun _ : ℕ ↦ Spec (.of k)) 0 pt) =
      (coprod.inl : Spec (.of k) ⟶ Spec (.of k) ⨿ countableSpecCoprod k) pt := by
    rw [← Scheme.Hom.comp_apply, countableSpecSplitIso, Sigma.ι_comp_desc]
  rw [h0] at hz'
  exact inr_ne_inl _ _ pt z hz'

/-- Over any nontrivial commutative ring `k`, `countableSpecShift k` is not an isomorphism. -/
theorem not_isIso_countableSpecShift [Nontrivial k] : ¬ IsIso (countableSpecShift k) :=
  fun _ ↦ not_surjective_countableSpecShift k (countableSpecShift k).homeomorph.surjective

/-- Over any nontrivial commutative ring `k`, `countableSpecCoprod k` fails closed-immersion
rigidity (`¬ IsClosedImmersionRigid (countableSpecCoprod k)`), even when `k` is Noetherian. -/
theorem not_isClosedImmersionRigid_countableSpecCoprod [Nontrivial k] :
    ¬ IsClosedImmersionRigid (countableSpecCoprod k) :=
  fun h ↦ not_isIso_countableSpecShift k (h.isIso_of_isClosedImmersion (countableSpecShift k))

/-- Over any nontrivial commutative ring `k`, `countableSpecCoprodToSpec k` fails relative
closed-immersion rigidity, showing the necessity of affineness in Vasconcelos's theorem. -/
theorem not_isRelClosedImmersionRigid_countableSpecCoprodToSpec [Nontrivial k] :
    ¬ (countableSpecCoprodToSpec k).IsRelClosedImmersionRigid :=
  fun h ↦ not_isIso_countableSpecShift k
    (h.isIso_of_isClosedImmersion (countableSpecShift k) (countableSpecShift_comp_toSpec k))
end CountableCoprodWitness

section MvPolynomialShiftWitness
variable (k : Type u) [CommRing k]
/-- The affine `Spec (.of k)`-endomorphism of `Spec (.of (MvPolynomial ℕ k))` induced by
`PaperLib.MvPolynomial.shiftLeftAlgHom k` (`X 0 ↦ 0`, `X (n + 1) ↦ X n`). -/
def mvPolynomialShiftLeftHom :
    Spec (.of (MvPolynomial ℕ k)) ⟶ Spec (.of (MvPolynomial ℕ k)) :=
  Spec.map (CommRingCat.ofHom (PaperLib.MvPolynomial.shiftLeftAlgHom k).toRingHom)

/-- Explicit unfolding equation for `Scheme.mvPolynomialShiftLeftHom`. -/
theorem mvPolynomialShiftLeftHom_def :
    mvPolynomialShiftLeftHom k =
      Spec.map (CommRingCat.ofHom (PaperLib.MvPolynomial.shiftLeftAlgHom k).toRingHom) := rfl

/-- `mvPolynomialShiftLeftHom k` commutes with the canonical structure morphism to `Spec (.of k)`.
-/
@[simp, grind =] theorem mvPolynomialShiftLeftHom_over :
    mvPolynomialShiftLeftHom k ≫ (Spec (.of (MvPolynomial ℕ k)) ↘ Spec (.of k)) =
      Spec (.of (MvPolynomial ℕ k)) ↘ Spec (.of k) := by
  rw [mvPolynomialShiftLeftHom_def, specOverSpec_over, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext
    (RingHom.ext fun c ↦ (PaperLib.MvPolynomial.shiftLeftAlgHom k).commutes c)

/-- `mvPolynomialShiftLeftHom k` is a closed immersion of affine schemes. -/
instance isClosedImmersion_mvPolynomialShiftLeftHom :
    IsClosedImmersion (mvPolynomialShiftLeftHom k) :=
  IsClosedImmersion.spec_of_surjective _ (PaperLib.MvPolynomial.shiftLeftAlgHom_surjective k)

/-- Over any nontrivial commutative ring `k`, `mvPolynomialShiftLeftHom k` is not surjective on
points of `Spec (.of (MvPolynomial ℕ k))`. -/
theorem not_surjective_mvPolynomialShiftLeftHom [Nontrivial k] :
    ¬ Function.Surjective (mvPolynomialShiftLeftHom k) := by
  intro hsurj
  obtain ⟨m, hm⟩ := Ideal.exists_maximal k
  have : m.IsPrime := hm.isPrime
  let ev1 : MvPolynomial ℕ k →+* k := MvPolynomial.eval fun _ ↦ 1
  let p : Spec (.of (MvPolynomial ℕ k)) := ⟨Ideal.comap ev1 m, Ideal.comap_isPrime ev1 m⟩
  obtain ⟨q, hq⟩ := hsurj p
  have hX0 : MvPolynomial.X 0 ∈ p.asIdeal := by
    rw [congrArg PrimeSpectrum.asIdeal (hq.symm.trans (Spec.map_apply _ q))]
    change (PaperLib.MvPolynomial.shiftLeftAlgHom k) (MvPolynomial.X 0) ∈ q.asIdeal
    rw [PaperLib.MvPolynomial.shiftLeftAlgHom_X_zero]; exact q.asIdeal.zero_mem
  have h1 : (1 : k) ∈ m := by simpa [p, ev1] using hX0
  exact hm.ne_top (m.eq_top_iff_one.mpr h1)

/-- Over any nontrivial commutative ring `k`, `mvPolynomialShiftLeftHom k` is not an isomorphism. -/
theorem not_isIso_mvPolynomialShiftLeftHom [Nontrivial k] :
    ¬ IsIso (mvPolynomialShiftLeftHom k) :=
  fun _ ↦ not_surjective_mvPolynomialShiftLeftHom k
    (mvPolynomialShiftLeftHom k).homeomorph.surjective

/-- Over any nontrivial commutative ring `k`, `Spec (.of (MvPolynomial ℕ k))` fails relative
closed-immersion rigidity over `Spec (.of k)`, showing `LocallyOfFiniteType` is necessary in
Vasconcelos's theorem. -/
theorem not_isRelClosedImmersionRigid_mvPolynomial_nat [Nontrivial k] :
    ¬ (Spec (.of (MvPolynomial ℕ k)) ↘ Spec (.of k)).IsRelClosedImmersionRigid :=
  fun h ↦ not_isIso_mvPolynomialShiftLeftHom k
    (h.isIso_of_isClosedImmersion (mvPolynomialShiftLeftHom k) (mvPolynomialShiftLeftHom_over k))

/-- Over any nontrivial commutative ring `k`, `Spec (.of (MvPolynomial ℕ k))` is not
closed-immersion rigid. -/
theorem not_isClosedImmersionRigid_mvPolynomial_nat [Nontrivial k] :
    ¬ IsClosedImmersionRigid (Spec (.of (MvPolynomial ℕ k))) :=
  fun _ ↦ not_isRelClosedImmersionRigid_mvPolynomial_nat k inferInstance

/-- **Scheme-Theoretic Separation Witness** on the relative affine line
`𝔸¹_R = Spec (.of (Polynomial (MvPolynomial ℕ ℤ)))` over `R := MvPolynomial ℕ ℤ`:
`𝔸¹_R` has a nontrivial underlying topological space, is affine and locally of finite type over
`Spec (.of R)`, and is relatively closed-immersion rigid over `Spec (.of R)`, yet `𝔸¹_R` is neither
Noetherian nor absolutely closed-immersion rigid. -/
theorem affineLine_mvPolynomial_nat_int_separation :
    Nontrivial ↥(Spec (.of (Polynomial (MvPolynomial ℕ ℤ)))) ∧
      IsAffineHom (Spec (.of (Polynomial (MvPolynomial ℕ ℤ))) ↘
        Spec (.of (MvPolynomial ℕ ℤ))) ∧
      LocallyOfFiniteType (Spec (.of (Polynomial (MvPolynomial ℕ ℤ))) ↘
        Spec (.of (MvPolynomial ℕ ℤ))) ∧
      (Spec (.of (Polynomial (MvPolynomial ℕ ℤ))) ↘
        Spec (.of (MvPolynomial ℕ ℤ))).IsRelClosedImmersionRigid ∧
      ¬ IsNoetherian (Spec (.of (Polynomial (MvPolynomial ℕ ℤ)))) ∧
      ¬ IsClosedImmersionRigid (Spec (.of (Polynomial (MvPolynomial ℕ ℤ)))) := by
  let R := MvPolynomial ℕ ℤ
  let A := Polynomial R
  have hNontriv : Nontrivial ↥(Spec (.of A)) := by
    let φ₀ : A →+* ℚ :=
      (algebraMap ℤ ℚ).comp
        ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom (MvPolynomial.eval 0)))
    let φ₁ : A →+* ℚ :=
      (algebraMap ℤ ℚ).comp
        ((Polynomial.evalRingHom 1).comp (Polynomial.mapRingHom (MvPolynomial.eval 0)))
    refine ⟨⟨RingHom.ker φ₀, RingHom.ker_isPrime φ₀⟩,
      ⟨RingHom.ker φ₁, RingHom.ker_isPrime φ₁⟩, fun h ↦ ?_⟩
    have hX : Polynomial.X ∈ RingHom.ker φ₀ := by
      change (algebraMap ℤ ℚ)
        (Polynomial.eval 0 ((Polynomial.mapRingHom (MvPolynomial.eval 0)) Polynomial.X)) = 0
      rw [Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.eval_X, map_zero]
    have hX' : Polynomial.X ∈ RingHom.ker φ₁ :=
      (congrArg (fun p : Spec (.of A) ↦ Polynomial.X ∈ p.asIdeal) h).mp hX
    have h10 : (1 : ℚ) = 0 := by
      change (algebraMap ℤ ℚ)
        (Polynomial.eval 1 ((Polynomial.mapRingHom (MvPolynomial.eval 0)) Polynomial.X)) = 0 at hX'
      rwa [Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.eval_X, map_one] at hX'
    exact one_ne_zero h10
  have hLFT : LocallyOfFiniteType (Spec (.of A) ↘ Spec (.of R)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hNotNoeth : ¬ IsNoetherian (Spec (.of A)) := fun hN ↦
    PaperLib.MvPolynomial.not_isNoetherianRing_polynomial_nat ℤ
      (isLocallyNoetherian_Spec.mp hN.toIsLocallyNoetherian)
  have hNotRigid : ¬ IsClosedImmersionRigid (Spec (.of A)) := by
    rw [isClosedImmersionRigid_iff_isHopfian]; intro _
    exact PaperLib.MvPolynomial.not_ring_isHopfian_polynomial_nat ℤ
      (PaperLib.Ring.IsHopfian.of_ringEquiv (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv)
  exact ⟨hNontriv, inferInstance, hLFT, inferInstance, hNotNoeth, hNotRigid⟩
end MvPolynomialShiftWitness

section AffineLineEndomorphisms
section
variable (k : Type u) [CommRing k]
/-- Canonical bijection `End ((Spec (.of (Polynomial k))).asOver (Spec (.of k))) ≃ Polynomial k`
identifying `Spec (.of k)`-endomorphisms of `𝔸¹_k = Spec (.of (Polynomial k))` with univariate
polynomials `p ∈ k[X]` via pullback of the coordinate `Polynomial.X`. -/
def affineLineEndEquivPolynomial :
    End ((Spec (.of (Polynomial k))).asOver (Spec (.of k))) ≃ Polynomial k where
  toFun f :=
    TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom
      ⟨(f.asHom.left : Spec (.of (Polynomial k)) ⟶ Spec (.of (Polynomial k))), ⟨f.asHom.w⟩⟩
      Polynomial.X
  invFun p := End.of <| Over.homMk
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval p : Polynomial k →ₐ[k] Polynomial k).toRingHom))
    (by
      change Spec.map (CommRingCat.ofHom
        (Polynomial.aeval p : Polynomial k →ₐ[k] Polynomial k).toRingHom) ≫
        (Spec (.of (Polynomial k)) ↘ Spec (.of k)) = Spec (.of (Polynomial k)) ↘ Spec (.of k)
      rw [specOverSpec_over, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun c ↦ (Polynomial.aeval p).commutes c))
  left_inv f := by
    ext1; apply Over.OverMorphism.ext
    let f' : {g : Spec (.of (Polynomial k)) ⟶ Spec (.of (Polynomial k)) //
        g.IsOver (Spec (.of k))} :=
      ⟨(f.asHom.left : Spec (.of (Polynomial k)) ⟶ Spec (.of (Polynomial k))), ⟨f.asHom.w⟩⟩
    have haeval : (Polynomial.aeval
        (TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom f' Polynomial.X) :
        Polynomial k →ₐ[k] Polynomial k) =
        TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom f' := by ext; simp
    change Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom f' Polynomial.X) :
        Polynomial k →ₐ[k] Polynomial k).toRingHom) = f'.1
    rw [haeval]
    exact TauCeti.AlgebraicGeometry.spec_map_specOverHomEquivAlgHom f'
  right_inv p := by
    let φ : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval p
    let s : {g : Spec (.of (Polynomial k)) ⟶ Spec (.of (Polynomial k)) //
        g.IsOver (Spec (.of k))} :=
      ⟨Spec.map (CommRingCat.ofHom φ.toRingHom),
        ⟨by
          rw [specOverSpec_over, ← Spec.map_comp]; congr 1
          exact CommRingCat.hom_ext (RingHom.ext fun c ↦ φ.commutes c)⟩⟩
    have hs : s = TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.symm φ :=
      Subtype.ext (TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply φ).symm
    change TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom s Polynomial.X = p
    rw [hs, Equiv.apply_symm_apply]; simp [φ]

/-- Underlying scheme morphism of `(affineLineEndEquivPolynomial k).symm p`. -/
@[simp, grind =] theorem affineLineEndEquivPolynomial_symm_apply_left (p : Polynomial k) :
    (((affineLineEndEquivPolynomial k).symm p).asHom.left :
      Spec (.of (Polynomial k)) ⟶ Spec (.of (Polynomial k))) =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval p : Polynomial k →ₐ[k] Polynomial k).toRingHom) := rfl

/-- Under `affineLineEndEquivPolynomial k`, the identity endomorphism `1` corresponds to
`Polynomial.X`. -/
@[simp, grind =] theorem affineLineEndEquivPolynomial_one :
    affineLineEndEquivPolynomial k 1 = Polynomial.X := by
  apply (affineLineEndEquivPolynomial k).symm.injective
  rw [Equiv.symm_apply_apply]
  refine End.ext (Over.OverMorphism.ext ?_)
  change (𝟙 _ : Spec (.of (Polynomial k)) ⟶ Spec (.of (Polynomial k))) =
    Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (Polynomial.X : Polynomial k) :
        Polynomial k →ₐ[k] Polynomial k).toRingHom)
  have hid : (Polynomial.aeval (Polynomial.X : Polynomial k) :
      Polynomial k →ₐ[k] Polynomial k) = AlgHom.id k (Polynomial k) := by ext; simp
  rw [hid]; exact (Spec.map_id _).symm

/-- Under `affineLineEndEquivPolynomial k`, multiplication `f * g` in
`End ((Spec (.of (Polynomial k))).asOver (Spec (.of k)))` corresponds to polynomial substitution
`(affineLineEndEquivPolynomial k f).comp (affineLineEndEquivPolynomial k g)`. -/
theorem affineLineEndEquivPolynomial_mul
    (f g : End ((Spec (.of (Polynomial k))).asOver (Spec (.of k)))) :
    affineLineEndEquivPolynomial k (f * g) =
      (affineLineEndEquivPolynomial k f).comp (affineLineEndEquivPolynomial k g) := by
  obtain ⟨p, rfl⟩ := (affineLineEndEquivPolynomial k).symm.surjective f
  obtain ⟨q, rfl⟩ := (affineLineEndEquivPolynomial k).symm.surjective g
  simp only [Equiv.apply_symm_apply]
  have hmul : (affineLineEndEquivPolynomial k).symm p *
      (affineLineEndEquivPolynomial k).symm q =
      (affineLineEndEquivPolynomial k).symm (p.comp q) := by
    refine End.ext (Over.OverMorphism.ext ?_)
    change Spec.map (CommRingCat.ofHom
        (Polynomial.aeval q : Polynomial k →ₐ[k] Polynomial k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval p : Polynomial k →ₐ[k] Polynomial k).toRingHom) =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (p.comp q) : Polynomial k →ₐ[k] Polynomial k).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    have halg : (Polynomial.aeval q : Polynomial k →ₐ[k] Polynomial k).comp (Polynomial.aeval p) =
        Polynomial.aeval (p.comp q) := by
      ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X]
      rw [Polynomial.aeval_def, Polynomial.algebraMap_eq, ← Polynomial.comp]
    exact congr($halg r)
  rw [hmul, Equiv.apply_symm_apply]

/-- The affine-linear automorphism `T ↦ a • T + C b` (`a : kˣ`, `b : k`) of
`𝔸¹_k = Spec (.of (Polynomial k))` over `Spec (.of k)`. -/
def affineLineLinearAut (a : kˣ) (b : k) :
    Aut ((Spec (.of (Polynomial k))).asOver (Spec (.of k))) :=
  let e1 := (affineLineEndEquivPolynomial k).symm ((a : k) • Polynomial.X + Polynomial.C b)
  let e2 := (affineLineEndEquivPolynomial k).symm ((↑a⁻¹ : k) • (Polynomial.X - Polynomial.C b))
  Aut.of
    { hom := e1.asHom
      inv := e2.asHom
      hom_inv_id := by
        have h : e2 * e1 = 1 := by
          apply (affineLineEndEquivPolynomial k).injective
          rw [affineLineEndEquivPolynomial_mul, affineLineEndEquivPolynomial_one]
          dsimp [e1, e2]; simp only [Equiv.apply_symm_apply]
          rw [Polynomial.smul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
            add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]
        exact congrArg End.asHom h
      inv_hom_id := by
        have h : e1 * e2 = 1 := by
          apply (affineLineEndEquivPolynomial k).injective
          rw [affineLineEndEquivPolynomial_mul, affineLineEndEquivPolynomial_one]
          dsimp [e1, e2]; simp only [Equiv.apply_symm_apply]
          rw [Polynomial.add_comp, Polynomial.smul_comp, Polynomial.X_comp, Polynomial.C_comp,
            smul_smul, Units.mul_inv, one_smul, sub_add_cancel]
        exact congrArg End.asHom h }

/-- Under `affineLineEndEquivPolynomial k`, `affineLineLinearAut k a b` corresponds to
`(a : k) • Polynomial.X + Polynomial.C b`. -/
@[simp, grind =] theorem affineLineEndEquivPolynomial_affineLineLinearAut (a : kˣ) (b : k) :
    affineLineEndEquivPolynomial k (End.of (affineLineLinearAut k a b).asIso.hom) =
      (a : k) • Polynomial.X + Polynomial.C b :=
  (affineLineEndEquivPolynomial k).apply_symm_apply _

/-- The squaring `Spec (.of k)`-endomorphism `T ↦ T ^ 2` on `𝔸¹_k = Spec (.of (Polynomial k))`. -/
def affineLineSquareEnd :
    End ((Spec (.of (Polynomial k))).asOver (Spec (.of k))) :=
  (affineLineEndEquivPolynomial k).symm (Polynomial.X ^ 2)

/-- Underlying scheme endomorphism `Spec (.of (Polynomial k)) ⟶ Spec (.of (Polynomial k))` of
`affineLineSquareEnd k`. -/
def affineLineSquareHom : Spec (.of (Polynomial k)) ⟶ Spec (.of (Polynomial k)) :=
  (affineLineSquareEnd k).asHom.left

/-- Explicit `Spec.map` unfolding equation for `Scheme.affineLineSquareHom`. -/
theorem affineLineSquareHom_def :
    affineLineSquareHom k =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
          Polynomial k →ₐ[k] Polynomial k).toRingHom) := rfl

/-- Under `affineLineEndEquivPolynomial k`, `affineLineSquareEnd k` corresponds to
`Polynomial.X ^ 2`. -/
@[simp, grind =] theorem affineLineEndEquivPolynomial_affineLineSquareEnd :
    affineLineEndEquivPolynomial k (affineLineSquareEnd k) = Polynomial.X ^ 2 :=
  (affineLineEndEquivPolynomial k).apply_symm_apply _

private lemma isIntegral_aeval_X_sq :
    ((Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
      Polynomial k →ₐ[k] Polynomial k).toRingHom).IsIntegral := by
  let sqHom := (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
    Polynomial k →ₐ[k] Polynomial k).toRingHom
  have hX : RingHom.IsIntegralElem sqHom Polynomial.X := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C Polynomial.X,
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [sqHom, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  have hpow : ∀ n : ℕ, RingHom.IsIntegralElem sqHom (Polynomial.X ^ n) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]; simpa using RingHom.isIntegralElem_map sqHom (x := 1)
    | succ n ih => rw [pow_succ]; exact ih.mul _ hX
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add _ hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have ha : RingHom.IsIntegralElem sqHom (Polynomial.C a) := by
      have heq : Polynomial.C a = sqHom (Polynomial.C a) := by simp [sqHom]
      rw [heq]; exact RingHom.isIntegralElem_map _
    exact ha.mul _ (hpow n)

/-- For every commutative ring `k`, `affineLineSquareHom k` on `𝔸¹_k` is a finite morphism. -/
instance isFinite_affineLineSquareHom : IsFinite (affineLineSquareHom k) := by
  rw [affineLineSquareHom_def, IsFinite.SpecMap_iff]
  refine (isIntegral_aeval_X_sq k).to_finite ?_
  have hC : (((Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
      Polynomial k →ₐ[k] Polynomial k).toRingHom).comp Polynomial.C).FiniteType := by
    have heq : ((Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
        Polynomial k →ₐ[k] Polynomial k).toRingHom).comp Polynomial.C =
        algebraMap k (Polynomial k) := by ext c; simp
    rw [heq]; exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact RingHom.FiniteType.of_comp_finiteType hC

/-- Over an integral domain `k`, `affineLineSquareHom k` on `𝔸¹_k` is surjective on scheme points.
-/
theorem surjective_affineLineSquareHom [IsDomain k] :
    Function.Surjective (affineLineSquareHom k) := by
  rw [affineLineSquareHom_def]
  refine (isIntegral_aeval_X_sq k).comap_surjective ?_
  intro p q hpq
  rw [← sub_eq_zero] at hpq ⊢
  rw [← map_sub] at hpq
  by_contra hne
  have hd : ((Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
      Polynomial k →ₐ[k] Polynomial k) (p - q)).natDegree = (p - q).natDegree * 2 := by
    rw [Polynomial.aeval_def, Polynomial.algebraMap_eq, ← Polynomial.comp,
      Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  have hpq' : (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
      Polynomial k →ₐ[k] Polynomial k) (p - q) = 0 := hpq
  rw [hpq', Polynomial.natDegree_zero] at hd
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : (p - q).natDegree = 0)
  have hc0 : c ≠ 0 := fun h0 ↦ hne (by rw [← hc, h0, map_zero])
  rw [← hc, Polynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.C_eq_zero] at hpq'
  exact hc0 hpq'

/-- Over any nontrivial commutative ring `k`, `affineLineSquareHom k` on `𝔸¹_k` is not an
isomorphism of schemes. -/
theorem not_isIso_affineLineSquareHom [Nontrivial k] :
    ¬ IsIso (affineLineSquareHom k) := by
  rw [affineLineSquareHom_def, isIso_SpecMap_iff]
  rintro ⟨-, hsurj⟩
  obtain ⟨p : Polynomial k, hp⟩ := hsurj Polynomial.X
  have hp' : (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
      Polynomial k →ₐ[k] Polynomial k) p = Polynomial.X := hp
  have hcoeff1 : ∀ q : Polynomial k,
      ((Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) :
        Polynomial k →ₐ[k] Polynomial k) q).coeff 1 = 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg, add_zero]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, ← pow_mul,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
      split_ifs with h
      · omega
      · rfl
  have h01 := hcoeff1 p
  rw [hp', Polynomial.coeff_X_one] at h01
  exact one_ne_zero h01
end

/-- Positive `[Nontrivial]` witness for closed-immersion rigidity: over any field `k`, the affine
line `Spec (.of (Polynomial k))` is both closed-immersion rigid and nontrivial (containing the
distinct prime ideals `⊥` and `Ideal.span {Polynomial.X}`). -/
theorem isClosedImmersionRigid_and_nontrivial_affineLine (k : Type u) [Field k] :
    IsClosedImmersionRigid (Spec (.of (Polynomial k))) ∧
      Nontrivial ↥(Spec (.of (Polynomial k))) := by
  refine ⟨IsNoetherian.isClosedImmersionRigid (Spec (.of (Polynomial k))), ?_⟩
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩,
    ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩,
    fun h ↦ ?_⟩
  have hX : (Polynomial.X : Polynomial k) ∈ (⊥ : Ideal (Polynomial k)) :=
    (congrArg (fun p : Spec (.of (Polynomial k)) ↦ Polynomial.X ∈ p.asIdeal) h).mpr
      (Ideal.subset_span rfl)
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)
end AffineLineEndomorphisms
end Scheme
end AlgebraicGeometry
end
