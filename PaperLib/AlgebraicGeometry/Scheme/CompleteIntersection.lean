module

public import PaperLib.AlgebraicGeometry.Scheme.Catenary
public import PaperLib.RingTheory.KrullDimension.DimensionDrop

/-!
# Locally Complete Intersection Schemes

A scheme `X` is *locally complete intersection* if it is locally Noetherian and every local ring
`𝒪_{X, x}` is a complete-intersection local ring (`IsLocalRing.IsCompleteIntersection`), meaning
its maximal-ideal adic completion is isomorphic to a quotient of a regular local ring by a regular
sequence.

Building on `IsLocalRing.IsCompleteIntersection`
(`PaperLib.RingTheory.KrullDimension.DimensionDrop`) and the scheme-level Cohen–Macaulay and
universally catenary theory (`TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay`,
`PaperLib.AlgebraicGeometry.Scheme.Catenary`), we establish Zariski locality under open
immersions, open covers, scheme isomorphisms, and affine open coordinate rings, show that regular
schemes are locally complete intersection and locally complete intersection schemes are
Cohen–Macaulay and universally catenary, and exhibit nontrivial positive (`Spec ℤ`,
`Spec ℚ[X₀, X₁]`) and negative (`Spec (ℚ[X₀, X₁] ⧸ (X₀², X₀ X₁))`) witnesses.

## Main declarations

* `AlgebraicGeometry.Scheme.IsLocallyCompleteIntersection`: locally Noetherian scheme whose stalks
  are complete-intersection local rings.
* `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_iff_forall_stalk`: stalkwise
  characterization.
* `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_stalk_iff_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsLocallyCompleteIntersection.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsLocallyCompleteIntersection.opens`, and
  `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_iff_openCover`: Zariski locality.
* `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_stalk_iff_of_isAffineOpen`,
  `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_iff_forall_affineOpens`,
  `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_Spec_iff`, and
  `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_iff_of_iso`: affine-chart, `Spec`, and
  isomorphism invariance criteria.
* `AlgebraicGeometry.Scheme.IsLocallyCompleteIntersection.of_isRegular`,
  `AlgebraicGeometry.Scheme.IsLocallyCompleteIntersection.toIsCohenMacaulay`, and
  `AlgebraicGeometry.Scheme.IsLocallyCompleteIntersection.isUniversallyCatenary`: implication chain
  from regularity through locally complete intersection to Cohen–Macaulayness and universal
  catenarity.
* `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_Spec_int`,
  `AlgebraicGeometry.Scheme.isLocallyCompleteIntersection_Spec_mvPolynomial_fin_two_rat`,
  `AlgebraicGeometry.Scheme.not_isLocallyCompleteIntersection_Spec_embeddedPlaneAlgebra`,
  `AlgebraicGeometry.Scheme.exists_nontrivial_isLocallyCompleteIntersection`, and
  `AlgebraicGeometry.Scheme.exists_nontrivial_not_isLocallyCompleteIntersection`:
  nontrivial positive and negative separation witnesses.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- A scheme `X` is *locally complete intersection* if it is locally Noetherian and every local
ring `𝒪_{X, x}` is a complete-intersection local ring. -/
class IsLocallyCompleteIntersection (X : Scheme.{u}) : Prop extends IsLocallyNoetherian X where
  /-- Every stalk `𝒪_{X, x}` of a locally complete intersection scheme is a complete-intersection
  local ring. -/
  stalk_isCompleteIntersection (x : X) :
    IsLocalRing.IsCompleteIntersection (X.presheaf.stalk x)

variable {X : Scheme.{u}}

/-- A scheme is locally complete intersection if and only if it is locally Noetherian and every
local ring `𝒪_{X, x}` is a complete-intersection local ring. -/
theorem isLocallyCompleteIntersection_iff_forall_stalk :
    X.IsLocallyCompleteIntersection ↔ IsLocallyNoetherian X ∧
      ∀ x : X, IsLocalRing.IsCompleteIntersection (X.presheaf.stalk x) :=
  ⟨fun h ↦ ⟨inferInstance, h.stalk_isCompleteIntersection⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- An open immersion `f : X ⟶ Y` identifies the local ring of `X` at `x` with the local ring of
`Y` at `f x`, so one is a complete intersection if and only if the other is. -/
theorem isLocallyCompleteIntersection_stalk_iff_of_isOpenImmersion {Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) :
    IsLocalRing.IsCompleteIntersection (Y.presheaf.stalk (f x)) ↔
      IsLocalRing.IsCompleteIntersection (X.presheaf.stalk x) :=
  (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.isCompleteIntersection_iff

/-- The source of an open immersion into a locally complete intersection scheme is locally complete
intersection. -/
theorem IsLocallyCompleteIntersection.of_isOpenImmersion {Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] [Y.IsLocallyCompleteIntersection] :
    X.IsLocallyCompleteIntersection := by
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isOpenImmersion f
  exact ⟨fun x ↦ (isLocallyCompleteIntersection_stalk_iff_of_isOpenImmersion f x).mp
    (IsLocallyCompleteIntersection.stalk_isCompleteIntersection (f x))⟩

/-- Every open subscheme of a locally complete intersection scheme is locally complete
intersection. -/
instance IsLocallyCompleteIntersection.opens [X.IsLocallyCompleteIntersection] (U : X.Opens) :
    (U : Scheme).IsLocallyCompleteIntersection :=
  .of_isOpenImmersion U.ι

/-- A scheme is locally complete intersection if and only if all members of an open cover are
locally complete intersection. -/
theorem isLocallyCompleteIntersection_iff_openCover (𝒰 : X.OpenCover) :
    X.IsLocallyCompleteIntersection ↔ ∀ i, (𝒰.X i).IsLocallyCompleteIntersection := by
  refine ⟨fun _ i ↦ .of_isOpenImmersion (𝒰.f i), fun h ↦ ?_⟩
  have : IsLocallyNoetherian X :=
    (isLocallyNoetherian_iff_openCover 𝒰).mpr fun i ↦ (h i).toIsLocallyNoetherian
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := 𝒰.covers x
  rw [← hy, isLocallyCompleteIntersection_stalk_iff_of_isOpenImmersion]
  exact IsLocallyCompleteIntersection.stalk_isCompleteIntersection y

/-- For any affine open `U ⊆ X` and point `x : U`, the stalk `𝒪_{X, x}` is a complete-intersection
local ring if and only if the localization of `Γ(X, U)` at the corresponding prime ideal is a
complete-intersection local ring. -/
theorem isLocallyCompleteIntersection_stalk_iff_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U)
    (x : U) :
    IsLocalRing.IsCompleteIntersection (X.presheaf.stalk x) ↔
      IsLocalRing.IsCompleteIntersection (Localization.AtPrime (hU.primeIdealOf x).asIdeal) := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have := hU.isLocalization_stalk x
  exact (IsLocalization.algEquiv (hU.primeIdealOf x).asIdeal.primeCompl
    (X.presheaf.stalk x)
    (Localization.AtPrime (hU.primeIdealOf x).asIdeal)).toRingEquiv.isCompleteIntersection_iff

/-- A scheme `X` is locally complete intersection if and only if for every affine open `U ⊆ X`,
the coordinate ring `Γ(X, U)` is Noetherian and every prime localization of `Γ(X, U)` is a
complete-intersection local ring. -/
theorem isLocallyCompleteIntersection_iff_forall_affineOpens :
    X.IsLocallyCompleteIntersection ↔
      ∀ U : X.affineOpens, IsNoetherianRing Γ(X, U) ∧
        ∀ (p : Ideal Γ(X, U)) [p.IsPrime],
          IsLocalRing.IsCompleteIntersection (Localization.AtPrime p) := by
  refine ⟨fun _ U ↦ ⟨IsLocallyNoetherian.component_noetherian U, fun p _ ↦ ?_⟩, fun h ↦ ?_⟩
  · let y : PrimeSpectrum Γ(X, U) := ⟨p, inferInstance⟩
    have hy : U.2.fromSpec y ∈ (U : X.Opens) := U.2.range_fromSpec.le ⟨y, rfl⟩
    have hp : U.2.primeIdealOf ⟨U.2.fromSpec y, hy⟩ = y :=
      (IsAffineOpen.isOpenImmersion_fromSpec U.2).base_open.injective
        (U.2.fromSpec_primeIdealOf ⟨_, hy⟩)
    have hstalk := (isLocallyCompleteIntersection_stalk_iff_of_isAffineOpen U.2 ⟨_, hy⟩).mp
      (IsLocallyCompleteIntersection.stalk_isCompleteIntersection (U.2.fromSpec y))
    rwa [hp] at hstalk
  · have : IsLocallyNoetherian X := ⟨fun U ↦ (h U).1⟩
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    exact (isLocallyCompleteIntersection_stalk_iff_of_isAffineOpen hU ⟨x, hx⟩).mpr
      ((h ⟨U, hU⟩).2 _)

/-- The spectrum of a ring `R` is locally complete intersection if and only if `R` is Noetherian
and every prime localization `R_p` is a complete-intersection local ring. -/
@[simp 1100]
theorem isLocallyCompleteIntersection_Spec_iff (R : CommRingCat.{u}) :
    (Spec R).IsLocallyCompleteIntersection ↔
      IsNoetherianRing R ∧
        ∀ (p : Ideal R) [p.IsPrime],
          IsLocalRing.IsCompleteIntersection (Localization.AtPrime p) := by
  rw [isLocallyCompleteIntersection_iff_forall_stalk, isLocallyNoetherian_Spec]
  refine and_congr_right fun _ ↦ ?_
  have key (x : Spec R) [x.asIdeal.IsPrime] :
      IsLocalRing.IsCompleteIntersection ((Spec R).presheaf.stalk x) ↔
        IsLocalRing.IsCompleteIntersection (Localization.AtPrime x.asIdeal) := by
    let : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    exact (IsLocalization.algEquiv x.asIdeal.primeCompl ((Spec R).presheaf.stalk x)
      (Localization.AtPrime x.asIdeal)).toRingEquiv.isCompleteIntersection_iff
  exact ⟨fun h p hp ↦ (key ⟨p, hp⟩).mp (h _),
    fun h x ↦ have := x.isPrime; (key x).mpr (h _)⟩

/-- Being locally complete intersection is invariant under scheme isomorphism. -/
theorem isLocallyCompleteIntersection_iff_of_iso {Y : Scheme.{u}} (e : X ≅ Y) :
    X.IsLocallyCompleteIntersection ↔ Y.IsLocallyCompleteIntersection :=
  ⟨fun _ ↦ .of_isOpenImmersion e.inv, fun _ ↦ .of_isOpenImmersion e.hom⟩

/-- Every regular scheme is locally complete intersection. -/
instance IsLocallyCompleteIntersection.of_isRegular [TauCeti.AlgebraicGeometry.IsRegular X] :
    X.IsLocallyCompleteIntersection :=
  ⟨fun _ ↦ IsLocalRing.IsCompleteIntersection.of_isRegularLocalRing _⟩

/-- Every locally complete intersection scheme is Cohen–Macaulay. -/
instance IsLocallyCompleteIntersection.toIsCohenMacaulay [X.IsLocallyCompleteIntersection] :
    X.IsCohenMacaulay :=
  ⟨fun x ↦ (IsLocallyCompleteIntersection.stalk_isCompleteIntersection x).isCohenMacaulay_self⟩

/-- Every locally complete intersection scheme is universally catenary. -/
theorem IsLocallyCompleteIntersection.isUniversallyCatenary [X.IsLocallyCompleteIntersection] :
    X.IsUniversallyCatenary :=
  inferInstance

/-! ### Nontrivial positive and negative separation witnesses -/

section Witnesses

/-- Positive witness: `Spec ℤ` is a nontrivial locally complete intersection scheme. -/
theorem isLocallyCompleteIntersection_Spec_int :
    Nontrivial (Spec (.of ℤ)) ∧ (Spec (.of ℤ)).IsLocallyCompleteIntersection := by
  have hnontriv : Nontrivial (Spec (.of ℤ)) := by
    refine ⟨⟨⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩,
      ⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ ?_⟩⟩
    have heq : Ideal.span ({(2 : ℤ)} : Set ℤ) = ⊥ := congrArg PrimeSpectrum.asIdeal h
    exact absurd (Ideal.mem_bot.mp (heq ▸ Ideal.subset_span rfl : (2 : ℤ) ∈ _)) (by decide)
  exact ⟨hnontriv, inferInstance⟩

/-- Positive witness: `Spec ℚ[X₀, X₁]` is a nontrivial locally complete intersection scheme. -/
theorem isLocallyCompleteIntersection_Spec_mvPolynomial_fin_two_rat :
    Nontrivial (Spec (.of (MvPolynomial (Fin 2) ℚ))) ∧
      (Spec (.of (MvPolynomial (Fin 2) ℚ))).IsLocallyCompleteIntersection := by
  let p₀ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ) := ⟨⊥, Ideal.isPrime_bot⟩
  let m : PrimeSpectrum (MvPolynomial (Fin 2) ℚ) :=
    ⟨RingHom.ker MvPolynomial.constantCoeff, RingHom.ker_isPrime _⟩
  have hnontriv : Nontrivial (Spec (.of (MvPolynomial (Fin 2) ℚ))) := by
    refine ⟨⟨p₀, m, fun h ↦ ?_⟩⟩
    have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ m.asIdeal := by
      change MvPolynomial.constantCoeff (MvPolynomial.X 0) = 0
      simp
    rw [← h] at hmem
    exact MvPolynomial.X_ne_zero 0 hmem
  exact ⟨hnontriv, inferInstance⟩

/-- Negative witness: over any field `k`, `Spec (k[X₀, X₁] ⧸ (X₀², X₀ X₁))` is nontrivial and
locally Noetherian, yet not locally complete intersection (since its local ring at the embedded
origin is not Cohen–Macaulay). -/
theorem not_isLocallyCompleteIntersection_Spec_embeddedPlaneAlgebra (k : Type u) [Field k] :
    Nontrivial (Spec (.of (IsLocalRing.EmbeddedPlaneAlgebra k))) ∧
      IsLocallyNoetherian (Spec (.of (IsLocalRing.EmbeddedPlaneAlgebra k))) ∧
      ¬ (Spec (.of (IsLocalRing.EmbeddedPlaneAlgebra k))).IsLocallyCompleteIntersection := by
  let I : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span ({MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} :
      Set (MvPolynomial (Fin 2) k))
  let J : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) k))
  have hIJ : I ≤ J := by
    rw [Ideal.span_le, Set.pair_subset_iff, pow_two]
    exact ⟨Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _),
      Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩
  have hJp : J.IsPrime := (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr
    MvPolynomial.prime_X
  have hJp_map : (J.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le hIJ)
  let p₁ : PrimeSpectrum (IsLocalRing.EmbeddedPlaneAlgebra k) :=
    ⟨J.map (Ideal.Quotient.mk I), hJp_map⟩
  let p₂ : PrimeSpectrum (IsLocalRing.EmbeddedPlaneAlgebra k) :=
    ⟨IsLocalRing.embeddedOriginIdeal k, (IsLocalRing.instIsMaximalEmbeddedOriginIdeal k).isPrime⟩
  have hnontriv : Nontrivial (Spec (.of (IsLocalRing.EmbeddedPlaneAlgebra k))) := by
    refine ⟨⟨p₁, p₂, fun h ↦ ?_⟩⟩
    have hmem₂ : Ideal.Quotient.mk I (MvPolynomial.X 1) ∈ p₂.asIdeal :=
      Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker])
    have hmem₁ : Ideal.Quotient.mk I (MvPolynomial.X 1) ∈ J.map (Ideal.Quotient.mk I) := by
      rw [← h] at hmem₂
      exact hmem₂
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIJ,
      Ideal.mem_span_singleton] at hmem₁
    obtain ⟨q, hq⟩ := hmem₁
    have hev := congrArg (MvPolynomial.eval ![0, (1 : k)]) hq
    simp at hev
  have hNoeth : IsNoetherianRing (IsLocalRing.EmbeddedPlaneAlgebra k) :=
    isNoetherianRing_of_surjective _ _ _ Ideal.Quotient.mk_surjective
  have hSpecNoeth : IsLocallyNoetherian (Spec (.of (IsLocalRing.EmbeddedPlaneAlgebra k))) :=
    isLocallyNoetherian_Spec.mpr hNoeth
  refine ⟨hnontriv, hSpecNoeth, fun hLCI ↦ ?_⟩
  have hloc := (isLocallyCompleteIntersection_Spec_iff _).mp hLCI
  exact (IsLocalRing.not_isCompleteIntersection_localization_embeddedOriginIdeal k).2
    (hloc.2 (IsLocalRing.embeddedOriginIdeal k))

/-- Existence of a nontrivial locally complete intersection scheme (`Spec ℤ`). -/
theorem exists_nontrivial_isLocallyCompleteIntersection :
    ∃ X : Scheme.{0}, Nontrivial X ∧ X.IsLocallyCompleteIntersection :=
  ⟨Spec (.of ℤ), isLocallyCompleteIntersection_Spec_int⟩

/-- Existence of a nontrivial locally Noetherian scheme (`Spec (ℚ[X₀, X₁] ⧸ (X₀², X₀ X₁))`) that
is not locally complete intersection. -/
theorem exists_nontrivial_not_isLocallyCompleteIntersection :
    ∃ X : Scheme.{0}, Nontrivial X ∧ IsLocallyNoetherian X ∧ ¬ X.IsLocallyCompleteIntersection :=
  ⟨Spec (.of (IsLocalRing.EmbeddedPlaneAlgebra ℚ)),
    not_isLocallyCompleteIntersection_Spec_embeddedPlaneAlgebra ℚ⟩

end Witnesses

end AlgebraicGeometry.Scheme
