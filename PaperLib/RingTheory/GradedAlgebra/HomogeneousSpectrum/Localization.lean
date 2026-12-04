module

public import PaperLib.RingTheory.GradedAlgebra.HomogeneousSpectrum.Basic

/-!
# Graded Localization and Homogeneous Prime Spectra

This module constructs the induced group-grading on the localization of an internally group-graded
commutative ring at a homogeneous multiplicative submonoid, proves the homeomorphism and open
embedding theorems on homogeneous prime spectra, and shows that localizing at the homogeneous
complement of a homogeneous prime produces a graded-local ring:

1. **Homogeneous submonoids**: `Submonoid.IsHomogeneous 𝒜 S` and `Submonoid.isHomogeneous_powers`.
2. **Graded localization**: `Localization.gradedSubmodule 𝒜 S`, `GradedRing` instance
   `Localization.instGradedRingGradedSubmodule`, and the graded ring homomorphism
   `Localization.gradedAlgebraMap`.
3. **Spectrum of a graded localization**: topological embedding
   `HomogeneousSpectrum.localizationComap_isEmbedding`, range characterization
   `HomogeneousSpectrum.localizationComap_range`, homeomorphism
   `HomogeneousSpectrum.localizationHomeomorph`, and open immersion
   `HomogeneousSpectrum.localizationAway_isOpenEmbedding` onto `basicOpen 𝒜 f`.
4. **Graded-local stalks at homogeneous primes**: `HomogeneousSpectrum.homogeneousPrimeCompl p`,
   graded locality `HomogeneousSpectrum.isLocal_localization_homogeneousPrimeCompl`, unique maximal
   homogeneous ideal `maximalHomogeneousIdeal_localization_homogeneousPrimeCompl`, and spectrum
   range `HomogeneousSpectrum.localizationAtPrime_range`.

## Main declarations

- `Submonoid.IsHomogeneous`, `Submonoid.isHomogeneous_iff`, `Submonoid.isHomogeneous_powers`.
- `Localization.gradedSubmodule`, `Localization.instGradedRingGradedSubmodule`,
  `Localization.gradedAlgebraMap`.
- `HomogeneousSpectrum.localizationComap_isEmbedding`,
  `HomogeneousSpectrum.localizationComap_range`,
  `HomogeneousSpectrum.localizationHomeomorph`,
  `HomogeneousSpectrum.localizationAway_range`,
  `HomogeneousSpectrum.localizationAway_isOpenEmbedding`.
- `HomogeneousSpectrum.homogeneousPrimeCompl`,
  `HomogeneousSpectrum.isLocal_localization_homogeneousPrimeCompl`,
  `HomogeneousSpectrum.maximalHomogeneousIdeal_localization_homogeneousPrimeCompl`,
  `HomogeneousSpectrum.localizationAtPrime_range`.
-/

@[expose] public section

open DirectSum SetLike Topology TopologicalSpace

/-! ### Homogeneous submonoids -/

/-- A multiplicative submonoid `S : Submonoid A` is `𝒜`-homogeneous if every element `s ∈ S` is
`𝒜`-homogeneous. -/
class Submonoid.IsHomogeneous {ι σ A : Type*} [Monoid A] [SetLike σ A]
    (𝒜 : ι → σ) (S : Submonoid A) : Prop where
  /-- Every element of `S` is `𝒜`-homogeneous. -/
  isHomogeneousElem : ∀ ⦃s : A⦄, s ∈ S → SetLike.IsHomogeneousElem 𝒜 s

/-- Definitional characterization of `Submonoid.IsHomogeneous`. -/
theorem Submonoid.isHomogeneous_iff {ι σ A : Type*} [Monoid A] [SetLike σ A]
    {𝒜 : ι → σ} (S : Submonoid A) :
    S.IsHomogeneous 𝒜 ↔ ∀ ⦃s : A⦄, s ∈ S → SetLike.IsHomogeneousElem 𝒜 s :=
  ⟨fun h ↦ h.isHomogeneousElem, fun h ↦ ⟨h⟩⟩

/-- The submonoid of powers of a homogeneous element is homogeneous. -/
theorem Submonoid.isHomogeneous_powers {ι σ A : Type*} [CommRing A] [AddCommMonoid ι]
    [SetLike σ A] {𝒜 : ι → σ} [SetLike.GradedMonoid 𝒜]
    {f : A} (hf : SetLike.IsHomogeneousElem 𝒜 f) :
    (Submonoid.powers f).IsHomogeneous 𝒜 := by
  refine ⟨fun s hs ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hs
  obtain ⟨d, hd⟩ := hf
  exact ⟨n • d, SetLike.pow_mem_graded n hd⟩

/-! ### Graded localization of group-graded commutative rings -/

namespace Localization

section GradedLocalization

variable {ι σ A : Type*} [CommRing A] [AddCommGroup ι] [DecidableEq ι]
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜] (S : Submonoid A)

private lemma proj_mul_left_cancel {d : ι} {h : A} (hd : h ∈ 𝒜 d) (x : A) (i : ι) :
    GradedRing.proj 𝒜 (d + i) (h * x) = h * GradedRing.proj 𝒜 i x := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.mul_sum, map_sum]
  by_cases hi : i ∈ (DirectSum.decompose 𝒜 x).support
  · refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) fun hni ↦ absurd hi hni).trans ?_
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.mul_mem_graded hd (SetLike.coe_mem _))
        (fun h ↦ hki (add_left_cancel h))
    · rw [GradedRing.proj_apply, GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_same 𝒜 (SetLike.mul_mem_graded hd (SetLike.coe_mem _))
  · rw [GradedRing.proj_apply, DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.mul_mem_graded hd (SetLike.coe_mem _))
      (fun h ↦ hi (add_left_cancel h ▸ hk))

/-- The `i`-th homogeneous piece of `Localization S` induced by a group grading `𝒜 : ι → σ`,
consisting of fractions `a / s` with `a ∈ 𝒜 (i + d)` and `s ∈ S ∩ 𝒜 d` for some `d : ι`. -/
def gradedSubmodule (i : ι) : AddSubgroup (Localization S) where
  carrier := {z | ∃ (d : ι) (a : A) (s : S),
    a ∈ 𝒜 (i + d) ∧ (s : A) ∈ 𝒜 d ∧ z = Localization.mk a s}
  zero_mem' := ⟨0, 0, 1, zero_mem _, SetLike.one_mem_graded 𝒜, (Localization.mk_zero 1).symm⟩
  add_mem' := by
    rintro _ _ ⟨d₁, a₁, s₁, ha₁, hs₁, rfl⟩ ⟨d₂, a₂, s₂, ha₂, hs₂, rfl⟩
    refine ⟨d₁ + d₂, (s₁ : A) * a₂ + (s₂ : A) * a₁, s₁ * s₂, ?_,
      SetLike.mul_mem_graded hs₁ hs₂, Localization.add_mk a₁ s₁ a₂ s₂⟩
    refine add_mem ?_ ?_
    · have h : d₁ + (i + d₂) = i + (d₁ + d₂) := by abel
      exact h ▸ SetLike.mul_mem_graded hs₁ ha₂
    · have h : d₂ + (i + d₁) = i + (d₁ + d₂) := by abel
      exact h ▸ SetLike.mul_mem_graded hs₂ ha₁
  neg_mem' := by
    rintro _ ⟨d, a, s, ha, hs, rfl⟩
    exact ⟨d, -a, s, neg_mem ha, hs, Localization.neg_mk a s⟩

/-- Definitional characterization of membership in `Localization.gradedSubmodule 𝒜 S i`. -/
@[simp, grind =]
theorem mem_gradedSubmodule_iff (i : ι) (z : Localization S) :
    z ∈ gradedSubmodule 𝒜 S i ↔
      ∃ (d : ι) (a : A) (s : S), a ∈ 𝒜 (i + d) ∧ (s : A) ∈ 𝒜 d ∧ z = Localization.mk a s :=
  Iff.rfl

/-- Multiplicative grading structure on `Localization.gradedSubmodule 𝒜 S`. -/
instance instGradedMonoidGradedSubmodule : SetLike.GradedMonoid (gradedSubmodule 𝒜 S) where
  one_mem := ⟨0, 1, 1, by simpa using SetLike.one_mem_graded 𝒜, SetLike.one_mem_graded 𝒜,
    Localization.mk_one.symm⟩
  mul_mem i j _ _ := by
    rintro ⟨d₁, a₁, s₁, ha₁, hs₁, rfl⟩ ⟨d₂, a₂, s₂, ha₂, hs₂, rfl⟩
    refine ⟨d₁ + d₂, a₁ * a₂, s₁ * s₂, ?_, SetLike.mul_mem_graded hs₁ hs₂,
      Localization.mk_mul a₁ a₂ s₁ s₂⟩
    have h : i + d₁ + (j + d₂) = i + j + (d₁ + d₂) := by abel
    exact h ▸ SetLike.mul_mem_graded ha₁ ha₂

private lemma mk_proj_eq_of_r [hS : S.IsHomogeneous 𝒜] {a₁ a₂ : A} {s₁ s₂ : S}
    {d₁ d₂ : ι} (hs₁ : (s₁ : A) ∈ 𝒜 d₁) (hs₂ : (s₂ : A) ∈ 𝒜 d₂)
    (hr : Localization.r S (a₁, s₁) (a₂, s₂)) (i : ι) :
    Localization.mk (GradedRing.proj 𝒜 (i + d₁) a₁) s₁ =
      Localization.mk (GradedRing.proj 𝒜 (i + d₂) a₂) s₂ := by
  rw [Localization.r_iff_exists] at hr
  obtain ⟨c, hc⟩ := hr
  obtain ⟨dc, hdc⟩ := hS.isHomogeneousElem c.2
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨c, ?_⟩
  have h1 : (c : A) * (s₂ : A) ∈ 𝒜 (dc + d₂) := SetLike.mul_mem_graded hdc hs₂
  have h2 : (c : A) * (s₁ : A) ∈ 𝒜 (dc + d₁) := SetLike.mul_mem_graded hdc hs₁
  have hdeg : dc + d₂ + (i + d₁) = dc + d₁ + (i + d₂) := by abel
  have heq : ((c : A) * (s₂ : A)) * a₁ = ((c : A) * (s₁ : A)) * a₂ := by
    simpa [mul_assoc] using hc
  have hproj := congr_arg (GradedRing.proj 𝒜 (dc + d₂ + (i + d₁))) heq
  rw [proj_mul_left_cancel 𝒜 h1 a₁ (i + d₁), hdeg,
    proj_mul_left_cancel 𝒜 h2 a₂ (i + d₂)] at hproj
  simpa [mul_assoc] using hproj

/-- Auxiliary decomposition of a representative pair `(a, s)` into the direct sum of
`Localization.gradedSubmodule 𝒜 S i`. -/
noncomputable def gradedDecomposePair [hS : S.IsHomogeneous 𝒜] (a : A) (s : S) :
    ⨁ i : ι, gradedSubmodule 𝒜 S i := by
  classical
  let d : ι := (hS.isHomogeneousElem s.2).choose
  have hd : (s : A) ∈ 𝒜 d := (hS.isHomogeneousElem s.2).choose_spec
  exact ∑ k ∈ (DirectSum.decompose 𝒜 a).support,
    DirectSum.of (fun i ↦ gradedSubmodule 𝒜 S i) (k - d)
      ⟨Localization.mk (GradedRing.proj 𝒜 k a) s,
        ⟨d, GradedRing.proj 𝒜 k a, s, by simp [sub_add_cancel], hd, rfl⟩⟩

private lemma gradedDecomposePair_apply [hS : S.IsHomogeneous 𝒜] (a : A) (s : S)
    {d : ι} (hd : (s : A) ∈ 𝒜 d) (i : ι) :
    (gradedDecomposePair 𝒜 S a s i : Localization S) =
      Localization.mk (GradedRing.proj 𝒜 (i + d) a) s := by
  classical
  dsimp only [gradedDecomposePair]
  set d₀ : ι := (hS.isHomogeneousElem s.2).choose
  have hd₀ : (s : A) ∈ 𝒜 d₀ := (hS.isHomogeneousElem s.2).choose_spec
  rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  have hterm : ∑ k ∈ (DirectSum.decompose 𝒜 a).support,
      ((DirectSum.of (fun j ↦ gradedSubmodule 𝒜 S j) (k - d₀)
        ⟨Localization.mk (GradedRing.proj 𝒜 k a) s,
          ⟨d₀, GradedRing.proj 𝒜 k a, s, by simp [sub_add_cancel], hd₀, rfl⟩⟩ i :
        gradedSubmodule 𝒜 S i) : Localization S) =
      Localization.mk (GradedRing.proj 𝒜 (i + d₀) a) s := by
    by_cases hmem : i + d₀ ∈ (DirectSum.decompose 𝒜 a).support
    · refine (Finset.sum_eq_single (i + d₀) (fun k _ hkne ↦ ?_) (fun hn ↦ absurd hmem hn)).trans ?_
      · have hne : i ≠ k - d₀ := fun h ↦ hkne (eq_add_of_sub_eq h.symm)
        rw [DirectSum.of_eq_of_ne _ _ _ hne, ZeroMemClass.coe_zero]
      · rw [DirectSum.coe_of_apply]
        simp [add_sub_cancel_right]
    · rw [GradedRing.proj_apply, DFinsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero,
        Localization.mk_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : i ≠ k - d₀ := fun h ↦ hmem (eq_add_of_sub_eq h.symm ▸ hk)
      rw [DirectSum.of_eq_of_ne _ _ _ hne, ZeroMemClass.coe_zero]
  rw [hterm]
  exact mk_proj_eq_of_r 𝒜 S hd₀ hd (Localization.r_iff_exists.mpr ⟨1, rfl⟩) i

/-- Direct-sum decomposition map `Localization S → ⨁ i, Localization.gradedSubmodule 𝒜 S i`. -/
noncomputable def gradedDecompose [hS : S.IsHomogeneous 𝒜] (z : Localization S) :
    ⨁ i : ι, gradedSubmodule 𝒜 S i :=
  Localization.liftOn z (gradedDecomposePair 𝒜 S) fun {a₁ a₂} {s₁ s₂} hr ↦ by
    obtain ⟨d₁, hd₁⟩ := hS.isHomogeneousElem s₁.2
    obtain ⟨d₂, hd₂⟩ := hS.isHomogeneousElem s₂.2
    ext i
    change (gradedDecomposePair 𝒜 S a₁ s₁ i : Localization S) =
      (gradedDecomposePair 𝒜 S a₂ s₂ i : Localization S)
    rw [gradedDecomposePair_apply 𝒜 S a₁ s₁ hd₁ i, gradedDecomposePair_apply 𝒜 S a₂ s₂ hd₂ i]
    exact mk_proj_eq_of_r 𝒜 S hd₁ hd₂ hr i

/-- Evaluating `gradedDecompose` on a fraction `mk a s` with `s ∈ 𝒜 d` yields
`mk (proj 𝒜 (i + d) a) s` in degree `i`. -/
theorem gradedDecompose_mk [S.IsHomogeneous 𝒜] (a : A) (s : S)
    {d : ι} (hd : (s : A) ∈ 𝒜 d) (i : ι) :
    (gradedDecompose 𝒜 S (Localization.mk a s) i : Localization S) =
      Localization.mk (GradedRing.proj 𝒜 (i + d) a) s :=
  gradedDecomposePair_apply 𝒜 S a s hd i

private lemma gradedDecompose_add [hS : S.IsHomogeneous 𝒜] (z₁ z₂ : Localization S) :
    gradedDecompose 𝒜 S (z₁ + z₂) = gradedDecompose 𝒜 S z₁ + gradedDecompose 𝒜 S z₂ := by
  induction z₁ using Localization.induction_on with
  | H p₁ =>
    rcases p₁ with ⟨a₁, s₁⟩
    induction z₂ using Localization.induction_on with
    | H p₂ =>
      rcases p₂ with ⟨a₂, s₂⟩
      obtain ⟨d₁, hd₁⟩ := hS.isHomogeneousElem s₁.2
      obtain ⟨d₂, hd₂⟩ := hS.isHomogeneousElem s₂.2
      ext i
      change (gradedDecompose 𝒜 S (Localization.mk a₁ s₁ + Localization.mk a₂ s₂) i :
          Localization S) =
        (gradedDecompose 𝒜 S (Localization.mk a₁ s₁) i : Localization S) +
          (gradedDecompose 𝒜 S (Localization.mk a₂ s₂) i : Localization S)
      rw [Localization.add_mk, gradedDecompose_mk 𝒜 S _ (s₁ * s₂) (SetLike.mul_mem_graded hd₁ hd₂),
        gradedDecompose_mk 𝒜 S a₁ s₁ hd₁, gradedDecompose_mk 𝒜 S a₂ s₂ hd₂, map_add,
        Localization.add_mk]
      have h1 : i + (d₁ + d₂) = d₁ + (i + d₂) := by abel
      have h2 : i + (d₁ + d₂) = d₂ + (i + d₁) := by abel
      rw [h1, proj_mul_left_cancel 𝒜 hd₁ a₂ (i + d₂), ← h1, h2,
        proj_mul_left_cancel 𝒜 hd₂ a₁ (i + d₁)]

/-- Internal direct-sum decomposition of `Localization S` by `Localization.gradedSubmodule 𝒜 S`
whenever `S` is an `𝒜`-homogeneous submonoid. -/
noncomputable instance instDecompositionGradedSubmodule [S.IsHomogeneous 𝒜] :
    DirectSum.Decomposition (gradedSubmodule 𝒜 S) where
  decompose' := gradedDecompose 𝒜 S
  left_inv z := by
    induction z using Localization.induction_on with
    | H p =>
      rcases p with ⟨a, s⟩
      classical
      dsimp only [gradedDecompose, Localization.liftOn_mk, gradedDecomposePair]
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
      rw [← Localization.mk_sum]
      congr 1
      exact DirectSum.sum_support_decompose 𝒜 a
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      ext i
      change (gradedDecompose 𝒜 S 0 i : Localization S) = 0
      rw [← Localization.mk_zero 1, gradedDecompose_mk 𝒜 S 0 1 (SetLike.one_mem_graded 𝒜),
        map_zero, Localization.mk_zero]
    | of k z =>
      rcases z with ⟨z, d, a, s, ha, hs, rfl⟩
      rw [DirectSum.coeAddMonoidHom_of]
      ext i
      change (gradedDecompose 𝒜 S (Localization.mk a s) i : Localization S) =
        ((DirectSum.of (fun j ↦ gradedSubmodule 𝒜 S j) k
          ⟨Localization.mk a s, ⟨d, a, s, ha, hs, rfl⟩⟩ i : gradedSubmodule 𝒜 S i) : Localization S)
      rw [gradedDecompose_mk 𝒜 S a s hs i, GradedRing.proj_apply]
      by_cases hik : k = i
      · subst hik
        rw [DirectSum.decompose_of_mem_same 𝒜 ha, DirectSum.of_eq_same]
      · rw [DirectSum.decompose_of_mem_ne 𝒜 ha (fun h ↦ hik (add_right_cancel h)),
          Localization.mk_zero, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hik), ZeroMemClass.coe_zero]
    | add x y hx hy =>
      rw [map_add, gradedDecompose_add, hx, hy]

/-- Induced `GradedRing` structure on `Localization S` for any `𝒜`-homogeneous submonoid `S`. -/
noncomputable instance instGradedRingGradedSubmodule [S.IsHomogeneous 𝒜] :
    GradedRing (gradedSubmodule 𝒜 S) where

/-- The canonical localization map `algebraMap A (Localization S)` bundled as a graded ring
homomorphism `𝒜 →+*ᵍ Localization.gradedSubmodule 𝒜 S`. -/
def gradedAlgebraMap : 𝒜 →+*ᵍ gradedSubmodule 𝒜 S where
  __ := algebraMap A (Localization S)
  map_mem {i} {a} ha :=
    ⟨0, a, 1, by simpa using ha, SetLike.one_mem_graded 𝒜, rfl⟩

/-- Definitional unfolding of `Localization.gradedAlgebraMap`. -/
theorem gradedAlgebraMap_def :
    (gradedAlgebraMap 𝒜 S).toRingHom = algebraMap A (Localization S) := rfl

@[simp, grind =]
theorem gradedAlgebraMap_apply (a : A) :
    gradedAlgebraMap 𝒜 S a = algebraMap A (Localization S) a := rfl

end GradedLocalization

end Localization

/-! ### Homogeneous spectrum of a graded localization and graded-local stalks -/

namespace HomogeneousSpectrum

section GradedLocalizationSpec

variable {ι σ A : Type*} [CommRing A] [AddCommGroup ι] [DecidableEq ι]
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
  (S : Submonoid A) [S.IsHomogeneous 𝒜]

/-- Pullback along `Localization.gradedAlgebraMap 𝒜 S` is a topological embedding of
`HomogeneousSpectrum (Localization.gradedSubmodule 𝒜 S)` into `HomogeneousSpectrum 𝒜`. -/
theorem localizationComap_isEmbedding :
    IsEmbedding (comap (Localization.gradedAlgebraMap 𝒜 S)) := by
  have hind : IsInducing (toPrimeSpectrum ∘ comap (Localization.gradedAlgebraMap 𝒜 S)) :=
    (PrimeSpectrum.localization_comap_isInducing (Localization S) S).comp
      isInducing_toPrimeSpectrum
  have hinj : Function.Injective (comap (Localization.gradedAlgebraMap 𝒜 S)) := fun p q h ↦
    toPrimeSpectrum_injective
      (PrimeSpectrum.localization_comap_injective (Localization S) S
        (congr_arg toPrimeSpectrum h))
  exact ⟨hind.of_comp (comap (Localization.gradedAlgebraMap 𝒜 S)).continuous
    continuous_toPrimeSpectrum, hinj⟩

/-- The range of `comap (Localization.gradedAlgebraMap 𝒜 S)` consists of all homogeneous prime
ideals disjoint from `S`. -/
theorem localizationComap_range :
    Set.range (comap (Localization.gradedAlgebraMap 𝒜 S)) =
      {p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) (p.asHomogeneousIdeal : Set A)} := by
  ext p
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    have hmem : (comap (Localization.gradedAlgebraMap 𝒜 S) q).toPrimeSpectrum ∈
        Set.range (PrimeSpectrum.comap (algebraMap A (Localization S))) :=
      ⟨q.toPrimeSpectrum, rfl⟩
    rw [PrimeSpectrum.localization_comap_range (Localization S) S] at hmem
    exact hmem
  · refine ⟨⟨p.asHomogeneousIdeal.map (Localization.gradedAlgebraMap 𝒜 S),
        IsLocalization.isPrime_of_isPrime_disjoint S (Localization S)
          p.asHomogeneousIdeal.toIdeal p.isPrime hp⟩,
      ext_toIdeal ?_⟩
    exact IsLocalization.under_map_of_isPrime_disjoint S (Localization S) p.isPrime hp

/-- Canonical homeomorphism between `HomogeneousSpectrum (Localization.gradedSubmodule 𝒜 S)` and
the subspace `{p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) p.asHomogeneousIdeal}`. -/
noncomputable def localizationHomeomorph :
    HomogeneousSpectrum (Localization.gradedSubmodule 𝒜 S) ≃ₜ
      {p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) (p.asHomogeneousIdeal : Set A)} :=
  (localizationComap_isEmbedding 𝒜 S).toHomeomorph.trans
    (Homeomorph.setCongr (localizationComap_range 𝒜 S))

@[simp, grind =]
theorem coe_localizationHomeomorph_apply
    (q : HomogeneousSpectrum (Localization.gradedSubmodule 𝒜 S)) :
    ((localizationHomeomorph 𝒜 S q :
      {p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) (p.asHomogeneousIdeal : Set A)}) :
      HomogeneousSpectrum 𝒜) = comap (Localization.gradedAlgebraMap 𝒜 S) q := rfl

end GradedLocalizationSpec

section GradedLocalizationAway

variable {ι σ A : Type*} [CommRing A] [AddCommGroup ι] [DecidableEq ι]
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- For a homogeneous element `f : A`, the range of `comap (Localization.gradedAlgebraMap 𝒜
(Submonoid.powers f))` is the basic open set `basicOpen 𝒜 f`. -/
theorem localizationAway_range {f : A} (hf : SetLike.IsHomogeneousElem 𝒜 f) :
    let _ : (Submonoid.powers f).IsHomogeneous 𝒜 := Submonoid.isHomogeneous_powers hf
    Set.range (comap (Localization.gradedAlgebraMap 𝒜 (Submonoid.powers f))) = basicOpen 𝒜 f := by
  dsimp only
  let _ : (Submonoid.powers f).IsHomogeneous 𝒜 := Submonoid.isHomogeneous_powers hf
  rw [localizationComap_range]
  ext p
  simp only [Set.mem_ofPred_eq, Set.disjoint_left, SetLike.mem_coe, mem_basicOpen]
  refine ⟨fun h hfmem ↦ h (Submonoid.mem_powers f) hfmem, fun hfnot _ ⟨n, hn⟩ hfn ↦
    hfnot (p.isPrime.mem_of_pow_mem n (by simpa [← hn] using hfn))⟩

/-- For a homogeneous element `f : A`, `comap` of `Localization.gradedAlgebraMap 𝒜
(Submonoid.powers f)` is an open embedding onto `basicOpen 𝒜 f`. -/
theorem localizationAway_isOpenEmbedding {f : A} (hf : SetLike.IsHomogeneousElem 𝒜 f) :
    let _ : (Submonoid.powers f).IsHomogeneous 𝒜 := Submonoid.isHomogeneous_powers hf
    IsOpenEmbedding (comap (Localization.gradedAlgebraMap 𝒜 (Submonoid.powers f))) := by
  dsimp only
  let _ : (Submonoid.powers f).IsHomogeneous 𝒜 := Submonoid.isHomogeneous_powers hf
  refine ⟨localizationComap_isEmbedding 𝒜 (Submonoid.powers f), ?_⟩
  rw [localizationAway_range 𝒜 hf]
  exact isOpen_basicOpen 𝒜 f

end GradedLocalizationAway

section HomogeneousPrimeLocalization

variable {ι σ A : Type*} [CommRing A] [AddCommGroup ι] [DecidableEq ι]
  [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

/-- The multiplicative submonoid of `𝒜`-homogeneous elements outside a homogeneous prime ideal
`p : HomogeneousSpectrum 𝒜`. -/
def homogeneousPrimeCompl (p : HomogeneousSpectrum 𝒜) : Submonoid A where
  carrier := {s : A | SetLike.IsHomogeneousElem 𝒜 s ∧ s ∉ p.asHomogeneousIdeal}
  one_mem' := ⟨⟨0, SetLike.one_mem_graded 𝒜⟩, fun h1 ↦
    p.isPrime.ne_top (p.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr h1)⟩
  mul_mem' := by
    rintro a b ⟨⟨i, hi⟩, ha⟩ ⟨⟨j, hj⟩, hb⟩
    exact ⟨⟨i + j, SetLike.mul_mem_graded hi hj⟩,
      fun hab ↦ (p.isPrime.mem_or_mem hab).elim ha hb⟩

@[simp, grind =]
theorem mem_homogeneousPrimeCompl_iff (p : HomogeneousSpectrum 𝒜) (s : A) :
    s ∈ p.homogeneousPrimeCompl ↔ SetLike.IsHomogeneousElem 𝒜 s ∧ s ∉ p.asHomogeneousIdeal :=
  Iff.rfl

/-- `p.homogeneousPrimeCompl` is an `𝒜`-homogeneous submonoid. -/
instance instIsHomogeneousHomogeneousPrimeCompl (p : HomogeneousSpectrum 𝒜) :
    p.homogeneousPrimeCompl.IsHomogeneous 𝒜 where
  isHomogeneousElem _ hs := hs.1

private lemma le_map_homogeneousPrimeCompl_of_ne_top (p : HomogeneousSpectrum 𝒜)
    {I : HomogeneousIdeal (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl)}
    (hI : I ≠ ⊤) :
    I ≤ p.asHomogeneousIdeal.map (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl) := by
  let M : HomogeneousIdeal (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) :=
    p.asHomogeneousIdeal.map (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl)
  have hI_ne : I.toIdeal ≠ ⊤ := (HomogeneousIdeal.eq_top_iff I).not.mp hI
  intro z hz
  classical
  rw [← DirectSum.sum_support_decompose (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) z]
  refine M.toIdeal.sum_mem fun i _ ↦ ?_
  have hzi : (DirectSum.decompose (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) z i :
      Localization p.homogeneousPrimeCompl) ∈ I.toIdeal := I.isHomogeneous i hz
  obtain ⟨d, a, s, ha, -, hzeq⟩ :=
    (Localization.mem_gradedSubmodule_iff 𝒜 p.homogeneousPrimeCompl i _).mp (SetLike.coe_mem _)
  rw [hzeq] at hzi ⊢
  have hap : a ∈ p.asHomogeneousIdeal := by
    by_contra hnot
    have haS : a ∈ p.homogeneousPrimeCompl := ⟨⟨i + d, ha⟩, hnot⟩
    have hmul1 : Localization.mk a s * Localization.mk (s : A) ⟨a, haS⟩ = 1 := by
      rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    have hunit : IsUnit (Localization.mk a s) := IsUnit.of_mul_eq_one _ hmul1
    exact hI_ne (I.toIdeal.eq_top_of_isUnit_mem hzi hunit)
  have hmk : Localization.mk a s =
      Localization.mk 1 s * algebraMap A (Localization p.homogeneousPrimeCompl) a := by
    change Localization.mk a s = Localization.mk 1 s * Localization.mk a 1
    rw [Localization.mk_mul, one_mul, mul_one]
  rw [hmk]
  exact M.toIdeal.mul_mem_left _ (Ideal.mem_map_of_mem _ hap)

/-- Localizing a group-graded commutative ring `(A, 𝒜)` at the homogeneous complement of a
homogeneous prime `p : HomogeneousSpectrum 𝒜` yields a graded-local ring
(`PaperLib.GradedRing.IsLocal`). -/
theorem isLocal_localization_homogeneousPrimeCompl (p : HomogeneousSpectrum 𝒜) :
    PaperLib.GradedRing.IsLocal (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) := by
  let M : HomogeneousIdeal (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) :=
    p.asHomogeneousIdeal.map (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl)
  have hdisj : Disjoint (p.homogeneousPrimeCompl : Set A) (p.asHomogeneousIdeal : Set A) :=
    Set.disjoint_left.mpr fun _ hs hp ↦ hs.2 hp
  have hM_prime : M.toIdeal.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint p.homogeneousPrimeCompl
      (Localization p.homogeneousPrimeCompl) p.asHomogeneousIdeal.toIdeal p.isPrime hdisj
  exact PaperLib.GradedRing.IsLocal.of_isGreatest_proper (M := M)
    ((HomogeneousIdeal.eq_top_iff M).not.mpr hM_prime.ne_top)
    fun _ hI ↦ le_map_homogeneousPrimeCompl_of_ne_top p hI

/-- The unique maximal homogeneous ideal of `Localization p.homogeneousPrimeCompl` is the extension
of `p.asHomogeneousIdeal`. -/
theorem maximalHomogeneousIdeal_localization_homogeneousPrimeCompl (p : HomogeneousSpectrum 𝒜) :
    let _ : PaperLib.GradedRing.IsLocal (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) :=
      isLocal_localization_homogeneousPrimeCompl p
    PaperLib.GradedRing.maximalHomogeneousIdeal
        (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) =
      p.asHomogeneousIdeal.map (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl) := by
  dsimp only
  let _ : PaperLib.GradedRing.IsLocal (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) :=
    isLocal_localization_homogeneousPrimeCompl p
  let M : HomogeneousIdeal (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) :=
    p.asHomogeneousIdeal.map (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl)
  have hdisj : Disjoint (p.homogeneousPrimeCompl : Set A) (p.asHomogeneousIdeal : Set A) :=
    Set.disjoint_left.mpr fun _ hs hp ↦ hs.2 hp
  have hM_ne : M ≠ ⊤ := (HomogeneousIdeal.eq_top_iff M).not.mpr
    (IsLocalization.isPrime_of_isPrime_disjoint p.homogeneousPrimeCompl
      (Localization p.homogeneousPrimeCompl) p.asHomogeneousIdeal.toIdeal p.isPrime hdisj).ne_top
  exact le_antisymm
    (le_map_homogeneousPrimeCompl_of_ne_top p
      (PaperLib.GradedRing.maximalHomogeneousIdeal_ne_top _))
    (PaperLib.GradedRing.le_maximalHomogeneousIdeal hM_ne)

/-- The range of `comap (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl)` is precisely the
set `{q : HomogeneousSpectrum 𝒜 | q ≤ p}` of generalizations of `p`. -/
theorem localizationAtPrime_range (p : HomogeneousSpectrum 𝒜) :
    Set.range (comap (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl)) =
      {q : HomogeneousSpectrum 𝒜 | q ≤ p} := by
  rw [localizationComap_range]
  ext q
  simp only [Set.mem_ofPred_eq, Set.disjoint_left, SetLike.mem_coe,
    mem_homogeneousPrimeCompl_iff, le_iff_asHomogeneousIdeal_le]
  refine ⟨fun h a ha ↦ ?_, fun hle s hs hsq ↦ hs.2 (hle hsq)⟩
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  refine p.asHomogeneousIdeal.toIdeal.sum_mem fun i _ ↦ by_contra fun hnot ↦
    h ⟨⟨i, SetLike.coe_mem _⟩, hnot⟩ (q.asHomogeneousIdeal.isHomogeneous i ha)

end HomogeneousPrimeLocalization

end HomogeneousSpectrum
