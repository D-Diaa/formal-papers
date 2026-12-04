module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.FormalCompletion
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Pullback

import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Formal Completion Base Change, Adic Formal-Spectrum Criteria, and Affine Fiber Products

Canonical ambient morphisms from formal completions and affine formal spectra to constant scheme
systems, the idempotence criterion for adicness, base change of formal completions, degree-one and
Nakayama adicness criteria, and affine adic fiber products via completed tensor products:

1. **Canonical ambient morphism `toOfScheme` and idempotence criterion**
   (`AlgebraicGeometry.Scheme.formalCompletion`): canonical morphism
   `toOfScheme X I : X.formalCompletion I ⟶ AdicThickeningSystem.ofScheme.obj X`, naturality along
   `formalCompletion.map`, compatibility with `botIso`, `specIso`, and `specKerIso`, the
   equivalence `IsAdicHom (toOfScheme X I) ↔ (∀ n, IsIso ((X.formalCompletion I).ι n)) ↔ I ^ 2 = I`,
   a nontrivial disconnected idempotent witness on `Spec (ℚ × ℚ)`, and a non-idempotent witness on
   `Spec ℤ`.
2. **Base change of formal completions along arbitrary scheme morphisms**
   (`AlgebraicGeometry.Scheme.formalCompletion`): canonical isomorphism
   `baseChangeIso g I : Y.formalCompletion (I.comap g) ≅ pullback (toOfScheme X I) (ofScheme.map g)`
   intertwining `map g le_rfl` and `toOfScheme Y (I.comap g)` with `pullback.fst` and
   `pullback.snd`, together with the cartesian square `isPullback_map_toOfScheme`.
3. **Degree-one, Nakayama, and fiber-product theorems for `spf` and `Spf`**
   (`TauCeti.AlgebraicGeometry.AdicThickeningSystem`, `TauCeti.AlgebraicGeometry.Spf`):
   degree-one reduction `IsAdicHom (spfMap φ hφ) ↔ I.map φ ⊔ J ^ 2 = J` for arbitrary commutative
   rings; Nakayama collapse `IsAdicHom (Spf.map φ hφ) ↔ A.ideal.map φ = B.ideal` for bundled
   complete adic rings paired with the sharpness counterexample on `ℚ → ℚ × ℚ`; affine scheme
   base change `spfBaseChangeIso` and `isPullback_spfMap_spfToSpec`; and completed tensor product
   `completedTensorAdicRing A B C`, ideal collapse `tensorIdeal_eq_map_includeLeft`, and fiber
   product `completedTensorPullbackIso` / `isPullback_completedTensor`.

## Main declarations
- `AlgebraicGeometry.Scheme.formalCompletion`: `toOfScheme`, `toOfScheme_def`, `toOfScheme_app`,
  `map_comp_toOfScheme`, `botIso_hom_eq_toOfScheme`, `congr`, `specIso_inv_toOfScheme`,
  `specIso_hom_spfToSpec`, `specKerIso`, `specKerIso_inv_toOfScheme`, `specKerIso_hom_spfToSpec`,
  `forall_isIso_ι_iff`, `isAdicHom_toOfScheme_iff_forall_isIso_ι`, `isAdicHom_toOfScheme_iff`,
  `isAdicHom_toOfScheme_tfae`, `prodIdempotentIdeal`, `prodIdempotentIdeal_def`,
  `prodIdempotentIdeal_sq`, `prodIdempotentIdeal_ne_bot`, `prodIdempotentIdealSheaf`,
  `prodIdempotentIdealSheaf_def`, `prodIdempotentIdealSheaf_ne_bot`,
  `isAdicHom_toOfScheme_prodIdempotentIdealSheaf`, `intTwoIdealSheaf`, `intTwoIdealSheaf_def`,
  `not_isAdicHom_toOfScheme_intTwoIdealSheaf`, `baseChangeIso`, `baseChangeIso_hom_fst`,
  `baseChangeIso_hom_snd`, `baseChangeIso_inv_map`, `baseChangeIso_inv_toOfScheme`,
  `isPullback_map_toOfScheme`.
- `TauCeti.AlgebraicGeometry.AdicThickeningSystem`: `forall_map_pow_succ_sup_pow_succ_eq_iff`,
  `isAdicHom_spfMap_iff_sup_sq_eq`, `isAdicHom_spfMap_of_map_eq`, `isAdicHom_spfMap_tfae`,
  `spfBaseChangeIso`, `spfBaseChangeIso_hom_fst`, `spfBaseChangeIso_hom_snd`,
  `spfBaseChangeIso_inv_spfMap`, `spfBaseChangeIso_inv_spfToSpec`, `isPullback_spfMap_spfToSpec`.
- `TauCeti.AlgebraicGeometry.Spf`: `isAdicHom_map_iff_sup_sq_eq`, `isAdicHom_map_iff_map_eq`,
  `isAdicHom_map_tfae`, `isAdicHom_spfMap_rat_prod_and_map_ne`, `tensorIdeal`, `tensorIdeal_def`,
  `tensorIdeal_fg`, `completedTensorAdicRing`, `le_comap_completedTensor_inl`,
  `le_comap_completedTensor_inr`, `completedTensorInlMap`, `completedTensorInrMap`,
  `completedTensorInlMap_def`, `completedTensorInrMap_def`, `completedTensorInlMap_app`,
  `completedTensorInrMap_app`, `completedTensorInlMap_comp_map`, `tensorIdeal_eq_map_includeLeft`,
  `completedTensorPullbackIso`, `completedTensorPullbackIso_hom_fst`,
  `completedTensorPullbackIso_hom_snd`, `completedTensorPullbackIso_inv_inlMap`,
  `completedTensorPullbackIso_inv_inrMap`, `isPullback_completedTensor`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct

universe u

private lemma isIso_pullbackLift_of_isPullback {C : Type*} [Category C] {W X Y Z : C}
    {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g]
    (h : IsPullback fst snd f g) :
    IsIso (Limits.pullback.lift fst snd h.w) := by
  have heq : Limits.pullback.lift fst snd h.w = h.isoPullback.hom :=
    Limits.pullback.hom_ext (by simp) (by simp)
  rw [heq]; infer_instance

private lemma ofIdealTop_map_ΓSpecIso_inv_injective {R : Type u} [CommRing R] :
    Function.Injective (fun K : Ideal R ↦
      Scheme.IdealSheafData.ofIdealTop (K.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) := by
  intro K₁ K₂ hK
  have hK' : K₁.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom =
      K₂.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    simpa using congrArg Scheme.IdealSheafData.equivOfIsAffine hK
  have hbij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  have hc := congrArg (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) hK'
  rwa [Ideal.comap_map_of_bijective _ hbij, Ideal.comap_map_of_bijective _ hbij] at hc

/-! ### Canonical ambient morphism, idempotence criterion, and base change of formal completions -/

namespace AlgebraicGeometry.Scheme.formalCompletion

open IdealSheafData

section AmbientMorphism
variable (X : Scheme.{u}) (I : X.IdealSheafData)

/-- Explicit structural unfolding of `formalCompletion.toOfScheme`. -/
theorem toOfScheme_def : toOfScheme X I =
    { app := fun n ↦ toScheme X I n
      naturality := fun n ↦ (ι_toScheme X I n).trans (Category.comp_id _).symm } := by
  ext n; exact toOfScheme_app X I n

/-- For the bottom ideal sheaf `⊥`, the canonical isomorphism `botIso X` has forward morphism
`toOfScheme X ⊥`. -/
theorem botIso_hom_eq_toOfScheme : (botIso X).hom = toOfScheme X ⊥ :=
  botIso_hom X

end AmbientMorphism

section NaturalityAndAffine

/-- Functoriality of `toOfScheme`: for any `f : X ⟶ Y` with `I.comap f ≤ J`, the induced morphism
`map f hf` commutes with the canonical ambient morphisms to the constant scheme systems. -/
@[reassoc] theorem map_comp_toOfScheme {X Y : Scheme.{u}}
    {I : Y.IdealSheafData} {J : X.IdealSheafData}
    (f : X ⟶ Y) (hf : I.comap f ≤ J) :
    map f hf ≫ toOfScheme Y I = toOfScheme X J ≫ AdicThickeningSystem.ofScheme.map f :=
  map_toOfScheme f hf

/-- Congruence isomorphism of formal completions along equal ideal sheaves on the same scheme. -/
noncomputable def congr {X : Scheme.{u}} {I₁ I₂ : X.IdealSheafData} (h : I₁ = I₂) :
    X.formalCompletion I₁ ≅ X.formalCompletion I₂ where
  hom := map (𝟙 X) (by rw [comap_id, h])
  inv := map (𝟙 X) (by rw [comap_id, h])
  hom_inv_id := by
    ext n; rw [← cancel_mono (toScheme X I₁ n), AdicThickeningSystem.comp_app, Category.assoc,
      map_app_toScheme, Category.comp_id, map_app_toScheme, Category.comp_id,
      AdicThickeningSystem.id_app, Category.id_comp]
  inv_hom_id := by
    ext n; rw [← cancel_mono (toScheme X I₂ n), AdicThickeningSystem.comp_app, Category.assoc,
      map_app_toScheme, Category.comp_id, map_app_toScheme, Category.comp_id,
      AdicThickeningSystem.id_app, Category.id_comp]

@[reassoc (attr := simp)] theorem congr_hom_toOfScheme {X : Scheme.{u}}
    {I₁ I₂ : X.IdealSheafData} (h : I₁ = I₂) :
    (congr h).hom ≫ toOfScheme X I₂ = toOfScheme X I₁ := by
  rw [congr, map_comp_toOfScheme, CategoryTheory.Functor.map_id, Category.comp_id]

@[reassoc (attr := simp)] theorem congr_inv_toOfScheme {X : Scheme.{u}}
    {I₁ I₂ : X.IdealSheafData} (h : I₁ = I₂) :
    (congr h).inv ≫ toOfScheme X I₁ = toOfScheme X I₂ := by
  rw [congr, map_comp_toOfScheme, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Forward affine compatibility of `specIso J` with `toOfScheme` and `spfToSpec J`. -/
@[reassoc (attr := simp)] theorem specIso_hom_spfToSpec {R : Type u} [CommRing R] (J : Ideal R) :
    (specIso J).hom ≫ AdicThickeningSystem.spfToSpec J =
      toOfScheme (Spec (CommRingCat.of R))
        (ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) := by
  rw [← specIso_inv_toOfScheme J, Iso.hom_inv_id_assoc]

private lemma ker_Spec_map_quotientMk_eq {R : Type u} [CommRing R] (J : Ideal R) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker =
      ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) := by
  rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]

/-- Affine identification of the formal completion of `Spec R` along the kernel ideal sheaf of
`Spec (R ⧸ J) ⟶ Spec R` with `AdicThickeningSystem.spf J`. -/
noncomputable def specKerIso {R : Type u} [CommRing R] (J : Ideal R) :
    (Spec (CommRingCat.of R)).formalCompletion
        (Scheme.Hom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))) ≅
      AdicThickeningSystem.spf J :=
  congr (ker_Spec_map_quotientMk_eq J) ≪≫ specIso J

/-- Under `specKerIso J`, the canonical ambient morphism `toOfScheme` along
`ker (Spec (R ⧸ J) ⟶ Spec R)` identifies with `AdicThickeningSystem.spfToSpec J`. -/
@[reassoc (attr := simp)] theorem specKerIso_inv_toOfScheme {R : Type u} [CommRing R]
    (J : Ideal R) :
    (specKerIso J).inv ≫
      toOfScheme (Spec (CommRingCat.of R))
        (Scheme.Hom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))) =
      AdicThickeningSystem.spfToSpec J := by
  rw [specKerIso, Iso.trans_inv, Category.assoc, congr_inv_toOfScheme, specIso_inv_toOfScheme]

/-- Forward compatibility of `specKerIso J` with `spfToSpec J` and `toOfScheme`. -/
@[reassoc (attr := simp)] theorem specKerIso_hom_spfToSpec {R : Type u} [CommRing R]
    (J : Ideal R) :
    (specKerIso J).hom ≫ AdicThickeningSystem.spfToSpec J =
      toOfScheme (Spec (CommRingCat.of R))
        (Scheme.Hom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))) := by
  rw [← specKerIso_inv_toOfScheme J, Iso.hom_inv_id_assoc]

end NaturalityAndAffine

section IdempotenceCriterion

private lemma pow_succ_eq_self_of_sq_eq_self {M : Type*} [Monoid M] {x : M} (h : x ^ 2 = x) :
    ∀ n : ℕ, x ^ (n + 1) = x
  | 0 => pow_one x
  | n + 1 => by rw [pow_succ, pow_succ_eq_self_of_sq_eq_self h n, ← sq, h]

/-- Every transition morphism of `X.formalCompletion I` is an isomorphism if and only if the ideal
sheaf `I` is idempotent (`I ^ 2 = I`). -/
theorem forall_isIso_ι_iff (X : Scheme.{u}) (I : X.IdealSheafData) :
    (∀ n : ℕ, IsIso ((X.formalCompletion I).ι n)) ↔ I ^ 2 = I := by
  constructor
  · intro h
    refine le_antisymm (fun U ↦ ?_) ?_
    · rw [sq, ideal_mul, Pi.mul_apply]; exact Ideal.mul_le_left
    · have hker : ((X.formalCompletion I).ι 0).ker = ⊥ :=
        @Scheme.Hom.ker_eq_bot_of_isIso _ _ ((X.formalCompletion I).ι 0) (h 0)
      rw [ker_ι, pow_one] at hker
      have hmap : (I.comap (toScheme X I 1)).map (toScheme X I 1) =
          (⊥ : ((X.formalCompletion I).X 1).IdealSheafData).map (toScheme X I 1) :=
        congrArg (fun K : ((X.formalCompletion I).X 1).IdealSheafData ↦ K.map (toScheme X I 1)) hker
      rw [map_comap_of_isClosedImmersion, map_bot, ker_toScheme] at hmap
      exact le_sup_left.trans_eq hmap
  · intro h n
    rw [IsClosedImmersion.isIso_iff_ker_eq_bot, ker_ι]
    have hker : (toScheme X I (n + 1)).ker = I ^ (n + 1) := by
      rw [ker_toScheme, pow_succ_eq_self_of_sq_eq_self h (n + 1),
        pow_succ_eq_self_of_sq_eq_self h n]
    rw [← hker, Scheme.Hom.comap_ker_self]

/-- The canonical ambient morphism `toOfScheme X I` is adic if and only if every transition
morphism `(X.formalCompletion I).ι n` is an isomorphism. -/
theorem isAdicHom_toOfScheme_iff_forall_isIso_ι (X : Scheme.{u}) (I : X.IdealSheafData) :
    AdicThickeningSystem.IsAdicHom (toOfScheme X I) ↔
      ∀ n : ℕ, IsIso ((X.formalCompletion I).ι n) := by
  rw [AdicThickeningSystem.isAdicHom_iff_ker_comap]
  refine forall_congr' fun n ↦ ?_
  have hbot : ((AdicThickeningSystem.ofScheme.obj X).ι n).ker = ⊥ := by
    rw [AdicThickeningSystem.ofScheme_obj_ι]; exact Scheme.Hom.ker_eq_bot_of_isIso (𝟙 X)
  rw [hbot, comap_bot, eq_comm, IsClosedImmersion.isIso_iff_ker_eq_bot]

/-- **Idempotence criterion for `toOfScheme`.** The canonical ambient morphism
`toOfScheme X I : X.formalCompletion I ⟶ AdicThickeningSystem.ofScheme.obj X` is adic if and only
if `I ^ 2 = I`. -/
theorem isAdicHom_toOfScheme_iff (X : Scheme.{u}) (I : X.IdealSheafData) :
    AdicThickeningSystem.IsAdicHom (toOfScheme X I) ↔ I ^ 2 = I :=
  (isAdicHom_toOfScheme_iff_forall_isIso_ι X I).trans (forall_isIso_ι_iff X I)

/-- Three-way equivalence of adicness of `toOfScheme X I`, constancy of `X.formalCompletion I`
(all transitions are isomorphisms), and idempotence `I ^ 2 = I`. -/
theorem isAdicHom_toOfScheme_tfae (X : Scheme.{u}) (I : X.IdealSheafData) :
    [AdicThickeningSystem.IsAdicHom (toOfScheme X I),
      ∀ n : ℕ, IsIso ((X.formalCompletion I).ι n), I ^ 2 = I].TFAE := by
  tfae_have 1 ↔ 2 := isAdicHom_toOfScheme_iff_forall_isIso_ι X I
  tfae_have 2 ↔ 3 := forall_isIso_ι_iff X I
  tfae_finish

/-- The principal idempotent ideal `ℚ × {0}` generated by `(1, 0)` in the product ring `ℚ × ℚ`. -/
@[expose] def prodIdempotentIdeal : Ideal (ℚ × ℚ) :=
  Ideal.span ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ))

/-- Explicit structural unfolding of `prodIdempotentIdeal`. -/
theorem prodIdempotentIdeal_def :
    prodIdempotentIdeal = Ideal.span ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ)) := rfl

@[simp, grind =]
theorem prodIdempotentIdeal_sq : prodIdempotentIdeal ^ 2 = prodIdempotentIdeal := by
  have he : (((1 : ℚ), (0 : ℚ)) : ℚ × ℚ) * ((1, 0) : ℚ × ℚ) = (1, 0) := by ext <;> norm_num
  rw [prodIdempotentIdeal, sq, Ideal.span_singleton_mul_span_singleton, he]

/-- The idempotent ideal `ℚ × {0}` in `ℚ × ℚ` is nonzero. -/
theorem prodIdempotentIdeal_ne_bot : prodIdempotentIdeal ≠ ⊥ := by
  intro h
  have hmem : (((1 : ℚ), (0 : ℚ)) : ℚ × ℚ) ∈ (⊥ : Ideal (ℚ × ℚ)) :=
    h ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

/-- The quasi-coherent ideal sheaf on `Spec (ℚ × ℚ)` cut out by `prodIdempotentIdeal`. -/
@[expose] noncomputable def prodIdempotentIdealSheaf :
    (Spec (CommRingCat.of (ℚ × ℚ))).IdealSheafData :=
  Scheme.Hom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk prodIdempotentIdeal)))

/-- Explicit structural unfolding of `prodIdempotentIdealSheaf`. -/
theorem prodIdempotentIdealSheaf_def : prodIdempotentIdealSheaf =
    Scheme.Hom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk prodIdempotentIdeal))) := rfl

/-- On `Spec (ℚ × ℚ)`, the idempotent ideal sheaf corresponding to `ℚ × {0}` is nonzero. -/
theorem prodIdempotentIdealSheaf_ne_bot : prodIdempotentIdealSheaf ≠ ⊥ := by
  intro h
  have hbot : (⊥ : (Spec (CommRingCat.of (ℚ × ℚ))).IdealSheafData) =
      ofIdealTop ((⊥ : Ideal (ℚ × ℚ)).map (Scheme.ΓSpecIso (CommRingCat.of (ℚ × ℚ))).inv.hom) := by
    rw [← ker_Spec_map_quotientMk_eq (⊥ : Ideal (ℚ × ℚ))]
    have hmk : CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal (ℚ × ℚ))) =
        (RingEquiv.quotientBot (ℚ × ℚ)).symm.toCommRingCatIso.hom :=
      CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
    rw [hmk]; exact (Scheme.Hom.ker_eq_bot_of_isIso _).symm
  rw [prodIdempotentIdealSheaf, ker_Spec_map_quotientMk_eq, hbot] at h
  exact prodIdempotentIdeal_ne_bot (ofIdealTop_map_ΓSpecIso_inv_injective h)

/-- Non-trivial positive witness: on `Spec (ℚ × ℚ)`, the nonzero idempotent ideal sheaf cut out by
`ℚ × {0}` has an adic canonical ambient morphism `toOfScheme`. -/
theorem isAdicHom_toOfScheme_prodIdempotentIdealSheaf :
    AdicThickeningSystem.IsAdicHom
      (toOfScheme (Spec (CommRingCat.of (ℚ × ℚ))) prodIdempotentIdealSheaf) := by
  rw [isAdicHom_toOfScheme_iff, prodIdempotentIdealSheaf, ker_Spec_map_quotientMk_eq,
    ← ofIdealTop_pow, ← Ideal.map_pow, prodIdempotentIdeal_sq]

/-- The quasi-coherent ideal sheaf on `Spec ℤ` cut out by `(2) ⊆ ℤ`. -/
@[expose] noncomputable def intTwoIdealSheaf : (Spec (CommRingCat.of ℤ)).IdealSheafData :=
  Scheme.Hom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}))))

/-- Explicit structural unfolding of `intTwoIdealSheaf`. -/
theorem intTwoIdealSheaf_def : intTwoIdealSheaf =
    Scheme.Hom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})))) := rfl

/-- Non-trivial negative witness: on `Spec ℤ`, the ideal sheaf cut out by `(2)` does not satisfy
`IsAdicHom (toOfScheme _ intTwoIdealSheaf)`. -/
theorem not_isAdicHom_toOfScheme_intTwoIdealSheaf :
    ¬ AdicThickeningSystem.IsAdicHom (toOfScheme (Spec (CommRingCat.of ℤ)) intTwoIdealSheaf) := by
  rw [isAdicHom_toOfScheme_iff, intTwoIdealSheaf, ker_Spec_map_quotientMk_eq, ← ofIdealTop_pow,
    ← Ideal.map_pow]
  intro h
  have hc := ofIdealTop_map_ΓSpecIso_inv_injective h
  rw [sq, Ideal.span_singleton_mul_span_singleton] at hc
  have hmem : (2 : ℤ) ∈ Ideal.span ({((2 : ℤ) * 2)} : Set ℤ) :=
    hc ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨k, hk⟩; omega

end IdempotenceCriterion

section BaseChange
variable {X Y : Scheme.{u}}

private lemma isPullback_map_app_toScheme (g : Y ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    IsPullback ((map g (le_rfl : I.comap g ≤ I.comap g)).app n)
      ((toOfScheme Y (I.comap g)).app n) ((toOfScheme X I).app n)
      ((AdicThickeningSystem.ofScheme.map g).app n) := by
  rw [toOfScheme_app, toOfScheme_app, AdicThickeningSystem.ofScheme_map_app]
  exact (isPullback_of_isClosedImmersion (toScheme Y (I.comap g) n) (toScheme X I n)
    ((map g le_rfl).app n) g (map_app_toScheme g le_rfl n).symm
    (by rw [ker_toScheme, ker_toScheme, comap_pow])).flip

private lemma isIso_baseChangeLift (g : Y ⟶ X) (I : X.IdealSheafData) :
    IsIso (AdicThickeningSystem.pullback.lift
      (map g (le_rfl : I.comap g ≤ I.comap g)) (toOfScheme Y (I.comap g))
      (map_comp_toOfScheme g le_rfl)) := by
  rw [AdicThickeningSystem.isIso_iff_forall_isIso_app]; intro n
  rw [AdicThickeningSystem.pullback.lift_app]
  exact isIso_pullbackLift_of_isPullback (isPullback_map_app_toScheme g I n)

/-- **Base change of formal completions.** For any morphism of schemes `g : Y ⟶ X` and any ideal
sheaf `I` on `X`, the formal completion of `Y` along `I.comap g` is canonically isomorphic to the
fiber product of `toOfScheme X I` and `AdicThickeningSystem.ofScheme.map g` in
`AdicThickeningSystem`. -/
noncomputable def baseChangeIso (g : Y ⟶ X) (I : X.IdealSheafData) :
    Y.formalCompletion (I.comap g) ≅
      AdicThickeningSystem.pullback (toOfScheme X I) (AdicThickeningSystem.ofScheme.map g) := by
  exact @asIso _ _ _ _
    (AdicThickeningSystem.pullback.lift (map g le_rfl) (toOfScheme Y (I.comap g))
      (map_comp_toOfScheme g le_rfl)) (isIso_baseChangeLift g I)

@[reassoc (attr := simp)] theorem baseChangeIso_hom_fst (g : Y ⟶ X) (I : X.IdealSheafData) :
    (baseChangeIso g I).hom ≫
      AdicThickeningSystem.pullback.fst (toOfScheme X I) (AdicThickeningSystem.ofScheme.map g) =
      map g le_rfl := by exact AdicThickeningSystem.pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem baseChangeIso_hom_snd (g : Y ⟶ X) (I : X.IdealSheafData) :
    (baseChangeIso g I).hom ≫
      AdicThickeningSystem.pullback.snd (toOfScheme X I) (AdicThickeningSystem.ofScheme.map g) =
      toOfScheme Y (I.comap g) := by exact AdicThickeningSystem.pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem baseChangeIso_inv_map (g : Y ⟶ X) (I : X.IdealSheafData) :
    (baseChangeIso g I).inv ≫ map g le_rfl =
      AdicThickeningSystem.pullback.fst (toOfScheme X I) (AdicThickeningSystem.ofScheme.map g) := by
  rw [← baseChangeIso_hom_fst g I, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)] theorem baseChangeIso_inv_toOfScheme (g : Y ⟶ X) (I : X.IdealSheafData) :
    (baseChangeIso g I).inv ≫ toOfScheme Y (I.comap g) =
      AdicThickeningSystem.pullback.snd (toOfScheme X I) (AdicThickeningSystem.ofScheme.map g) := by
  rw [← baseChangeIso_hom_snd g I, Iso.inv_hom_id_assoc]

/-- For any morphism of schemes `g : Y ⟶ X` and ideal sheaf `I` on `X`, the naturality square of
`toOfScheme` along `g` is a cartesian square in `AdicThickeningSystem`. -/
theorem isPullback_map_toOfScheme (g : Y ⟶ X) (I : X.IdealSheafData) :
    IsPullback (map g (le_rfl : I.comap g ≤ I.comap g)) (toOfScheme Y (I.comap g))
      (toOfScheme X I) (AdicThickeningSystem.ofScheme.map g) :=
  IsPullback.of_iso (AdicThickeningSystem.isPullback_pullback (toOfScheme X I)
    (AdicThickeningSystem.ofScheme.map g))
    (baseChangeIso g I).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end BaseChange

end AlgebraicGeometry.Scheme.formalCompletion

/-! ### Degree-one criterion and affine scheme base change for `AdicThickeningSystem.spf` -/

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem

section DegreeOneAndBaseChange
variable {R S : Type u} [CommRing R] [CommRing S]

private lemma pow_succ_sup_pow_succ_eq_of_sup_sq_eq {K J : Ideal S} (hKJ : K ≤ J)
    (h0 : K ⊔ J ^ 2 = J) : ∀ n : ℕ, K ^ (n + 1) ⊔ J ^ (n + 2) = J ^ (n + 1)
  | 0 => by rw [Nat.zero_add, Nat.zero_add, pow_one, pow_one]; exact h0
  | n + 1 => by
    have ih := pow_succ_sup_pow_succ_eq_of_sup_sq_eq hKJ h0 n
    refine le_antisymm
      (sup_le (Ideal.pow_right_mono hKJ (n + 2)) (Ideal.pow_le_pow_right (Nat.le_succ (n + 2)))) ?_
    calc
      J ^ (n + 2) = J ^ (n + 1) * J := pow_succ J (n + 1)
      _ = (K ^ (n + 1) ⊔ J ^ (n + 2)) * (K ⊔ J ^ 2) := by rw [ih, h0]
      _ = K ^ (n + 1) * K ⊔ K ^ (n + 1) * J ^ 2 ⊔ (J ^ (n + 2) * K ⊔ J ^ (n + 2) * J ^ 2) := by
          rw [← Ideal.add_eq_sup, ← Ideal.add_eq_sup, add_mul, mul_add, mul_add]
          simp only [Ideal.add_eq_sup]
      _ ≤ K ^ (n + 2) ⊔ J ^ (n + 3) := by
        have h1 : K ^ (n + 1) * K ≤ K ^ (n + 2) ⊔ J ^ (n + 3) := by
          rw [← pow_succ K (n + 1)]; exact le_sup_left
        have h2 : K ^ (n + 1) * J ^ 2 ≤ K ^ (n + 2) ⊔ J ^ (n + 3) :=
          (Ideal.mul_mono_left (Ideal.pow_right_mono hKJ (n + 1))).trans
            ((pow_add J (n + 1) 2).symm.le.trans le_sup_right)
        have h3 : J ^ (n + 2) * K ≤ K ^ (n + 2) ⊔ J ^ (n + 3) :=
          (Ideal.mul_mono_right hKJ).trans ((pow_succ J (n + 2)).symm.le.trans le_sup_right)
        have h4 : J ^ (n + 2) * J ^ 2 ≤ K ^ (n + 2) ⊔ J ^ (n + 3) := by
          rw [← pow_add J (n + 2) 2]
          exact (Ideal.pow_le_pow_right (by omega : n + 3 ≤ n + 2 + 2)).trans le_sup_right
        exact sup_le (sup_le h1 h2) (sup_le h3 h4)

/-- **Degree-one ideal reduction.** For any ring homomorphism `φ : R →+* S` and ideals `I ⊆ R`,
`J ⊆ S` with `I ≤ J.comap φ`, the tower of equalities
`(I ^ (n + 1)).map φ ⊔ J ^ (n + 2) = J ^ (n + 1)` holds for all `n : ℕ` if and only if the
degree-one equality `I.map φ ⊔ J ^ 2 = J` holds. -/
theorem forall_map_pow_succ_sup_pow_succ_eq_iff {I : Ideal R} {J : Ideal S} (φ : R →+* S)
    (hφ : I ≤ J.comap φ) :
    (∀ n : ℕ, (I ^ (n + 1)).map φ ⊔ J ^ (n + 2) = J ^ (n + 1)) ↔ I.map φ ⊔ J ^ 2 = J := by
  constructor
  · intro h; have h0 := h 0; rwa [Nat.zero_add, Nat.zero_add, pow_one, pow_one] at h0
  · intro h n; rw [Ideal.map_pow]
    exact pow_succ_sup_pow_succ_eq_of_sup_sq_eq (Ideal.map_le_iff_le_comap.mpr hφ) h n

/-- **Degree-one criterion for `spfMap`.** For arbitrary commutative rings `R` and `S` and ideals
`I ≤ J.comap φ`, the induced morphism `spfMap φ hφ : spf J ⟶ spf I` is adic if and only if
`I.map φ ⊔ J ^ 2 = J`. -/
theorem isAdicHom_spfMap_iff_sup_sq_eq {I : Ideal R} {J : Ideal S} (φ : R →+* S)
    (hφ : I ≤ J.comap φ) : IsAdicHom (spfMap φ hφ) ↔ I.map φ ⊔ J ^ 2 = J :=
  (isAdicHom_spfMap_iff φ hφ).trans (forall_map_pow_succ_sup_pow_succ_eq_iff φ hφ)

/-- Whenever `I.map φ = J`, the induced morphism `spfMap φ hφ : spf J ⟶ spf I` is adic. -/
theorem isAdicHom_spfMap_of_map_eq {I : Ideal R} {J : Ideal S} (φ : R →+* S)
    (hφ : I ≤ J.comap φ) (h : I.map φ = J) : IsAdicHom (spfMap φ hφ) := by
  rw [isAdicHom_spfMap_iff_sup_sq_eq, h, sup_eq_left]; exact Ideal.pow_le_self two_ne_zero

/-- Three-way equivalence of adicness of `spfMap φ hφ`, all-level ideal identities, and the
degree-one identity `I.map φ ⊔ J ^ 2 = J` for arbitrary commutative rings. -/
theorem isAdicHom_spfMap_tfae {I : Ideal R} {J : Ideal S} (φ : R →+* S) (hφ : I ≤ J.comap φ) :
    [IsAdicHom (spfMap φ hφ),
      ∀ n : ℕ, (I ^ (n + 1)).map φ ⊔ J ^ (n + 2) = J ^ (n + 1),
      I.map φ ⊔ J ^ 2 = J].TFAE := by
  tfae_have 1 ↔ 2 := isAdicHom_spfMap_iff φ hφ
  tfae_have 2 ↔ 3 := forall_map_pow_succ_sup_pow_succ_eq_iff φ hφ
  tfae_finish

private lemma isPullback_spfMap_app_spfToSpec (φ : R →+* S) (I : Ideal R) (n : ℕ) :
    IsPullback ((spfMap φ (Ideal.le_comap_map : I ≤ (I.map φ).comap φ)).app n)
      ((spfToSpec (I.map φ)).app n) ((spfToSpec I).app n)
      ((ofScheme.map (Spec.map (CommRingCat.ofHom φ))).app n) := by
  have hclI : IsClosedImmersion ((spfToSpec I).app n) := by
    rw [spfToSpec_app]; exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hclJ : IsClosedImmersion ((spfToSpec (I.map φ)).app n) := by
    rw [spfToSpec_app]; exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hw : (spfToSpec (I.map φ)).app n ≫ (ofScheme.map (Spec.map (CommRingCat.ofHom φ))).app n =
      (spfMap φ (Ideal.le_comap_map : I ≤ (I.map φ).comap φ)).app n ≫ (spfToSpec I).app n :=
    congrArg (fun k ↦ k.app n) (spfMap_spfToSpec (I := I) (J := I.map φ) φ Ideal.le_comap_map).symm
  have hker : ((spfToSpec I).app n).ker.comap
        ((ofScheme.map (Spec.map (CommRingCat.ofHom φ))).app n) =
      ((spfToSpec (I.map φ)).app n).ker := by
    have hk1 : ((spfToSpec I).app n).ker.comap
          ((ofScheme.map (Spec.map (CommRingCat.ofHom φ))).app n) =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))).ker.comap
          (Spec.map (CommRingCat.ofHom φ)) :=
      congrArg₂ Scheme.IdealSheafData.comap (congrArg Scheme.Hom.ker (spfToSpec_app I n))
        (ofScheme_map_app (Spec.map (CommRingCat.ofHom φ)) n)
    have hk2 : ((spfToSpec (I.map φ)).app n).ker =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ ^ (n + 1))))).ker :=
      congrArg Scheme.Hom.ker (spfToSpec_app (I.map φ) n)
    rw [hk1, hk2, Scheme.Hom.ker_Spec_map, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom,
      CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.mk_ker,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom, Ideal.map_pow]
  exact (isPullback_of_isClosedImmersion ((spfToSpec (I.map φ)).app n) ((spfToSpec I).app n)
    ((spfMap φ Ideal.le_comap_map).app n)
    ((ofScheme.map (Spec.map (CommRingCat.ofHom φ))).app n) hw hker).flip

private lemma isIso_spfBaseChangeLift (φ : R →+* S) (I : Ideal R) :
    IsIso (pullback.lift (spfMap φ (Ideal.le_comap_map : I ≤ (I.map φ).comap φ))
      (spfToSpec (I.map φ)) (spfMap_spfToSpec φ Ideal.le_comap_map)) := by
  rw [isIso_iff_forall_isIso_app]; intro n; rw [pullback.lift_app]
  exact isIso_pullbackLift_of_isPullback (isPullback_spfMap_app_spfToSpec φ I n)

/-- **Affine scheme base change of `spf`.** For any ring homomorphism `φ : R →+* S` and ideal
`I : Ideal R`, `spf (I.map φ)` is canonically isomorphic to the fiber product of `spfToSpec I` and
`ofScheme.map (Spec.map (CommRingCat.ofHom φ))` in `AdicThickeningSystem`. -/
noncomputable def spfBaseChangeIso (φ : R →+* S) (I : Ideal R) :
    spf (I.map φ) ≅
      pullback (spfToSpec I) (ofScheme.map (Spec.map (CommRingCat.ofHom φ))) := by
  exact @asIso _ _ _ _
    (pullback.lift (spfMap φ Ideal.le_comap_map) (spfToSpec (I.map φ))
      (spfMap_spfToSpec φ Ideal.le_comap_map)) (isIso_spfBaseChangeLift φ I)

@[reassoc (attr := simp)] theorem spfBaseChangeIso_hom_fst (φ : R →+* S) (I : Ideal R) :
    (spfBaseChangeIso φ I).hom ≫
      pullback.fst (spfToSpec I) (ofScheme.map (Spec.map (CommRingCat.ofHom φ))) =
      spfMap φ Ideal.le_comap_map := by exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem spfBaseChangeIso_hom_snd (φ : R →+* S) (I : Ideal R) :
    (spfBaseChangeIso φ I).hom ≫
      pullback.snd (spfToSpec I) (ofScheme.map (Spec.map (CommRingCat.ofHom φ))) =
      spfToSpec (I.map φ) := by exact pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem spfBaseChangeIso_inv_spfMap (φ : R →+* S) (I : Ideal R) :
    (spfBaseChangeIso φ I).inv ≫ spfMap φ Ideal.le_comap_map =
      pullback.fst (spfToSpec I) (ofScheme.map (Spec.map (CommRingCat.ofHom φ))) := by
  rw [← spfBaseChangeIso_hom_fst φ I, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)] theorem spfBaseChangeIso_inv_spfToSpec (φ : R →+* S) (I : Ideal R) :
    (spfBaseChangeIso φ I).inv ≫ spfToSpec (I.map φ) =
      pullback.snd (spfToSpec I) (ofScheme.map (Spec.map (CommRingCat.ofHom φ))) := by
  rw [← spfBaseChangeIso_hom_snd φ I, Iso.inv_hom_id_assoc]

/-- The naturality square of `spfToSpec` along `Spec.map (CommRingCat.ofHom φ)` for the extended
ideal `I.map φ` is cartesian in `AdicThickeningSystem`. -/
theorem isPullback_spfMap_spfToSpec (φ : R →+* S) (I : Ideal R) :
    IsPullback (spfMap φ (Ideal.le_comap_map : I ≤ (I.map φ).comap φ)) (spfToSpec (I.map φ))
      (spfToSpec I) (ofScheme.map (Spec.map (CommRingCat.ofHom φ))) :=
  IsPullback.of_iso
    (isPullback_pullback (spfToSpec I) (ofScheme.map (Spec.map (CommRingCat.ofHom φ))))
    (spfBaseChangeIso φ I).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end DegreeOneAndBaseChange

end TauCeti.AlgebraicGeometry.AdicThickeningSystem

/-! ### Nakayama collapse and affine fiber products for `TauCeti.AlgebraicGeometry.Spf` -/

namespace TauCeti.AlgebraicGeometry.Spf

section Nakayama

/-- Degree-one characterization of adic morphisms between formal spectra of bundled `AdicRing`s. -/
theorem isAdicHom_map_iff_sup_sq_eq {A B : AdicRing.{u}} (φ : A.carrier →+* B.carrier)
    (hφ : A.ideal ≤ B.ideal.comap φ) :
    AdicThickeningSystem.IsAdicHom (map φ hφ) ↔ A.ideal.map φ ⊔ B.ideal ^ 2 = B.ideal :=
  (isAdicHom_map_iff φ hφ).trans
    (AdicThickeningSystem.forall_map_pow_succ_sup_pow_succ_eq_iff φ hφ)

/-- **Nakayama collapse for bundled `AdicRing`s.** For complete separated adic rings `A` and `B`
with finitely generated ideals of definition and `φ : A.carrier →+* B.carrier` satisfying
`A.ideal ≤ B.ideal.comap φ`, the induced morphism `Spf.map φ hφ : Spf B ⟶ Spf A` is adic if and
only if `A.ideal.map φ = B.ideal`. -/
theorem isAdicHom_map_iff_map_eq {A B : AdicRing.{u}} (φ : A.carrier →+* B.carrier)
    (hφ : A.ideal ≤ B.ideal.comap φ) :
    AdicThickeningSystem.IsAdicHom (map φ hφ) ↔ A.ideal.map φ = B.ideal := by
  rw [isAdicHom_map_iff_sup_sq_eq]
  refine ⟨fun h ↦ le_antisymm (Ideal.map_le_iff_le_comap.mpr hφ) ?_, fun h ↦ ?_⟩
  · have hsmul : B.ideal ≤ A.ideal.map φ ⊔ B.ideal • B.ideal := by rw [smul_eq_mul, ← sq, h]
    exact Submodule.le_of_le_smul_of_le_jacobson B.fg (IsAdicComplete.le_jacobson (I := B.ideal))
      hsmul
  · rw [h, sup_eq_left]; exact Ideal.pow_le_self two_ne_zero

/-- Four-way equivalence for adicness of `Spf.map φ hφ : Spf B ⟶ Spf A` between bundled complete
adic rings of finite ideal type. -/
theorem isAdicHom_map_tfae {A B : AdicRing.{u}} (φ : A.carrier →+* B.carrier)
    (hφ : A.ideal ≤ B.ideal.comap φ) :
    [AdicThickeningSystem.IsAdicHom (map φ hφ),
      ∀ n : ℕ, (A.ideal ^ (n + 1)).map φ ⊔ B.ideal ^ (n + 2) = B.ideal ^ (n + 1),
      A.ideal.map φ ⊔ B.ideal ^ 2 = B.ideal, A.ideal.map φ = B.ideal].TFAE := by
  tfae_have 1 ↔ 2 := isAdicHom_map_iff φ hφ
  tfae_have 2 ↔ 3 := AdicThickeningSystem.forall_map_pow_succ_sup_pow_succ_eq_iff φ hφ
  tfae_have 1 ↔ 4 := isAdicHom_map_iff_map_eq φ hφ
  tfae_finish

/-- **Sharpness of completeness in the Nakayama criterion.** For the diagonal ring homomorphism
`algebraMap ℚ (ℚ × ℚ)`, `I = ⊥`, and `J = ℚ × {0}`, the unbundled morphism
`AdicThickeningSystem.spfMap (algebraMap ℚ (ℚ × ℚ)) bot_le` is adic even though `I.map φ ≠ J`. -/
theorem isAdicHom_spfMap_rat_prod_and_map_ne :
    AdicThickeningSystem.IsAdicHom
        (AdicThickeningSystem.spfMap (algebraMap ℚ (ℚ × ℚ))
          (bot_le : (⊥ : Ideal ℚ) ≤
            Scheme.formalCompletion.prodIdempotentIdeal.comap (algebraMap ℚ (ℚ × ℚ)))) ∧
      (⊥ : Ideal ℚ).map (algebraMap ℚ (ℚ × ℚ)) ≠ Scheme.formalCompletion.prodIdempotentIdeal :=
  ⟨by rw [AdicThickeningSystem.isAdicHom_spfMap_iff_sup_sq_eq, Ideal.map_bot, bot_sup_eq,
        Scheme.formalCompletion.prodIdempotentIdeal_sq],
    by rw [Ideal.map_bot]; exact Ne.symm Scheme.formalCompletion.prodIdempotentIdeal_ne_bot⟩

end Nakayama

section CompletedTensorProduct

private noncomputable def descTensorOverAlg {R₀ S T W : Type u} [CommRing R₀] [CommRing S]
    [CommRing T] [CommRing W] [Algebra R₀ S] [Algebra R₀ T] [Algebra R₀ W]
    (f : S →+* W) (g : T →+* W)
    (hf : ∀ r, f (algebraMap R₀ S r) = algebraMap R₀ W r)
    (hg : ∀ r, g (algebraMap R₀ T r) = algebraMap R₀ W r) : (S ⊗[R₀] T) →+* W :=
  (Algebra.TensorProduct.lift (⟨f, hf⟩ : S →ₐ[R₀] W) (⟨g, hg⟩ : T →ₐ[R₀] W)
    fun _ _ ↦ Commute.all _ _).toRingHom

private noncomputable def descTensorOverQuotient {R₀ S T W : Type u} [CommRing R₀] [CommRing S]
    [CommRing T] [CommRing W] [Algebra R₀ S] [Algebra R₀ T] (K : Ideal R₀)
    (hKS : K ≤ RingHom.ker (algebraMap R₀ S)) (f : S →+* W) (g : T →+* W)
    (hcomm : ∀ r : R₀, f (algebraMap R₀ S r) = g (algebraMap R₀ T r)) : (S ⊗[R₀] T) →+* W :=
  let φQ : R₀ ⧸ K →+* W := Ideal.Quotient.lift K (f.comp (algebraMap R₀ S)) fun a ha ↦ by
    rw [RingHom.comp_apply, RingHom.mem_ker.mp (hKS ha), map_zero]
  let algW : Algebra R₀ W := RingHom.toAlgebra (φQ.comp (Ideal.Quotient.mk K))
  @descTensorOverAlg R₀ S T W _ _ _ _ _ _ algW f g (fun _ ↦ rfl) fun r ↦ (hcomm r).symm

private lemma descTensorOverQuotient_tmul {R₀ S T W : Type u} [CommRing R₀] [CommRing S]
    [CommRing T] [CommRing W] [Algebra R₀ S] [Algebra R₀ T] (K : Ideal R₀)
    (hKS : K ≤ RingHom.ker (algebraMap R₀ S)) (f : S →+* W) (g : T →+* W)
    (hcomm : ∀ r : R₀, f (algebraMap R₀ S r) = g (algebraMap R₀ T r)) (s : S) (t : T) :
    descTensorOverQuotient K hKS f g hcomm (s ⊗ₜ[R₀] t) = f s * g t := rfl

private lemma isPushout_quotient_tensor {R₀ R₁ R₂ : Type u} [CommRing R₀] [CommRing R₁]
    [CommRing R₂] [Algebra R₀ R₁] [Algebra R₀ R₂] {I₀ : Ideal R₀} {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (h₁ : I₀ ≤ I₁.comap (algebraMap R₀ R₁)) (h₂ : I₀ ≤ I₂.comap (algebraMap R₀ R₂))
    {J : Ideal (R₁ ⊗[R₀] R₂)}
    (hJ : J = I₁.map (Algebra.TensorProduct.includeLeft : R₁ →ₐ[R₀] R₁ ⊗[R₀] R₂) ⊔
      I₂.map (Algebra.TensorProduct.includeRight : R₂ →ₐ[R₀] R₁ ⊗[R₀] R₂)) :
    IsPushout
      (CommRingCat.ofHom (Ideal.quotientMap I₁ (algebraMap R₀ R₁) h₁))
      (CommRingCat.ofHom (Ideal.quotientMap I₂ (algebraMap R₀ R₂) h₂))
      (CommRingCat.ofHom (Ideal.quotientMap J
        (Algebra.TensorProduct.includeLeft : R₁ →ₐ[R₀] R₁ ⊗[R₀] R₂).toRingHom
        (by rw [hJ]; exact Ideal.le_comap_of_map_le le_sup_left)))
      (CommRingCat.ofHom (Ideal.quotientMap J
        (Algebra.TensorProduct.includeRight : R₂ →ₐ[R₀] R₁ ⊗[R₀] R₂).toRingHom
        (by rw [hJ]; exact Ideal.le_comap_of_map_le le_sup_right))) := by
  let f₁ := CommRingCat.ofHom (Ideal.quotientMap I₁ (algebraMap R₀ R₁) h₁)
  let f₂ := CommRingCat.ofHom (Ideal.quotientMap I₂ (algebraMap R₀ R₂) h₂)
  have hcomm_base :
      f₁ ≫ CommRingCat.ofHom (Ideal.quotientMap J
        (Algebra.TensorProduct.includeLeft : R₁ →ₐ[R₀] R₁ ⊗[R₀] R₂).toRingHom
        (by rw [hJ]; exact Ideal.le_comap_of_map_le le_sup_left)) =
      f₂ ≫ CommRingCat.ofHom (Ideal.quotientMap J
        (Algebra.TensorProduct.includeRight : R₂ →ₐ[R₀] R₁ ⊗[R₀] R₂).toRingHom
        (by rw [hJ]; exact Ideal.le_comap_of_map_le le_sup_right)) := by
    refine CommRingCat.hom_ext (RingHom.ext (Quot.ind fun a ↦ ?_))
    change Ideal.Quotient.mk J (algebraMap R₀ R₁ a ⊗ₜ[R₀] 1) =
      Ideal.Quotient.mk J (1 ⊗ₜ[R₀] algebraMap R₀ R₂ a)
    rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hK : I₀ ≤ RingHom.ker (algebraMap R₀ (R₁ ⧸ I₁)) := fun a ha ↦ by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R₀ R₁ (R₁ ⧸ I₁),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact h₁ ha
  let e : (R₁ ⧸ I₁) ⊗[R₀] (R₂ ⧸ I₂) ≃+* (R₁ ⊗[R₀] R₂) ⧸ J :=
    (Algebra.TensorProduct.quotientTensorQuotientEquiv (A := R₀) I₁ I₂).toRingEquiv.trans
      (Ideal.quotEquivOfEq hJ.symm)
  let hs (s : PushoutCocone f₁ f₂) : ∀ a : R₀,
      s.inl.hom (algebraMap R₀ (R₁ ⧸ I₁) a) = s.inr.hom (algebraMap R₀ (R₂ ⧸ I₂) a) :=
    fun a ↦ congr($(s.condition) (Ideal.Quotient.mk I₀ a))
  have hdesc_tmul (s : PushoutCocone f₁ f₂) (b : R₁) (c : R₂) :
      ((descTensorOverQuotient I₀ hK s.inl.hom s.inr.hom (hs s)).comp e.symm.toRingHom)
        (Ideal.Quotient.mk J (b ⊗ₜ[R₀] c)) =
        s.inl.hom (Ideal.Quotient.mk I₁ b) * s.inr.hom (Ideal.Quotient.mk I₂ c) := by
    change (descTensorOverQuotient I₀ hK s.inl.hom s.inr.hom (hs s))
      ((Algebra.TensorProduct.quotientTensorQuotientEquiv (A := R₀) I₁ I₂).symm
        (Ideal.Quotient.mk _ (b ⊗ₜ[R₀] c))) = _
    rw [Algebra.TensorProduct.quotientTensorQuotientEquiv_symm_tmul, descTensorOverQuotient_tmul]
  refine ⟨⟨hcomm_base⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ CommRingCat.ofHom
      ((descTensorOverQuotient I₀ hK s.inl.hom s.inr.hom (hs s)).comp e.symm.toRingHom))
    (fun s ↦ CommRingCat.hom_ext (RingHom.ext (Quot.ind fun b ↦
      (hdesc_tmul s b 1).trans (by rw [map_one, map_one, mul_one]; rfl))))
    (fun s ↦ CommRingCat.hom_ext (RingHom.ext (Quot.ind fun c ↦
      (hdesc_tmul s 1 c).trans (by rw [map_one, map_one, one_mul]; rfl)))) fun s m hm₁ hm₂ ↦ ?_⟩⟩
  refine CommRingCat.hom_ext (RingHom.ext (Quot.ind fun x ↦ ?_))
  suffices hring : m.hom.comp (Ideal.Quotient.mk J) =
      ((descTensorOverQuotient I₀ hK s.inl.hom s.inr.hom (hs s)).comp e.symm.toRingHom).comp
        (Ideal.Quotient.mk J) from congr($hring x)
  refine Algebra.TensorProduct.ringHom_ext (RingHom.ext fun b ↦ ?_) (RingHom.ext fun c ↦ ?_)
  · exact congr($hm₁ (Ideal.Quotient.mk I₁ b)).trans
      ((hdesc_tmul s b 1).trans (by rw [map_one, map_one, mul_one])).symm
  · exact congr($hm₂ (Ideal.Quotient.mk I₂ c)).trans
      ((hdesc_tmul s 1 c).trans (by rw [map_one, map_one, one_mul])).symm

variable (A B C : AdicRing.{u}) [Algebra A.carrier B.carrier] [Algebra A.carrier C.carrier]

/-- The defining ideal `I_B (B ⊗_A C) ⊔ I_C (B ⊗_A C)` in the algebraic tensor product
`B.carrier ⊗[A.carrier] C.carrier` of bundled `AdicRing`s over `A`. -/
@[expose] noncomputable def tensorIdeal : Ideal (B.carrier ⊗[A.carrier] C.carrier) :=
  B.ideal.map (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier] _) ⊔
    C.ideal.map (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] _)

/-- Explicit structural unfolding of `Spf.tensorIdeal`. -/
theorem tensorIdeal_def : tensorIdeal A B C =
    B.ideal.map (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier] _) ⊔
      C.ideal.map (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] _) := rfl

/-- The ideal `tensorIdeal A B C` in `B.carrier ⊗[A.carrier] C.carrier` is finitely generated. -/
theorem tensorIdeal_fg : (tensorIdeal A B C).FG := Submodule.FG.sup (B.fg.map _) (C.fg.map _)

/-- The completed tensor product `B ⊗̂_A C` of bundled `AdicRing`s over `A`, packaged as an
`AdicRing` via `AdicRing.completion` along `tensorIdeal A B C`. -/
noncomputable abbrev completedTensorAdicRing : AdicRing.{u} :=
  AdicRing.completion (tensorIdeal A B C) (tensorIdeal_fg A B C)

/-- The left inclusion `B → B ⊗̂_A C` maps `B.ideal` into the ideal of definition of
`completedTensorAdicRing A B C`. -/
theorem le_comap_completedTensor_inl :
    B.ideal ≤ (completedTensorAdicRing A B C).ideal.comap
      ((algebraMap (B.carrier ⊗[A.carrier] C.carrier)
          (completedTensorAdicRing A B C).carrier).comp
        (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier] _).toRingHom) := by
  rw [AdicRing.completion_ideal, ← Ideal.comap_comap]
  exact (Ideal.le_comap_of_map_le le_sup_left).trans (Ideal.comap_mono Ideal.le_comap_map)

/-- The right inclusion `C → B ⊗̂_A C` maps `C.ideal` into the ideal of definition of
`completedTensorAdicRing A B C`. -/
theorem le_comap_completedTensor_inr :
    C.ideal ≤ (completedTensorAdicRing A B C).ideal.comap
      ((algebraMap (B.carrier ⊗[A.carrier] C.carrier)
          (completedTensorAdicRing A B C).carrier).comp
        (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] _).toRingHom) := by
  rw [AdicRing.completion_ideal, ← Ideal.comap_comap]
  exact (Ideal.le_comap_of_map_le le_sup_right).trans (Ideal.comap_mono Ideal.le_comap_map)

/-- First projection morphism `Spf (B ⊗̂_A C) ⟶ Spf B` in `AdicThickeningSystem`, induced by the
left inclusion `b ↦ b ⊗ 1`. -/
@[expose] noncomputable def completedTensorInlMap :
    Spf (completedTensorAdicRing A B C) ⟶ Spf B :=
  map ((algebraMap (B.carrier ⊗[A.carrier] C.carrier)
        (completedTensorAdicRing A B C).carrier).comp
      (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier] _).toRingHom)
    (le_comap_completedTensor_inl A B C)

/-- Explicit structural unfolding of `completedTensorInlMap`. -/
theorem completedTensorInlMap_def : completedTensorInlMap A B C =
    map ((algebraMap (B.carrier ⊗[A.carrier] C.carrier)
          (completedTensorAdicRing A B C).carrier).comp
        (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier] _).toRingHom)
      (le_comap_completedTensor_inl A B C) := rfl

@[simp, grind =] theorem completedTensorInlMap_app (n : ℕ) :
    (completedTensorInlMap A B C).app n =
      Spec.map (CommRingCat.ofHom
        (Ideal.quotientMap ((completedTensorAdicRing A B C).ideal ^ (n + 1))
          ((algebraMap (B.carrier ⊗[A.carrier] C.carrier)
              (completedTensorAdicRing A B C).carrier).comp
            (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier] _).toRingHom)
          ((Ideal.pow_right_mono (le_comap_completedTensor_inl A B C) (n + 1)).trans
            (Ideal.le_comap_pow _ (n + 1))))) := map_app _ _ n

/-- Second projection morphism `Spf (B ⊗̂_A C) ⟶ Spf C` in `AdicThickeningSystem`, induced by the
right inclusion `c ↦ 1 ⊗ c`. -/
@[expose] noncomputable def completedTensorInrMap :
    Spf (completedTensorAdicRing A B C) ⟶ Spf C :=
  map ((algebraMap (B.carrier ⊗[A.carrier] C.carrier)
        (completedTensorAdicRing A B C).carrier).comp
      (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] _).toRingHom)
    (le_comap_completedTensor_inr A B C)

/-- Explicit structural unfolding of `completedTensorInrMap`. -/
theorem completedTensorInrMap_def : completedTensorInrMap A B C =
    map ((algebraMap (B.carrier ⊗[A.carrier] C.carrier)
          (completedTensorAdicRing A B C).carrier).comp
        (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] _).toRingHom)
      (le_comap_completedTensor_inr A B C) := rfl

@[simp, grind =] theorem completedTensorInrMap_app (n : ℕ) :
    (completedTensorInrMap A B C).app n =
      Spec.map (CommRingCat.ofHom
        (Ideal.quotientMap ((completedTensorAdicRing A B C).ideal ^ (n + 1))
          ((algebraMap (B.carrier ⊗[A.carrier] C.carrier)
              (completedTensorAdicRing A B C).carrier).comp
            (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] _).toRingHom)
          ((Ideal.pow_right_mono (le_comap_completedTensor_inr A B C) (n + 1)).trans
            (Ideal.le_comap_pow _ (n + 1))))) := map_app _ _ n

variable {A B C}

private noncomputable def spfTensorInl : AdicThickeningSystem.spf (tensorIdeal A B C) ⟶ Spf B :=
  AdicThickeningSystem.spfMap
    (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier] _).toRingHom
    (Ideal.le_comap_of_map_le le_sup_left)

private noncomputable def spfTensorInr : AdicThickeningSystem.spf (tensorIdeal A B C) ⟶ Spf C :=
  AdicThickeningSystem.spfMap
    (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] _).toRingHom
    (Ideal.le_comap_of_map_le le_sup_right)

private lemma completedTensorInlMap_eq_completionIso : completedTensorInlMap A B C =
    (completionIso (tensorIdeal A B C) (tensorIdeal_fg A B C)).hom ≫ spfTensorInl := by
  ext n; rw [completedTensorInlMap_app, AdicThickeningSystem.comp_app, completionIso_hom,
    spfTensorInl, AdicThickeningSystem.spfMap_app, AdicThickeningSystem.spfMap_app]
  refine Eq.trans ?_ (Spec.map_comp _ _)
  congr 1; exact CommRingCat.hom_ext (RingHom.ext (Quot.ind fun _ ↦ rfl))

private lemma completedTensorInrMap_eq_completionIso : completedTensorInrMap A B C =
    (completionIso (tensorIdeal A B C) (tensorIdeal_fg A B C)).hom ≫ spfTensorInr := by
  ext n; rw [completedTensorInrMap_app, AdicThickeningSystem.comp_app, completionIso_hom,
    spfTensorInr, AdicThickeningSystem.spfMap_app, AdicThickeningSystem.spfMap_app]
  refine Eq.trans ?_ (Spec.map_comp _ _)
  congr 1; exact CommRingCat.hom_ext (RingHom.ext (Quot.ind fun _ ↦ rfl))

private lemma spfTensor_comm
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier)) :
    (spfTensorInl : AdicThickeningSystem.spf (tensorIdeal A B C) ⟶ Spf B) ≫
      map (algebraMap A.carrier B.carrier) hB =
      spfTensorInr ≫ map (algebraMap A.carrier C.carrier) hC := by
  ext n; rw [AdicThickeningSystem.comp_app, AdicThickeningSystem.comp_app, spfTensorInl,
    spfTensorInr, AdicThickeningSystem.spfMap_app, AdicThickeningSystem.spfMap_app, map_app,
    map_app]
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  congr 1; refine CommRingCat.hom_ext (RingHom.ext (Quot.ind fun a ↦ ?_))
  change Ideal.Quotient.mk _ (algebraMap A.carrier B.carrier a ⊗ₜ[A.carrier] 1) =
    Ideal.Quotient.mk _ (1 ⊗ₜ[A.carrier] algebraMap A.carrier C.carrier a)
  rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]

/-- The projection morphisms `completedTensorInlMap` and `completedTensorInrMap` commute over
`Spf A`. -/
@[reassoc] theorem completedTensorInlMap_comp_map
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier)) :
    completedTensorInlMap A B C ≫ map (algebraMap A.carrier B.carrier) hB =
      completedTensorInrMap A B C ≫ map (algebraMap A.carrier C.carrier) hC := by
  rw [completedTensorInlMap_eq_completionIso, completedTensorInrMap_eq_completionIso,
    Category.assoc, Category.assoc, spfTensor_comm hB hC]

private lemma map_includeRight_le_map_includeLeft_of_isAdicHom
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    C.ideal.map (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier]
        B.carrier ⊗[A.carrier] C.carrier) ≤
      B.ideal.map (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier]
        B.carrier ⊗[A.carrier] C.carrier) := by
  have hIC : A.ideal.map (algebraMap A.carrier C.carrier) = C.ideal :=
    (isAdicHom_map_iff_map_eq (algebraMap A.carrier C.carrier) hC).mp inferInstance
  rw [← hIC, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro a ha
  change (1 : B.carrier) ⊗ₜ[A.carrier] algebraMap A.carrier C.carrier a ∈
    B.ideal.map (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier]
      B.carrier ⊗[A.carrier] C.carrier)
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact Ideal.mem_map_of_mem
    (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier] B.carrier ⊗[A.carrier] C.carrier)
    (hB ha)

/-- When `Spf C ⟶ Spf A` is adic, the defining ideal `tensorIdeal A B C` in `B ⊗_A C` collapses
to the extension of `B.ideal` alone. -/
theorem tensorIdeal_eq_map_includeLeft
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    tensorIdeal A B C = B.ideal.map (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier]
      B.carrier ⊗[A.carrier] C.carrier) := by
  rw [tensorIdeal_def, sup_eq_left]; exact map_includeRight_le_map_includeLeft_of_isAdicHom hB hC

private lemma tensorIdeal_pow_eq_sup_pow
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] (n : ℕ) :
    tensorIdeal A B C ^ (n + 1) =
      (B.ideal ^ (n + 1)).map (Algebra.TensorProduct.includeLeft : B.carrier →ₐ[A.carrier]
          B.carrier ⊗[A.carrier] C.carrier) ⊔
        (C.ideal ^ (n + 1)).map (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier]
          B.carrier ⊗[A.carrier] C.carrier) := by
  rw [tensorIdeal_eq_map_includeLeft hB hC, ← Ideal.map_pow, eq_comm, sup_eq_left,
    Ideal.map_pow, Ideal.map_pow]
  exact Ideal.pow_right_mono (map_includeRight_le_map_includeLeft_of_isAdicHom hB hC) (n + 1)

private lemma isPullback_spfTensor_app
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] (n : ℕ) :
    IsPullback ((spfTensorInl : AdicThickeningSystem.spf (tensorIdeal A B C) ⟶ Spf B).app n)
      ((spfTensorInr : AdicThickeningSystem.spf (tensorIdeal A B C) ⟶ Spf C).app n)
      ((map (algebraMap A.carrier B.carrier) hB).app n)
      ((map (algebraMap A.carrier C.carrier) hC).app n) := by
  rw [spfTensorInl, spfTensorInr, AdicThickeningSystem.spfMap_app,
    AdicThickeningSystem.spfMap_app, map_app, map_app]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_quotient_tensor
      ((Ideal.pow_right_mono hB (n + 1)).trans (Ideal.le_comap_pow _ (n + 1)))
      ((Ideal.pow_right_mono hC (n + 1)).trans (Ideal.le_comap_pow _ (n + 1)))
      (tensorIdeal_pow_eq_sup_pow hB hC n))

private lemma isIso_completedTensorLift
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    IsIso (AdicThickeningSystem.pullback.lift (completedTensorInlMap A B C)
      (completedTensorInrMap A B C) (completedTensorInlMap_comp_map hB hC)) := by
  have hiso_spf : IsIso (AdicThickeningSystem.pullback.lift spfTensorInl spfTensorInr
      (spfTensor_comm hB hC)) := (AdicThickeningSystem.isIso_iff_forall_isIso_app _).mpr fun n ↦ by
    rw [AdicThickeningSystem.pullback.lift_app]
    exact isIso_pullbackLift_of_isPullback (isPullback_spfTensor_app hB hC n)
  have hfac : AdicThickeningSystem.pullback.lift (completedTensorInlMap A B C)
      (completedTensorInrMap A B C) (completedTensorInlMap_comp_map hB hC) =
    (completionIso (tensorIdeal A B C) (tensorIdeal_fg A B C)).hom ≫
      AdicThickeningSystem.pullback.lift spfTensorInl spfTensorInr (spfTensor_comm hB hC) :=
    AdicThickeningSystem.pullback.hom_ext
      (by rw [AdicThickeningSystem.pullback.lift_fst, Category.assoc,
        AdicThickeningSystem.pullback.lift_fst, completedTensorInlMap_eq_completionIso])
      (by rw [AdicThickeningSystem.pullback.lift_snd, Category.assoc,
        AdicThickeningSystem.pullback.lift_snd, completedTensorInrMap_eq_completionIso])
  rw [hfac]; exact IsIso.comp_isIso

/-- **Fiber product of formal spectra along an adic morphism.** When `Spf C ⟶ Spf A` is adic,
`Spf (completedTensorAdicRing A B C)` is canonically isomorphic in `AdicThickeningSystem` to the
fiber product of `Spf B ⟶ Spf A` and `Spf C ⟶ Spf A`. -/
noncomputable def completedTensorPullbackIso
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    Spf (completedTensorAdicRing A B C) ≅
      AdicThickeningSystem.pullback (map (algebraMap A.carrier B.carrier) hB)
        (map (algebraMap A.carrier C.carrier) hC) := by
  exact @asIso _ _ _ _
    (AdicThickeningSystem.pullback.lift (completedTensorInlMap A B C)
      (completedTensorInrMap A B C) (completedTensorInlMap_comp_map hB hC))
    (isIso_completedTensorLift hB hC)

@[reassoc (attr := simp)] theorem completedTensorPullbackIso_hom_fst
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    (completedTensorPullbackIso hB hC).hom ≫
      AdicThickeningSystem.pullback.fst (map (algebraMap A.carrier B.carrier) hB)
        (map (algebraMap A.carrier C.carrier) hC) = completedTensorInlMap A B C := by
  exact AdicThickeningSystem.pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem completedTensorPullbackIso_hom_snd
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    (completedTensorPullbackIso hB hC).hom ≫
      AdicThickeningSystem.pullback.snd (map (algebraMap A.carrier B.carrier) hB)
        (map (algebraMap A.carrier C.carrier) hC) = completedTensorInrMap A B C := by
  exact AdicThickeningSystem.pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem completedTensorPullbackIso_inv_inlMap
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    (completedTensorPullbackIso hB hC).inv ≫ completedTensorInlMap A B C =
      AdicThickeningSystem.pullback.fst (map (algebraMap A.carrier B.carrier) hB)
        (map (algebraMap A.carrier C.carrier) hC) := by
  rw [← completedTensorPullbackIso_hom_fst hB hC, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)] theorem completedTensorPullbackIso_inv_inrMap
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    (completedTensorPullbackIso hB hC).inv ≫ completedTensorInrMap A B C =
      AdicThickeningSystem.pullback.snd (map (algebraMap A.carrier B.carrier) hB)
        (map (algebraMap A.carrier C.carrier) hC) := by
  rw [← completedTensorPullbackIso_hom_snd hB hC, Iso.inv_hom_id_assoc]

/-- When `Spf C ⟶ Spf A` is adic, `Spf (completedTensorAdicRing A B C)` with projections
`completedTensorInlMap` and `completedTensorInrMap` forms a pullback square in
`AdicThickeningSystem`. -/
theorem isPullback_completedTensor
    (hB : A.ideal ≤ B.ideal.comap (algebraMap A.carrier B.carrier))
    (hC : A.ideal ≤ C.ideal.comap (algebraMap A.carrier C.carrier))
    [AdicThickeningSystem.IsAdicHom (map (algebraMap A.carrier C.carrier) hC)] :
    IsPullback (completedTensorInlMap A B C) (completedTensorInrMap A B C)
      (map (algebraMap A.carrier B.carrier) hB) (map (algebraMap A.carrier C.carrier) hC) :=
  IsPullback.of_iso
    (AdicThickeningSystem.isPullback_pullback (map (algebraMap A.carrier B.carrier) hB)
      (map (algebraMap A.carrier C.carrier) hC))
    (completedTensorPullbackIso hB hC).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end CompletedTensorProduct

end TauCeti.AlgebraicGeometry.Spf
