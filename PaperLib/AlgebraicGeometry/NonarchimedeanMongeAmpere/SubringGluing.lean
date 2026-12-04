module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel

/-!
# Gluing Subrings of a Function Field and Pseudo-Uniformizer Localization

Provides two foundational ingredients for spreading out integral varieties and constructing proper
flat models over the valuation ring `K°` of a nontrivially valued ultrametric field `K`:

1. **Pseudo-uniformizer localization**: existence of `ϖ ∈ K°` with `0 < ‖(ϖ : K)‖ < 1` and
   `IsLocalization.Away ϖ K`, showing that `Spec K ⟶ Spec K°` is a flat open immersion, and the
   pullback square `Spec K ≅ Spec R ×_{Spec R₀} Spec K°` for `R = R₀[1/ϖ]` with `ϖ ∈ R₀ ⊆ K°`.
2. **Subring gluing**: given a finite nonempty family `A : J → Subring F` of finite-type subrings
   of a field `F` over a base subring `R ⊆ F` with basic-open transition covers
   (`SubringGlueInput`), glues the affine charts `Spec (A i)` along `Spec (A i ⊔ A j)` into an
   integral, quasi-compact, separated, locally of finite type `Spec R`-scheme.

## Main declarations

- `AlgebraicGeometry.exists_pseudoUniformizer`: existence of `ϖ ∈ K°` with `0 < ‖(ϖ : K)‖ < 1` and
  `IsLocalization.Away ϖ K`.
- `AlgebraicGeometry.isOpenImmersion_specValuationSubringMap`: `Spec K ⟶ Spec K°` is an open
  immersion.
- `AlgebraicGeometry.flat_specValuationSubringMap`: `Spec K ⟶ Spec K°` is flat.
- `AlgebraicGeometry.isPullback_specLocalizationAway`: away-localization and pullback square
  `Spec K ≅ Spec R ×_{Spec R₀} Spec K°` for `R = R₀[1/ϖ]`.
- `AlgebraicGeometry.SubringGlueInput`: finite family of subrings of a field `F` over `R` with
  basic-open overlap data.
- `AlgebraicGeometry.SubringGlueInput.fMap`: open immersion `Spec (A i ⊔ A j) ⟶ Spec (A i)`.
- `AlgebraicGeometry.SubringGlueInput.tMap`: transition isomorphism
  `Spec (A i ⊔ A j) ⟶ Spec (A j ⊔ A i)`.
- `AlgebraicGeometry.SubringGlueInput.t'Map`: triple-overlap transition morphism on
  `pullback (fMap i j) (fMap i k)`.
- `AlgebraicGeometry.SubringGlueInput.glueData`: `Scheme.GlueData` gluing `Spec (A i)` along
  `Spec (A i ⊔ A j)`.
- `AlgebraicGeometry.SubringGlueInput.glued`: glued scheme obtained from `Spec (A i)`.
- `AlgebraicGeometry.SubringGlueInput.toSpecR`: structural morphism `glued ⟶ Spec R`.
- `AlgebraicGeometry.SubringGlueInput.compactSpace_glued`: `glued` is quasi-compact.
- `AlgebraicGeometry.SubringGlueInput.isIntegral_glued`: `glued` is integral.
- `AlgebraicGeometry.SubringGlueInput.locallyOfFiniteType_toSpecR`: `toSpecR` is locally of finite
  type.
- `AlgebraicGeometry.SubringGlueInput.isSeparated_toSpecR`: `toSpecR` is separated.
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

/-! ### Part 1: Pseudo-uniformizer and `Spec K ⟶ Spec K°` -/

section PseudoUniformizer

/-- Over a nontrivially valued ultrametric field `K`, there exists a pseudo-uniformizer `ϖ ∈ K°`
with `0 < ‖(ϖ : K)‖ < 1` such that `K` is the away-localization `K°[1/ϖ]`. -/
theorem exists_pseudoUniformizer (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] :
    ∃ ϖ : NormedField.valuationSubring K,
      (ϖ : K) ≠ 0 ∧ ‖(ϖ : K)‖ < 1 ∧ IsLocalization.Away ϖ K := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc; linarith
  have hcinv_lt : ‖c⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hc
  let ϖ : NormedField.valuationSubring K := ⟨c⁻¹, hcinv_lt.le⟩
  have hϖ0 : (ϖ : K) ≠ 0 := inv_ne_zero hc0
  refine ⟨ϖ, hϖ0, hcinv_lt, ?_⟩
  refine IsLocalization.Away.mk ϖ (IsUnit.mk0 (ϖ : K) hϖ0) ?_ ?_
  · intro x
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one zero_lt_one hcinv_lt
    -- Pick `m` so that `‖c⁻¹‖^m * ‖x‖ ≤ 1`.
    by_cases hx : ‖x‖ ≤ 1
    · exact ⟨0, ⟨x, hx⟩, by simp⟩
    · push Not at hx
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (zero_lt_one.trans hx)) hcinv_lt
      have hmul : ‖(ϖ : K) ^ m * x‖ ≤ 1 := by
        rw [norm_mul, norm_pow]
        have hpos : 0 < ‖x‖ := zero_lt_one.trans hx
        exact ((mul_lt_mul_of_pos_right hm hpos).trans_eq (inv_mul_cancel₀ hpos.ne')).le
      exact ⟨m, ⟨(ϖ : K) ^ m * x, hmul⟩, by simp [mul_comm]⟩
  · intro a b hab
    exact ⟨0, Subtype.ext (by simpa using hab)⟩

/-- Over a nontrivially valued ultrametric field `K`, `Spec K ⟶ Spec K°` is an open immersion. -/
theorem isOpenImmersion_specValuationSubringMap (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    IsOpenImmersion (NormedField.specValuationSubringMap K) := by
  obtain ⟨ϖ, _, _, hloc⟩ := exists_pseudoUniformizer K
  rw [NormedField.specValuationSubringMap_def]
  exact IsOpenImmersion.of_isLocalization (R := NormedField.valuationSubring K) (S := K) ϖ

/-- Over a nontrivially valued ultrametric field `K`, `Spec K ⟶ Spec K°` is flat. -/
theorem flat_specValuationSubringMap (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    Flat (NormedField.specValuationSubringMap K) := by
  have _ : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValuationSubringMap K
  infer_instance

/-- Given a subring `R₀ ⊆ K°` containing a pseudo-uniformizer `ϖ`, the localization
`R := R₀[1/ϖ]` inside `K` satisfies `IsLocalization.Away ϖ₀ R`, `Spec R ⟶ Spec R₀` is a
quasi-compact open immersion, and `Spec K ≅ Spec R ×_{Spec R₀} Spec K°`. -/
theorem isPullback_specLocalizationAway {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (ϖ : NormedField.valuationSubring K) (hϖ0 : (ϖ : K) ≠ 0)
    (hlocK : IsLocalization.Away ϖ K)
    (R₀ : Subring (NormedField.valuationSubring K)) (hϖR₀ : ϖ ∈ R₀) :
    let ϖ₀ : R₀ := ⟨ϖ, hϖR₀⟩
    let R : Subring K :=
      Subring.closure (Set.range ((NormedField.valuationSubring K).subtype.comp R₀.subtype) ∪
        {(ϖ : K)⁻¹})
    ∃ (iR₀R : R₀ →+* R),
      (∀ r : R₀, (iR₀R r : K) = (r : NormedField.valuationSubring K)) ∧
      @IsLocalization.Away R₀ _ ϖ₀ R _ iR₀R.toAlgebra ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom iR₀R)) ∧
      LocallyOfFiniteType (Spec.map (CommRingCat.ofHom iR₀R)) ∧
      IsPullback
        (Spec.map (CommRingCat.ofHom R.subtype))
        (NormedField.specValuationSubringMap K)
        (Spec.map (CommRingCat.ofHom iR₀R))
        (Spec.map (CommRingCat.ofHom R₀.subtype)) := by
  intro ϖ₀ R
  let iR₀R : R₀ →+* R :=
    { toFun := fun r ↦ ⟨((r : NormedField.valuationSubring K) : K),
        Subring.subset_closure (Or.inl ⟨r, rfl⟩)⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hiR₀R_coe : ∀ r : R₀, (iR₀R r : K) = (r : NormedField.valuationSubring K) :=
    fun _ ↦ rfl
  let _ : Algebra R₀ R := iR₀R.toAlgebra
  have hϖ_inv_mem : (ϖ : K)⁻¹ ∈ R := Subring.subset_closure (Or.inr rfl)
  have hϖ_unit : IsUnit (algebraMap R₀ R ϖ₀) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(ϖ : K)⁻¹, hϖ_inv_mem⟩, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ hϖ0
  have hlocR : IsLocalization.Away ϖ₀ R := by
    refine IsLocalization.Away.mk ϖ₀ hϖ_unit ?_ ?_
    · intro ⟨x, hx⟩
      induction hx using Subring.closure_induction with
      | mem y hy =>
        rcases hy with ⟨r, rfl⟩ | rfl
        · refine ⟨0, r, Subtype.ext ?_⟩
          simp [iR₀R, RingHom.algebraMap_toAlgebra]
        · refine ⟨1, 1, Subtype.ext ?_⟩
          simp only [pow_one, map_one, Subring.coe_mul, OneMemClass.coe_one]
          change (ϖ : K)⁻¹ * (ϖ : K) = 1
          exact inv_mul_cancel₀ hϖ0
      | zero => exact ⟨0, 0, Subtype.ext (by simp)⟩
      | one => exact ⟨0, 1, Subtype.ext (by simp)⟩
      | add y z _ _ ihy ihz =>
        obtain ⟨n, a, ha⟩ := ihy
        obtain ⟨m, b, hb⟩ := ihz
        refine ⟨n + m, ϖ₀ ^ m * a + ϖ₀ ^ n * b, Subtype.ext ?_⟩
        have ha' : y * (ϖ : K) ^ n = ((a : NormedField.valuationSubring K) : K) := by
          have h := congrArg R.subtype ha
          simp only [map_mul, map_pow, Subring.coe_subtype, RingHom.algebraMap_toAlgebra,
            hiR₀R_coe, ϖ₀] at h
          exact h
        have hb' : z * (ϖ : K) ^ m = ((b : NormedField.valuationSubring K) : K) := by
          have h := congrArg R.subtype hb
          simp only [map_mul, map_pow, Subring.coe_subtype, RingHom.algebraMap_toAlgebra,
            hiR₀R_coe, ϖ₀] at h
          exact h
        change R.subtype (⟨y + z, _⟩ * algebraMap R₀ R ϖ₀ ^ (n + m)) =
          R.subtype (algebraMap R₀ R (ϖ₀ ^ m * a + ϖ₀ ^ n * b))
        simp only [map_mul, map_pow, map_add, Subring.coe_subtype, RingHom.algebraMap_toAlgebra,
          hiR₀R_coe, ϖ₀]
        rw [← ha', ← hb', pow_add]; ring
      | neg y _ ihy =>
        obtain ⟨n, a, ha⟩ := ihy
        refine ⟨n, -a, Subtype.ext ?_⟩
        have ha' : y * (ϖ : K) ^ n = ((a : NormedField.valuationSubring K) : K) := by
          have h := congrArg R.subtype ha
          simp only [map_mul, map_pow, Subring.coe_subtype, RingHom.algebraMap_toAlgebra,
            hiR₀R_coe, ϖ₀] at h
          exact h
        change R.subtype (⟨-y, _⟩ * algebraMap R₀ R ϖ₀ ^ n) =
          R.subtype (algebraMap R₀ R (-a))
        simp only [map_mul, map_pow, map_neg, Subring.coe_subtype, RingHom.algebraMap_toAlgebra,
          hiR₀R_coe, ϖ₀]
        rw [← ha']; ring
      | mul y z _ _ ihy ihz =>
        obtain ⟨n, a, ha⟩ := ihy
        obtain ⟨m, b, hb⟩ := ihz
        refine ⟨n + m, a * b, Subtype.ext ?_⟩
        have ha' : y * (ϖ : K) ^ n = ((a : NormedField.valuationSubring K) : K) := by
          have h := congrArg R.subtype ha
          simp only [map_mul, map_pow, Subring.coe_subtype, RingHom.algebraMap_toAlgebra,
            hiR₀R_coe, ϖ₀] at h
          exact h
        have hb' : z * (ϖ : K) ^ m = ((b : NormedField.valuationSubring K) : K) := by
          have h := congrArg R.subtype hb
          simp only [map_mul, map_pow, Subring.coe_subtype, RingHom.algebraMap_toAlgebra,
            hiR₀R_coe, ϖ₀] at h
          exact h
        change R.subtype (⟨y * z, _⟩ * algebraMap R₀ R ϖ₀ ^ (n + m)) =
          R.subtype (algebraMap R₀ R (a * b))
        simp only [map_mul, map_pow, Subring.coe_subtype, RingHom.algebraMap_toAlgebra,
          hiR₀R_coe, ϖ₀]
        rw [← ha', ← hb', pow_add]; ring
    · intro a b hab
      refine ⟨0, ?_⟩
      simp only [pow_zero, one_mul]
      apply Subtype.ext; apply Subtype.ext
      simpa [iR₀R, RingHom.algebraMap_toAlgebra] using congrArg Subtype.val hab
  have hopenR : IsOpenImmersion (Spec.map (CommRingCat.ofHom iR₀R)) :=
    IsOpenImmersion.of_isLocalization (R := R₀) (S := R) ϖ₀
  have hopenK : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValuationSubringMap K
  have hcomm : NormedField.specValuationSubringMap K ≫ Spec.map (CommRingCat.ofHom R₀.subtype) =
      Spec.map (CommRingCat.ofHom R.subtype) ≫ Spec.map (CommRingCat.ofHom iR₀R) := by
    rw [NormedField.specValuationSubringMap_def, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have hrangeR : (Spec.map (CommRingCat.ofHom iR₀R)).opensRange =
      (PrimeSpectrum.basicOpen ϖ₀ : (Spec (.of R₀)).Opens) :=
    Opens.ext (PrimeSpectrum.localization_away_comap_range R ϖ₀)
  have hrangeK : (NormedField.specValuationSubringMap K).opensRange =
      (PrimeSpectrum.basicOpen ϖ : (Spec (.of (NormedField.valuationSubring K))).Opens) :=
    Opens.ext (by
      rw [Scheme.Hom.coe_opensRange, NormedField.specValuationSubringMap_def]
      exact PrimeSpectrum.localization_away_comap_range K ϖ)
  have hpre : Spec.map (CommRingCat.ofHom R₀.subtype) ⁻¹ᵁ
      (Spec.map (CommRingCat.ofHom iR₀R)).opensRange =
      (NormedField.specValuationSubringMap K).opensRange := by
    rw [hrangeR, hrangeK]
    ext p
    rfl
  refine ⟨iR₀R, hiR₀R_coe, hlocR, hopenR, inferInstance, ?_⟩
  exact IsOpenImmersion.isPullback _ _ _ _ hcomm hpre

end PseudoUniformizer

/-! ### Part 2: Gluing Subrings of a Function Field into an Integral Separated Scheme -/

section SubringGluing

/-- If `A ≤ B` are subrings of a field `F` and every `b ∈ B` is cleared into `A` by a power of
`f ∈ A`, then `Localization.Away fB` is also the away-localization of `A` at `f`. -/
private lemma isLocalization_away_of_subring_pow_mem {F : Type u} [Field F]
    {A B : Subring F} (hAB : A ≤ B) (f : A)
    (hclear : ∀ b : B, ∃ n : ℕ, (f : F) ^ n * (b : F) ∈ A) :
    let fB : B := ⟨f.1, hAB f.2⟩
    let φ : A →+* Localization.Away fB :=
      (algebraMap B (Localization.Away fB)).comp (Subring.inclusion hAB)
    @IsLocalization.Away A _ f (Localization.Away fB) _ φ.toAlgebra := by
  intro fB φ
  let _ : Algebra A (Localization.Away fB) := φ.toAlgebra
  refine IsLocalization.Away.mk f ?_ ?_ ?_
  · change IsUnit (algebraMap B (Localization.Away fB) fB)
    exact IsLocalization.Away.algebraMap_isUnit fB
  · intro z
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers fB) z
    obtain ⟨n, hn⟩ := hclear b
    refine ⟨k + n, ⟨(f : F) ^ n * (b : F), hn⟩, ?_⟩
    have h1 : algebraMap B (Localization.Away fB) (fB ^ n * b) =
        algebraMap A (Localization.Away fB) ⟨(f : F) ^ n * (b : F), hn⟩ := by
      change algebraMap B (Localization.Away fB) (fB ^ n * b) =
        algebraMap B (Localization.Away fB) ⟨(f : F) ^ n * (b : F), hAB hn⟩
      congr 1
    have hpow : (algebraMap A (Localization.Away fB) f) ^ (k + n) =
        algebraMap B (Localization.Away fB) (fB ^ k) *
          algebraMap B (Localization.Away fB) (fB ^ n) := by
      rw [← map_pow, ← map_mul, ← pow_add]
      change algebraMap B (Localization.Away fB) _ = _
      congr 1
    rw [hpow, ← mul_assoc, hz, ← map_mul, mul_comm b, h1]
  · intro a₁ a₂ h
    have h' : algebraMap B (Localization.Away fB) (Subring.inclusion hAB a₁) =
        algebraMap B (Localization.Away fB) (Subring.inclusion hAB a₂) := h
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers fB) h'
    refine ⟨k, Subtype.ext ?_⟩
    have hk' := congrArg Subtype.val hk
    simpa [fB] using hk'

/-- If `A ≤ B` are subrings of a field `F` and `T : Finset A` generates the unit ideal of `B`
while each `f ∈ T` clears denominators from `B` into `A`, then `Spec B ⟶ Spec A` is an open
immersion with range `⨆ f ∈ T, basicOpen f`. -/
private lemma isOpenImmersion_spec_inclusion_of_finset {F : Type u} [Field F]
    {A B : Subring F} (hAB : A ≤ B) (T : Finset A)
    (hclear : ∀ f ∈ T, ∀ b : B, ∃ n : ℕ, (f : F) ^ n * (b : F) ∈ A)
    (hspan : (1 : B) ∈ Ideal.span ((fun f : A ↦ (⟨f.1, hAB f.2⟩ : B)) '' (T : Set A))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subring.inclusion hAB))) ∧
      Set.range (Spec.map (CommRingCat.ofHom (Subring.inclusion hAB))) =
        (((⨆ f ∈ T, (PrimeSpectrum.basicOpen f : (Spec (.of A)).Opens)) :
          (Spec (.of A)).Opens) : Set (Spec (.of A))) := by
  let ι : A →+* B := Subring.inclusion hAB
  let φ : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom ι)
  let U : (Spec (.of A)).Opens := ⨆ f ∈ T, (PrimeSpectrum.basicOpen f : (Spec (.of A)).Opens)
  have hrange_sub : Set.range φ ⊆ Set.range U.ι := by
    rintro _ ⟨Q, rfl⟩
    rw [Scheme.Opens.range_ι]
    by_contra hnot
    have hall : ∀ f ∈ T, (⟨f.1, hAB f.2⟩ : B) ∈ Q.asIdeal := by
      intro f hf
      by_contra hmem
      exact hnot (Opens.mem_iSup.mpr ⟨f, Opens.mem_iSup.mpr ⟨hf, hmem⟩⟩)
    have h1 : (1 : B) ∈ Q.asIdeal := by
      refine Ideal.span_le.mpr ?_ hspan
      rintro _ ⟨f, hf, rfl⟩
      exact hall f hf
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let φ' : Spec (.of B) ⟶ U.toScheme := IsOpenImmersion.lift U.ι φ hrange_sub
  have hφ'_fac : φ' ≫ U.ι = φ := IsOpenImmersion.lift_fac U.ι φ hrange_sub
  -- Check `IsIso φ'` locally over `{U.ι ⁻¹ᵁ basicOpen f | f ∈ T}`.
  have hcov :
      (⨆ f : T, U.ι ⁻¹ᵁ (PrimeSpectrum.basicOpen f.1 : (Spec (.of A)).Opens)) = ⊤ := by
    refine eq_top_iff.mpr fun ⟨p, hp⟩ _ ↦ ?_
    obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hp
    obtain ⟨hfT, hpf⟩ := Opens.mem_iSup.mp hf
    exact Opens.mem_iSup.mpr ⟨⟨f, hfT⟩, hpf⟩
  have hiso_f : ∀ f : T, IsIso (φ' ∣_ (U.ι ⁻¹ᵁ
      (PrimeSpectrum.basicOpen f.1 : (Spec (.of A)).Opens))) := by
    intro ⟨f, hfT⟩
    let fB : B := ⟨f.1, hAB f.2⟩
    let _ : Algebra A (Localization.Away fB) :=
      ((algebraMap B (Localization.Away fB)).comp ι).toAlgebra
    have _ : IsLocalization.Away f (Localization.Away fB) :=
      isLocalization_away_of_subring_pow_mem hAB f (hclear f hfT)
    let eLoc : Localization.Away f ≃+* Localization.Away fB :=
      (IsLocalization.algEquiv (Submonoid.powers f)
        (Localization.Away f) (Localization.Away fB)).toRingEquiv
    have hloc_fac : eLoc.toRingHom.comp (algebraMap A (Localization.Away f)) =
        (algebraMap B (Localization.Away fB)).comp ι := by
      ext a
      exact (IsLocalization.algEquiv (Submonoid.powers f)
        (Localization.Away f) (Localization.Away fB)).commutes a
    -- Identify `φ ∣_ basicOpen f` with `Spec.map eLoc` up to isomorphisms.
    let aA : Spec (.of (Localization.Away f)) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))
    let aB : Spec (.of (Localization.Away fB)) ⟶ Spec (.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away fB)))
    have hopenA : IsOpenImmersion aA := IsOpenImmersion.of_isLocalization f
    have hopenB : IsOpenImmersion aB := IsOpenImmersion.of_isLocalization fB
    let bA : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen f
    let bB : (Spec (.of B)).Opens := PrimeSpectrum.basicOpen fB
    have hrA : Set.range aA = (bA : Set (Spec (.of A))) := by
      ext p
      exact Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f) p
    have hrB : Set.range aB = (bB : Set (Spec (.of B))) := by
      ext p
      exact Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Localization.Away fB) fB) p
    have hpre_f : φ ⁻¹ᵁ bA = bB := rfl
    let eA : Spec (.of (Localization.Away f)) ≅ bA.toScheme :=
      IsOpenImmersion.isoOfRangeEq aA bA.ι (by rw [hrA, Scheme.Opens.range_ι])
    let eB : Spec (.of (Localization.Away fB)) ≅ (φ ⁻¹ᵁ bA).toScheme :=
      IsOpenImmersion.isoOfRangeEq aB (φ ⁻¹ᵁ bA).ι
        (by rw [hrB, hpre_f, Scheme.Opens.range_ι])
    have hiso_φ : IsIso (φ ∣_ bA) := by
      have hsq : eB.inv ≫ Spec.map (CommRingCat.ofHom eLoc.toRingHom) ≫ eA.hom =
          φ ∣_ bA := by
        rw [← cancel_mono bA.ι]
        simp only [Category.assoc, morphismRestrict_ι]
        rw [IsOpenImmersion.isoOfRangeEq_hom_fac, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          hloc_fac, CommRingCat.ofHom_comp, Spec.map_comp]
        have hB : eB.inv ≫ aB = (φ ⁻¹ᵁ bA).ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
        rw [← Category.assoc, hB]
      rw [← hsq]
      have _ : IsIso (Spec.map (CommRingCat.ofHom eLoc.toRingHom)) :=
        inferInstanceAs (IsIso (Spec.map eLoc.toCommRingCatIso.hom))
      infer_instance
    -- Compare `φ' ∣_ (U.ι ⁻¹ᵁ bA)` with `φ ∣_ bA`.
    have hUle : bA ≤ U :=
      le_iSup₂ (f := fun g _ ↦ (PrimeSpectrum.basicOpen g : (Spec (.of A)).Opens)) f hfT
    have hUiso : IsIso (U.ι ∣_ bA) := by
      have _ : Epi (U.ι ∣_ bA).base := (TopCat.epi_iff_surjective _).mpr fun y ↦ by
        have hybA : bA.ι y ∈ (bA : Set (Spec (.of A))) := by
          rw [← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
        have hyU : bA.ι y ∈ Set.range U.ι := by
          rw [Scheme.Opens.range_ι]; exact hUle hybA
        obtain ⟨u, hu⟩ := hyU
        have hu_pre : u ∈ Set.range (U.ι ⁻¹ᵁ bA).ι := by
          rw [Scheme.Opens.range_ι]
          change U.ι u ∈ (bA : Set (Spec (.of A)))
          rw [hu]; exact hybA
        obtain ⟨z, hz⟩ := hu_pre
        refine ⟨z, bA.ι.isOpenEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, hz, hu]
      exact IsOpenImmersion.isIso (U.ι ∣_ bA)
    have hres_eq : (φ' ∣_ (U.ι ⁻¹ᵁ bA)) ≫ (U.ι ∣_ bA) =
        ((Spec (.of B)).isoOfEq (by rw [← hφ'_fac, Scheme.Hom.comp_preimage])).hom ≫
          (φ ∣_ bA) := by
      rw [← cancel_mono bA.ι]
      simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
        Scheme.isoOfEq_hom_ι_assoc, hφ'_fac]
    have _ : IsIso ((φ' ∣_ (U.ι ⁻¹ᵁ bA)) ≫ (U.ι ∣_ bA)) := by
      rw [hres_eq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (U.ι ∣_ bA)
  have hiso_φ' : IsIso φ' := by
    change MorphismProperty.isomorphisms Scheme φ'
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms Scheme) _ hcov]
    exact hiso_f
  have hopen_φ : IsOpenImmersion φ := by
    rw [← hφ'_fac]; infer_instance
  refine ⟨hopen_φ, ?_⟩
  change Set.range φ = (U : Set (Spec (.of A)))
  rw [← hφ'_fac, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr (ConcreteCategory.bijective_of_isIso φ'.base).2, Set.image_univ,
    Scheme.Opens.range_ι]

/-- Auxiliary structure packaging a finite family of subrings of a field `F` over a base subring
`R ⊆ F` with basic-open transition covers, ready to glue into an integral separated `R`-scheme. -/
structure SubringGlueInput (F : Type u) [Field F] where
  /-- Base subring of `F`. -/
  R : Subring F
  /-- Index type for the affine chart subrings. -/
  J : Type u
  /-- The chart index type `J` is finite. -/
  hJfin : Finite J
  /-- The chart index type `J` is nonempty. -/
  hJne : Nonempty J
  /-- Family of affine chart subrings of `F` over `R`. -/
  A : J → Subring F
  /-- Each affine chart subring `A i` contains the base subring `R`. -/
  hRA : ∀ i, R ≤ A i
  /-- Each affine chart subring `A i` is a finite-type `R`-algebra. -/
  hft : ∀ i, @Algebra.FiniteType R (A i) _ _ (Subring.inclusion (hRA i)).toAlgebra
  /-- Finite sets of elements generating the basic-open overlaps
  `Spec (A i ⊔ A j) ⊆ Spec (A i)`. -/
  T : ∀ i, J → Finset (A i)
  /-- Each `f ∈ T i j` clears denominators from `A i ⊔ A j` into `A i`. -/
  hclear : ∀ i j, ∀ f ∈ T i j, ∀ b : (A i ⊔ A j : Subring F),
    ∃ n : ℕ, (f : F) ^ n * (b : F) ∈ A i
  /-- The elements of `T i j` generate the unit ideal in `A i ⊔ A j`. -/
  hspan : ∀ i j, (1 : (A i ⊔ A j : Subring F)) ∈
    Ideal.span ((fun f : A i ↦ (⟨f.1, (le_sup_left : A i ≤ A i ⊔ A j) f.2⟩ :
      (A i ⊔ A j : Subring F))) '' (T i j : Set (A i)))

namespace SubringGlueInput

variable {F : Type u} [Field F] (G : SubringGlueInput F)

/-- Open immersion `Spec (A i ⊔ A j) ⟶ Spec (A i)` induced by the subring inclusion. -/
noncomputable def fMap (i j : G.J) :
    Spec (.of (G.A i ⊔ G.A j : Subring F)) ⟶ Spec (.of (G.A i)) :=
  Spec.map (CommRingCat.ofHom (Subring.inclusion (le_sup_left : G.A i ≤ G.A i ⊔ G.A j)))

/-- Each overlap morphism `fMap i j : Spec (A i ⊔ A j) ⟶ Spec (A i)` is an open immersion. -/
instance fMap_open (i j : G.J) : IsOpenImmersion (G.fMap i j) :=
  (isOpenImmersion_spec_inclusion_of_finset le_sup_left (G.T i j) (G.hclear i j) (G.hspan i j)).1

/-- The open range of `fMap i j` is the union of the basic opens `basicOpen f` for `f ∈ T i j`. -/
lemma fMap_opensRange (i j : G.J) :
    (G.fMap i j).opensRange =
      ⨆ f ∈ G.T i j, (PrimeSpectrum.basicOpen f : (Spec (.of (G.A i))).Opens) :=
  Opens.coe_inj.mp
    (isOpenImmersion_spec_inclusion_of_finset le_sup_left (G.T i j) (G.hclear i j) (G.hspan i j)).2

/-- Transition isomorphism `Spec (A i ⊔ A j) ⟶ Spec (A j ⊔ A i)` swapping the two factors. -/
noncomputable def tMap (i j : G.J) :
    Spec (.of (G.A i ⊔ G.A j : Subring F)) ⟶ Spec (.of (G.A j ⊔ G.A i : Subring F)) :=
  Spec.map (CommRingCat.ofHom
    (RingEquiv.subringCongr (sup_comm (a := G.A j) (b := G.A i))).toRingHom)

/-- Composing the function-field point `Spec F ⟶ Spec (A i ⊔ A j)` with `fMap i j` yields
`Spec F ⟶ Spec (A i)`. -/
@[reassoc (attr := simp)]
lemma spec_subtype_comp_fMap (i j : G.J) :
    Spec.map (CommRingCat.ofHom (G.A i ⊔ G.A j : Subring F).subtype) ≫ G.fMap i j =
      Spec.map (CommRingCat.ofHom (G.A i).subtype) := by
  dsimp only [fMap]; rw [← Spec.map_comp]; congr 1

/-- Composing the function-field point `Spec F ⟶ Spec (A i ⊔ A j)` with `tMap i j` yields
`Spec F ⟶ Spec (A j ⊔ A i)`. -/
@[reassoc (attr := simp)]
lemma spec_subtype_comp_tMap (i j : G.J) :
    Spec.map (CommRingCat.ofHom (G.A i ⊔ G.A j : Subring F).subtype) ≫ G.tMap i j =
      Spec.map (CommRingCat.ofHom (G.A j ⊔ G.A i : Subring F).subtype) := by
  dsimp only [tMap]; rw [← Spec.map_comp]; congr 1

/-- The self-transition morphism `tMap i i` is the identity. -/
@[simp]
lemma tMap_id (i : G.J) : G.tMap i i = 𝟙 _ := by
  dsimp only [tMap]
  have h : (RingEquiv.subringCongr (sup_comm (a := G.A i) (b := G.A i))).toRingHom =
      RingHom.id _ := by ext x; rfl
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-- Composing `tMap i j` with `tMap j i` yields the identity morphism. -/
@[reassoc (attr := simp)]
lemma tMap_comp (i j : G.J) : G.tMap i j ≫ G.tMap j i = 𝟙 _ := by
  dsimp only [tMap]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : ((RingEquiv.subringCongr (sup_comm (a := G.A j) (b := G.A i))).toRingHom.comp
      (RingEquiv.subringCongr (sup_comm (a := G.A i) (b := G.A j))).toRingHom) =
      RingHom.id _ := by ext x; rfl
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-- The image of `pullback.fst (fMap i j) (fMap i k) ≫ tMap i j` lands in the range of
`pullback.snd (fMap j k) (fMap j i)`. -/
lemma range_t'_sub (i j k : G.J) :
    Set.range (pullback.fst (G.fMap i j) (G.fMap i k) ≫ G.tMap i j) ⊆
      Set.range (pullback.snd (G.fMap j k) (G.fMap j i)) := by
  have _ : IsOpenImmersion (G.fMap i j) := G.fMap_open i j
  have _ : IsOpenImmersion (G.fMap i k) := G.fMap_open i k
  have _ : IsOpenImmersion (G.fMap j k) := G.fMap_open j k
  have _ : IsOpenImmersion (G.fMap j i) := G.fMap_open j i
  rintro _ ⟨p, rfl⟩
  rw [Scheme.Pullback.range_snd]
  -- Let `Q : PrimeSpectrum (A i ⊔ A j)` be `fst p`; then `fMap i j Q = fMap i k (snd p)`.
  let Q : PrimeSpectrum (G.A i ⊔ G.A j : Subring F) := pullback.fst (G.fMap i j) (G.fMap i k) p
  have hQ_ik : G.fMap i j Q ∈ Set.range (G.fMap i k) := by
    refine ⟨pullback.snd (G.fMap i j) (G.fMap i k) p, ?_⟩
    have h := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
      (pullback.condition (f := G.fMap i j) (g := G.fMap i k))) p
    exact h.symm
  have hQ_ik' : G.fMap i j Q ∈ (G.fMap i k).opensRange := hQ_ik
  rw [G.fMap_opensRange i k] at hQ_ik'
  obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hQ_ik'
  obtain ⟨hfT, hQf⟩ := Opens.mem_iSup.mp hf
  have hle_ij_l : G.A i ≤ G.A i ⊔ G.A j := le_sup_left
  have hle_ij_r : G.A j ≤ G.A i ⊔ G.A j := le_sup_right
  have hle_ik_r : G.A k ≤ G.A i ⊔ G.A k := le_sup_right
  -- `f ∈ T i k` and `(f : A i ⊔ A j) ∉ Q.asIdeal`.
  have hf_notQ : (⟨f.1, hle_ij_l f.2⟩ : (G.A i ⊔ G.A j : Subring F)) ∉ Q.asIdeal := hQf
  -- Need `fMap j i (tMap i j Q) ∈ (fMap j k).opensRange = ⨆ g ∈ T j k, basicOpen g`.
  change G.fMap j i (G.tMap i j Q) ∈ (G.fMap j k).opensRange
  rw [G.fMap_opensRange j k]
  by_contra hnot
  have hall : ∀ g ∈ G.T j k,
      (⟨g.1, hle_ij_r g.2⟩ : (G.A i ⊔ G.A j : Subring F)) ∈ Q.asIdeal := by
    intro g hgT
    by_contra hmem
    exact hnot (Opens.mem_iSup.mpr ⟨g, Opens.mem_iSup.mpr ⟨hgT, hmem⟩⟩)
  -- Express `1 = ∑ c_m * g_m` in `A j ⊔ A k` and clear denominators by `f^N`.
  have h1 := G.hspan j k
  rw [Finsupp.mem_span_image_iff_linearCombination] at h1
  obtain ⟨l, hl_supp, hl_eq⟩ := h1
  -- For each `g ∈ l.support`, `l g ∈ A j ⊔ A k` is cleared into `A i ⊔ A j` by some `f^n`.
  let clearRing : Subring F :=
    { carrier := {y : F | ∃ n : ℕ, (f : F) ^ n * y ∈ (G.A i ⊔ G.A j : Subring F)}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have h1' : (f : F) ^ (n + m) * (a + b) =
            (f : F) ^ m * ((f : F) ^ n * a) + (f : F) ^ n * ((f : F) ^ m * b) := by
          rw [pow_add]; ring
        rw [h1']
        exact add_mem (mul_mem (pow_mem (hle_ij_l f.2) m) hn)
          (mul_mem (pow_mem (hle_ij_l f.2) n) hm)
      neg_mem' := by
        rintro a ⟨n, hn⟩
        exact ⟨n, by rw [mul_neg]; exact neg_mem hn⟩
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have h1' : (f : F) ^ (n + m) * (a * b) = ((f : F) ^ n * a) * ((f : F) ^ m * b) := by
          rw [pow_add]; ring
        rw [h1']
        exact mul_mem hn hm }
  have hclear_le : G.A j ⊔ G.A k ≤ clearRing :=
    sup_le
      (fun z hz ↦ ⟨0, by simpa using hle_ij_r hz⟩)
      (fun z hz ↦ by
        obtain ⟨n, hn⟩ := G.hclear i k f hfT ⟨z, hle_ik_r hz⟩
        exact ⟨n, hle_ij_l hn⟩)
  have hclear_elem : ∀ y : (G.A j ⊔ G.A k : Subring F),
      ∃ n : ℕ, (f : F) ^ n * (y : F) ∈ (G.A i ⊔ G.A j : Subring F) :=
    fun y ↦ hclear_le y.2
  choose n_of hn_of using fun g : G.A j ↦ hclear_elem (l g)
  let N : ℕ := l.support.sup n_of
  have hN_mem : ∀ g ∈ l.support,
      (f : F) ^ N * ((l g : (G.A j ⊔ G.A k : Subring F)) : F) ∈
        (G.A i ⊔ G.A j : Subring F) := by
    intro g hg
    have hle : n_of g ≤ N := Finset.le_sup hg
    have hsplit : (f : F) ^ N * (l g : F) =
        (f : F) ^ (N - n_of g) * ((f : F) ^ (n_of g) * (l g : F)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    exact mul_mem (pow_mem (hle_ij_l f.2) _) (hn_of g)
  -- Now `(f : A i ⊔ A j)^N = ∑_{g ∈ l.support} (f^N * l g) * g ∈ Q.asIdeal`!
  have hfN_mem : (⟨f.1, hle_ij_l f.2⟩ : (G.A i ⊔ G.A j : Subring F)) ^ N ∈ Q.asIdeal := by
    have heq : (⟨f.1, hle_ij_l f.2⟩ : (G.A i ⊔ G.A j : Subring F)) ^ N =
        ∑ g ∈ l.support.attach,
          (⟨(f : F) ^ N * (l g.1 : F), hN_mem g.1 g.2⟩ : (G.A i ⊔ G.A j : Subring F)) *
            ⟨g.1.1, hle_ij_r g.1.2⟩ := by
      apply Subtype.ext
      have hl_val : ∑ g ∈ l.support, (l g : F) * (g.1 : F) = 1 := by
        have h := congrArg (G.A j ⊔ G.A k : Subring F).subtype hl_eq
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_mul] using h
      push_cast
      calc (f : F) ^ N = (f : F) ^ N * 1 := (mul_one _).symm
        _ = (f : F) ^ N * ∑ g ∈ l.support, (l g : F) * (g.1 : F) := by rw [hl_val]
        _ = ∑ g ∈ l.support, (f : F) ^ N * (l g : F) * (g.1 : F) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ by ring
        _ = ∑ g ∈ l.support.attach, (f : F) ^ N * (l g.1 : F) * (g.1.1 : F) :=
          (Finset.sum_attach l.support _).symm
    rw [heq]
    refine Q.asIdeal.sum_mem fun g _ ↦ Q.asIdeal.mul_mem_left _ (hall g.1 (hl_supp g.2))
  exact hf_notQ (Q.isPrime.mem_of_pow_mem N hfN_mem)

/-- Triple-overlap transition morphism `V_{ij} ×_{U_i} V_{ik} ⟶ V_{jk} ×_{U_j} V_{ji}`. -/
noncomputable def t'Map (i j k : G.J) :
    pullback (G.fMap i j) (G.fMap i k) ⟶ pullback (G.fMap j k) (G.fMap j i) :=
  have _ : IsOpenImmersion (G.fMap j k) := G.fMap_open j k
  IsOpenImmersion.lift (pullback.snd (G.fMap j k) (G.fMap j i))
    (pullback.fst (G.fMap i j) (G.fMap i k) ≫ G.tMap i j) (G.range_t'_sub i j k)

/-- Factoring `t'Map i j k` through `pullback.snd (fMap j k) (fMap j i)` recovers
`pullback.fst (fMap i j) (fMap i k) ≫ tMap i j`. -/
lemma t'Map_fac (i j k : G.J) :
    G.t'Map i j k ≫ pullback.snd (G.fMap j k) (G.fMap j i) =
      pullback.fst (G.fMap i j) (G.fMap i k) ≫ G.tMap i j := by
  have _ : IsOpenImmersion (G.fMap j k) := G.fMap_open j k
  exact IsOpenImmersion.lift_fac _ _ _

/-- The triple-overlap transition morphisms `t'Map` satisfy the cocycle condition. -/
lemma t'Map_cocycle (i j k : G.J) :
    G.t'Map i j k ≫ G.t'Map j k i ≫ G.t'Map k i j = 𝟙 _ := by
  let η : ∀ a : G.J, Spec (.of F) ⟶ Spec (.of (G.A a)) := fun a ↦
    Spec.map (CommRingCat.ofHom (G.A a).subtype)
  let η2 : ∀ a b : G.J, Spec (.of F) ⟶ Spec (.of (G.A a ⊔ G.A b : Subring F)) := fun a b ↦
    Spec.map (CommRingCat.ofHom (G.A a ⊔ G.A b : Subring F).subtype)
  have hη2_f : ∀ a b : G.J, η2 a b ≫ G.fMap a b = η a := fun a b ↦ by
    dsimp only [η, η2, fMap]; rw [← Spec.map_comp]; congr 1
  have hη2_t : ∀ a b : G.J, η2 a b ≫ G.tMap a b = η2 b a := fun a b ↦ by
    dsimp only [η2, tMap]; rw [← Spec.map_comp]; congr 1
  let η3 : ∀ a b c : G.J, Spec (.of F) ⟶ pullback (G.fMap a b) (G.fMap a c) := fun a b c ↦
    pullback.lift (η2 a b) (η2 a c) (by rw [hη2_f, hη2_f])
  have hη3_t' : ∀ a b c : G.J, η3 a b c ≫ G.t'Map a b c = η3 b c a := fun a b c ↦ by
    rw [← cancel_mono (pullback.snd (G.fMap b c) (G.fMap b a)), Category.assoc, G.t'Map_fac,
      ← Category.assoc, pullback.lift_fst, hη2_t, pullback.lift_snd]
  have hη_eq : η3 i j k ≫ (G.t'Map i j k ≫ G.t'Map j k i ≫ G.t'Map k i j) ≫
      pullback.snd (G.fMap i j) (G.fMap i k) =
      η3 i j k ≫ 𝟙 _ ≫ pullback.snd (G.fMap i j) (G.fMap i k) := by
    rw [← Category.assoc, ← Category.assoc, hη3_t', ← Category.assoc, hη3_t', hη3_t',
      Category.id_comp]
  -- `pullback (fMap i j) (fMap i k)` is an integral open subscheme of `Spec (A i)`, and
  -- `η3 i j k` hits its generic point; cancel `pullback.snd` to land in affine `Spec`.
  rw [← cancel_mono (pullback.snd (G.fMap i j) (G.fMap i k))]
  have _ : IsReduced (pullback (G.fMap i j) (G.fMap i k)) :=
    isReduced_of_isOpenImmersion (pullback.fst (G.fMap i j) (G.fMap i k) ≫ G.fMap i j)
  have _ : IsDominant (η3 i j k) := by
    refine ⟨fun x ↦ mem_closure_iff.mpr fun U hU hxU ↦ ?_⟩
    let ι3 := pullback.fst (G.fMap i j) (G.fMap i k) ≫ G.fMap i j
    have hι3_open : IsOpen (ι3 '' U) := ι3.isOpenEmbedding.isOpenMap U hU
    have hι3_ne : (ι3 '' U).Nonempty := ⟨ι3 x, x, hxU, rfl⟩
    have hbot : (⊥ : PrimeSpectrum (G.A i)) ∈ ι3 '' U := by
      have hgen := genericPoint_spec (Spec (.of (G.A i)))
      rw [genericPoint_eq_bot_of_affine] at hgen
      exact (hgen.mem_open_set_iff hι3_open).mpr (by simpa using hι3_ne)
    obtain ⟨y, hyU, hybot⟩ := hbot
    refine ⟨y, hyU, ?_⟩
    have hcomp : η3 i j k ≫ ι3 = η i := by
      dsimp only [ι3, η3]; rw [← Category.assoc, pullback.lift_fst, hη2_f]
    let botF : Spec (.of F) := (⊥ : PrimeSpectrum F)
    let botAi : Spec (.of (G.A i)) := (⊥ : PrimeSpectrum (G.A i))
    have hpt : ι3 (η3 i j k botF) = botAi := by
      rw [← Scheme.Hom.comp_apply, hcomp]
      apply PrimeSpectrum.ext
      ext a
      change (a : F) = 0 ↔ a = 0
      exact ZeroMemClass.coe_eq_zero
    exact ⟨botF, ι3.isOpenEmbedding.injective (hpt.trans hybot.symm)⟩
  exact AlgebraicGeometry.ext_of_isDominant (η3 i j k) hη_eq

/-- The `Scheme.GlueData` gluing `Spec (A i)` along `Spec (A i ⊔ A j)`. -/
noncomputable abbrev glueData : Scheme.GlueData.{u} where
  J := G.J
  U i := Spec (.of (G.A i))
  V p := Spec (.of (G.A p.1 ⊔ G.A p.2 : Subring F))
  f i j := G.fMap i j
  f_id i := by
    let e : (G.A i ⊔ G.A i : Subring F) ≃+* G.A i :=
      RingEquiv.subringCongr (sup_idem (a := G.A i))
    have h : G.fMap i i = Spec.map e.symm.toCommRingCatIso.hom := by
      dsimp only [fMap]; congr 1
    rw [h]; infer_instance
  f_open i j := G.fMap_open i j
  f_mono i j := by
    have _ : IsOpenImmersion (G.fMap i j) := G.fMap_open i j
    infer_instance
  t i j := G.tMap i j
  t_id i := G.tMap_id i
  t' i j k := G.t'Map i j k
  t_fac i j k := G.t'Map_fac i j k
  cocycle i j k := G.t'Map_cocycle i j k

/-- The glued scheme obtained from the affine charts `Spec (A i)`. -/
noncomputable abbrev glued : Scheme.{u} := G.glueData.glued

/-- The structural morphism `G.glued ⟶ Spec R` obtained by gluing `Spec (A i) ⟶ Spec R`. -/
noncomputable def toSpecR : G.glued ⟶ Spec (.of G.R) :=
  G.glueData.openCover.glueMorphisms
    (fun i ↦ Spec.map (CommRingCat.ofHom (Subring.inclusion (G.hRA i))))
    (fun i j ↦ by
      change pullback.fst (G.glueData.ι i) (G.glueData.ι j) ≫
          Spec.map (CommRingCat.ofHom (Subring.inclusion (G.hRA i))) =
        pullback.snd (G.glueData.ι i) (G.glueData.ι j) ≫
          Spec.map (CommRingCat.ofHom (Subring.inclusion (G.hRA j)))
      let e : pullback (G.glueData.ι i) (G.glueData.ι j) ≅
          Spec (.of (G.A i ⊔ G.A j : Subring F)) :=
        (limit.isLimit _).conePointUniqueUpToIso (G.glueData.vPullbackConeIsLimit i j)
      rw [← cancel_epi e.inv]
      have h1 : e.inv ≫ pullback.fst (G.glueData.ι i) (G.glueData.ι j) = G.fMap i j :=
        (limit.isLimit _).conePointUniqueUpToIso_inv_comp (G.glueData.vPullbackConeIsLimit i j)
          WalkingCospan.left
      have h2 : e.inv ≫ pullback.snd (G.glueData.ι i) (G.glueData.ι j) =
          G.tMap i j ≫ G.fMap j i :=
        (limit.isLimit _).conePointUniqueUpToIso_inv_comp (G.glueData.vPullbackConeIsLimit i j)
          WalkingCospan.right
      rw [← Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
      dsimp only [fMap, tMap]
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1)

/-- Restricting `toSpecR` to the `i`-th affine chart `Spec (A i)` recovers the spectrum of the
inclusion `R ≤ A i`. -/
@[reassoc (attr := simp)]
lemma ι_toSpecR (i : G.J) :
    G.glueData.ι i ≫ G.toSpecR = Spec.map (CommRingCat.ofHom (Subring.inclusion (G.hRA i))) :=
  G.glueData.openCover.ι_glueMorphisms _ _ i

/-- The glued scheme `G.glued` is quasi-compact. -/
lemma compactSpace_glued : CompactSpace G.glued := by
  have _ : Finite G.J := G.hJfin
  refine ⟨?_⟩
  have huniv : (Set.univ : Set G.glued) = ⋃ i : G.J, Set.range (G.glueData.ι i) := by
    ext x
    simp only [Set.mem_univ, true_iff]
    exact Set.mem_iUnion.mpr (G.glueData.ι_jointly_surjective x)
  rw [huniv]
  exact isCompact_iUnion fun i ↦ by
    rw [← Set.image_univ]
    exact isCompact_univ.image (G.glueData.ι i).continuous

/-- The glued scheme `G.glued` is integral. -/
lemma isIntegral_glued : IsIntegral G.glued := by
  have _ : ∀ i : G.glueData.openCover.I₀, IsReduced (G.glueData.openCover.X i) := fun i ↦
    inferInstanceAs (IsReduced (Spec (.of (G.A i))))
  have hred : IsReduced G.glued := IsReduced.of_openCover G.glued G.glueData.openCover
  have hirr : IrreducibleSpace G.glued := by
    obtain ⟨i₀⟩ := G.hJne
    let botA : ∀ i : G.J, Spec (.of (G.A i)) := fun i ↦ (⊥ : PrimeSpectrum (G.A i))
    let η : G.glued := G.glueData.ι i₀ (botA i₀)
    have hη_eq : ∀ i : G.J, G.glueData.ι i (botA i) = η := by
      intro i
      rw [G.glueData.ι_eq_iff]
      refine ⟨(⊥ : PrimeSpectrum (G.A i ⊔ G.A i₀ : Subring F)), ?_, ?_⟩
      · apply PrimeSpectrum.ext; ext a
        change (⟨a.1, (le_sup_left : G.A i ≤ G.A i ⊔ G.A i₀) a.2⟩ :
          (G.A i ⊔ G.A i₀ : Subring F)) = 0 ↔ a = 0
        rw [← ZeroMemClass.coe_eq_zero, ← ZeroMemClass.coe_eq_zero]
      · apply PrimeSpectrum.ext; ext a
        change (⟨a.1, (le_sup_right : G.A i₀ ≤ G.A i ⊔ G.A i₀) a.2⟩ :
          (G.A i ⊔ G.A i₀ : Subring F)) = 0 ↔ a = 0
        rw [← ZeroMemClass.coe_eq_zero, ← ZeroMemClass.coe_eq_zero]
    have hη_mem : ∀ U : Set G.glued, IsOpen U → U.Nonempty → η ∈ U := by
      intro U hU ⟨x, hxU⟩
      obtain ⟨i, y, rfl⟩ := G.glueData.ι_jointly_surjective x
      have hopen : IsOpen (G.glueData.ι i ⁻¹' U) := hU.preimage (G.glueData.ι i).continuous
      have hgen := genericPoint_spec (Spec (.of (G.A i)))
      rw [genericPoint_eq_bot_of_affine] at hgen
      have hbot : botA i ∈ G.glueData.ι i ⁻¹' U :=
        (hgen.mem_open_set_iff hopen).mpr ⟨y, trivial, hxU⟩
      rw [← hη_eq i]
      exact hbot
    exact { isPreirreducible_univ := fun U V hU hV hUne hVne ↦
              ⟨η, trivial, hη_mem U hU (by simpa using hUne),
                hη_mem V hV (by simpa using hVne)⟩
            toNonempty := ⟨η⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced G.glued

/-- The structural morphism `G.toSpecR : G.glued ⟶ Spec R` is locally of finite type. -/
lemma locallyOfFiniteType_toSpecR : LocallyOfFiniteType G.toSpecR := by
  have _ : ∀ i : G.glueData.openCover.I₀, IsAffine (G.glueData.openCover.X i) := fun i ↦
    inferInstanceAs (IsAffine (Spec (.of (G.A i))))
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) G.glueData.openCover ?_
  intro i
  change (G.glueData.ι i ≫ G.toSpecR).appTop.hom.FiniteType
  rw [← HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType),
    G.ι_toSpecR i, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact G.hft i

/-- The structural morphism `G.toSpecR : G.glued ⟶ Spec R` is separated. -/
lemma isSeparated_toSpecR : IsSeparated G.toSpecR := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight G.glueData.openCover G.glueData.openCover
      G.toSpecR G.toSpecR) ?_⟩
  rintro ⟨(i : G.J), (j : G.J)⟩
  change IsClosedImmersion (pullback.snd (pullback.diagonal G.toSpecR)
    (pullback.map (G.glueData.ι i ≫ G.toSpecR) (G.glueData.ι j ≫ G.toSpecR)
      G.toSpecR G.toSpecR (G.glueData.ι i) (G.glueData.ι j) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)))
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (pullbackDiagonalMapIdIso (G.glueData.ι i) (G.glueData.ι j) G.toSpecR).inv) _).mp ?_
  let _ : Algebra G.R (G.A i) := (Subring.inclusion (G.hRA i)).toAlgebra
  let _ : Algebra G.R (G.A j) := (Subring.inclusion (G.hRA j)).toAlgebra
  let _ : Algebra G.R (G.A i ⊔ G.A j : Subring F) :=
    (Subring.inclusion ((G.hRA i).trans le_sup_left)).toAlgebra
  let e₁ : pullback (G.glueData.ι i ≫ G.toSpecR) (G.glueData.ι j ≫ G.toSpecR) ≅
      Spec (.of (TensorProduct G.R (G.A i) (G.A j))) :=
    pullback.congrHom (G.ι_toSpecR i) (G.ι_toSpecR j) ≪≫
      pullbackSpecIso G.R (G.A i) (G.A j)
  let e₂ : pullback (G.glueData.ι i) (G.glueData.ι j) ≅
      Spec (.of (G.A i ⊔ G.A j : Subring F)) :=
    (limit.isLimit _).conePointUniqueUpToIso (G.glueData.vPullbackConeIsLimit i j)
  refine (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom).mp ?_
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv _).mp ?_
  let mulL : G.A i →ₐ[G.R] (G.A i ⊔ G.A j : Subring F) :=
    { Subring.inclusion (le_sup_left : G.A i ≤ G.A i ⊔ G.A j) with
      commutes' := fun _ ↦ rfl }
  let mulR : G.A j →ₐ[G.R] (G.A i ⊔ G.A j : Subring F) :=
    { Subring.inclusion (le_sup_right : G.A j ≤ G.A i ⊔ G.A j) with
      commutes' := fun _ ↦ rfl }
  let μ : TensorProduct G.R (G.A i) (G.A j) →+* (G.A i ⊔ G.A j : Subring F) :=
    (Algebra.TensorProduct.lift mulL mulR (fun _ _ ↦ Commute.all _ _)).toRingHom
  have hμ_surj : Function.Surjective μ := by
    let S : Subring F := μ.range.map (G.A i ⊔ G.A j : Subring F).subtype
    have hle : G.A i ⊔ G.A j ≤ S :=
      sup_le
        (fun y hy ↦ ⟨⟨y, (le_sup_left : G.A i ≤ G.A i ⊔ G.A j) hy⟩,
          ⟨⟨y, hy⟩ ⊗ₜ[G.R] 1, Subtype.ext (by simp [μ, mulL]; rfl)⟩, rfl⟩)
        (fun y hy ↦ ⟨⟨y, (le_sup_right : G.A j ≤ G.A i ⊔ G.A j) hy⟩,
          ⟨1 ⊗ₜ[G.R] ⟨y, hy⟩, Subtype.ext (by simp [μ, mulR]; rfl)⟩, rfl⟩)
    rintro ⟨x, hx⟩
    obtain ⟨y, ⟨u, hu⟩, hyx⟩ := hle hx
    exact ⟨u, hu.trans (Subtype.ext hyx)⟩
  convert IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom μ) hμ_surj using 1
  rw [← cancel_mono e₁.inv]
  apply pullback.hom_ext
  · have hdiag : (pullbackDiagonalMapIdIso (G.glueData.ι i) (G.glueData.ι j) G.toSpecR).inv ≫
        pullback.snd _ _ ≫ pullback.fst _ _ = pullback.fst _ _ :=
      pullbackDiagonalMapIdIso_inv_snd_fst _ _ _
    have h1 : e₂.inv ≫ pullback.fst (G.glueData.ι i) (G.glueData.ι j) = G.fMap i j :=
      (limit.isLimit _).conePointUniqueUpToIso_inv_comp (G.glueData.vPullbackConeIsLimit i j)
        WalkingCospan.left
    have hR : Spec.map (CommRingCat.ofHom μ) ≫ e₁.inv ≫ pullback.fst _ _ = G.fMap i j := by
      have hcf : (pullback.congrHom (G.ι_toSpecR i) (G.ι_toSpecR j)).inv ≫ pullback.fst _ _ =
          pullback.fst _ _ := by simp
      dsimp only [e₁]
      rw [Iso.trans_inv, Category.assoc, hcf, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      dsimp only [fMap]
      congr 1; ext a; simp [μ, mulL]; rfl
    rw [Category.assoc, Category.assoc, Category.assoc, e₁.hom_inv_id_assoc, Category.assoc,
      hdiag, h1, Category.assoc, hR]
  · have hdiag : (pullbackDiagonalMapIdIso (G.glueData.ι i) (G.glueData.ι j) G.toSpecR).inv ≫
        pullback.snd _ _ ≫ pullback.snd _ _ = pullback.snd _ _ :=
      pullbackDiagonalMapIdIso_inv_snd_snd _ _ _
    have h1 : e₂.inv ≫ pullback.snd (G.glueData.ι i) (G.glueData.ι j) =
        G.tMap i j ≫ G.fMap j i :=
      (limit.isLimit _).conePointUniqueUpToIso_inv_comp (G.glueData.vPullbackConeIsLimit i j)
        WalkingCospan.right
    have hR : Spec.map (CommRingCat.ofHom μ) ≫ e₁.inv ≫ pullback.snd _ _ =
        G.tMap i j ≫ G.fMap j i := by
      have hcs : (pullback.congrHom (G.ι_toSpecR i) (G.ι_toSpecR j)).inv ≫ pullback.snd _ _ =
          pullback.snd _ _ := by simp
      dsimp only [e₁]
      rw [Iso.trans_inv, Category.assoc, hcs, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      dsimp only [fMap, tMap]
      rw [← Spec.map_comp]
      congr 1; ext b; simp [μ, mulR]; rfl
    rw [Category.assoc, Category.assoc, Category.assoc, e₁.hom_inv_id_assoc, Category.assoc,
      hdiag, h1, Category.assoc, hR]

end SubringGlueInput

end SubringGluing

end AlgebraicGeometry
