module

public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.CongruenceAveraging
public import Mathlib.Order.Zorn

/-!
# Normalized Unramified Principal Series and Canonical Irreducible Subquotients

For a discrete valuation ring `𝒪` with finite residue field of cardinality `q ≥ 2` and fraction
field `F`, this module constructs the normalized unramified principal series representation
`UnramifiedPrincipalSeries 𝒪 F n z` attached to any tuple of nonzero Satake parameters
`z : Fin n → ℂˣ`, proves that its `GL_n(𝒪)`-fixed subspace is `1`-dimensional (`sphericalLineEquiv`)
spanned by `canonicalSphericalVec 𝒪 F n z` with joint spherical Hecke eigenvalue
`laurentEval z (satakeConstantTransform 𝒪 F n h)`, constructs its canonical unramified irreducible
smooth subquotient `CanonicalUnramifiedQuotient 𝒪 F n z` via Zorn's lemma, proves `1`-dimensionality
and the joint Hecke eigenvalue formula on `J(z)^{GL_n(𝒪)}`, and exhibits closed rank-`2` `2`-adic
and `3`-adic ground producers under standard Lean axioms.

## Main declarations

* `SphericalHecke.unramifiedPrincipalSeriesSubmodule`,
  `SphericalHecke.UnramifiedPrincipalSeries`, `SphericalHecke.canonicalSphericalVec`,
  `SphericalHecke.sphericalLineEquiv`, `SphericalHecke.sphericalHeckeAction_canonicalSphericalVec`:
  normalized unramified principal series, `1`-dimensional spherical line, and Hecke eigenvalues.
* `SphericalHecke.sphericalGeneratedSubmodule`, `SphericalHecke.maxProperInvariantSubmodule`,
  `SphericalHecke.CanonicalUnramifiedQuotient`, `SphericalHecke.quotientSphericalVec`,
  `SphericalHecke.isIrreducibleRep_canonicalUnramifiedQuotient`,
  `SphericalHecke.quotientSphericalLineEquiv`,
  `SphericalHecke.sphericalHeckeAction_quotientSphericalVec`: canonical unramified irreducible
  smooth subquotient and joint Hecke eigenvalue theorem.
* `SphericalHecke.padicPrimeResidueFinite`,
  `SphericalHecke.padicTwoPrincipalSphericalVec`, `SphericalHecke.padicThreePrincipalSphericalVec`,
  `SphericalHecke.padicTwoQuotientSphericalVec`, `SphericalHecke.padicThreeQuotientSphericalVec`:
  closed concrete rank-`2` `2`-adic and `3`-adic ground producers.
-/

@[expose] public section

noncomputable section

namespace SphericalHecke

/-! ### 1. Normalized Unramified Principal Series `I(z)` and Joint Hecke Eigenvalues -/

/-- The `ℂ`-submodule of right-smooth functions `φ : GL_n(F) → ℂ` transforming on the left under
`b ∈ B_n(F)` by the normalized unramified character `δ_B^(1/2) χ_z`. -/
def unramifiedPrincipalSeriesSubmodule (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {φ |
    (∀ b : borelGL F n, ∀ g : GL (Fin n) F,
      φ (b.1 * g) =
        ((modularHalfWeight 𝒪 (borelWeight 𝒪 F b) : ℂ) * laurentMonomial z (borelWeight 𝒪 F b)) *
          φ g) ∧
    (∀ {ϖ : 𝒪}, Irreducible ϖ →
      ∃ m : ℕ, ∀ k ∈ congruenceGL 𝒪 F ϖ n m, ∀ g : GL (Fin n) F, φ (g * k) = φ g)}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ ↦ ⟨0, fun _ _ _ ↦ rfl⟩⟩
  add_mem' h₁ h₂ :=
    ⟨fun b g ↦ by simp only [Pi.add_apply, h₁.1 b g, h₂.1 b g, mul_add],
      fun {ϖ} hϖ ↦ by
        obtain ⟨m₁, hm₁⟩ := h₁.2 hϖ
        obtain ⟨m₂, hm₂⟩ := h₂.2 hϖ
        refine ⟨max m₁ m₂, fun k hk g ↦ ?_⟩
        simp only [Pi.add_apply]
        rw [hm₁ k (congruenceGL_antitone ϖ n (le_max_left m₁ m₂) hk) g,
          hm₂ k (congruenceGL_antitone ϖ n (le_max_right m₁ m₂) hk) g]⟩
  smul_mem' c φ hφ :=
    ⟨fun b g ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hφ.1 b g]
        ring,
      fun hϖ ↦ by
        obtain ⟨m, hm⟩ := hφ.2 hϖ
        exact ⟨m, fun k hk g ↦ by simp [hm k hk g]⟩⟩

/-- Normalized unramified principal series representation
`I(z) = Ind_{B_n(F)}^{GL_n(F)}(δ_B^(1/2) χ_z)`. -/
def UnramifiedPrincipalSeries (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) : Type _ :=
  ↥(unramifiedPrincipalSeriesSubmodule 𝒪 F n z)

/-- Function coercion on `UnramifiedPrincipalSeries 𝒪 F n z`. -/
scoped instance instFunLikeUnramifiedPrincipalSeries {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    FunLike (UnramifiedPrincipalSeries 𝒪 F n z) (GL (Fin n) F) ℂ where
  coe φ := φ.1
  coe_injective _ _ h := Subtype.ext h

/-- Extensionality for `UnramifiedPrincipalSeries 𝒪 F n z`. -/
theorem UnramifiedPrincipalSeries.ext {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    {φ₁ φ₂ : UnramifiedPrincipalSeries 𝒪 F n z} (h : ∀ g : GL (Fin n) F, φ₁ g = φ₂ g) :
    φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

/-- Left `B_n(F)`-equivariance of any `φ : UnramifiedPrincipalSeries 𝒪 F n z`. -/
theorem UnramifiedPrincipalSeries.borel_equivariant {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    (φ : UnramifiedPrincipalSeries 𝒪 F n z) (b : borelGL F n) (g : GL (Fin n) F) :
    φ (b.1 * g) =
      ((modularHalfWeight 𝒪 (borelWeight 𝒪 F b) : ℂ) * laurentMonomial z (borelWeight 𝒪 F b)) *
        φ g :=
  φ.2.1 b g

/-- Right congruence smoothness of any `φ : UnramifiedPrincipalSeries 𝒪 F n z`. -/
theorem UnramifiedPrincipalSeries.smooth_right {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    (φ : UnramifiedPrincipalSeries 𝒪 F n z) {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ∃ m : ℕ, ∀ k ∈ congruenceGL 𝒪 F ϖ n m, ∀ g : GL (Fin n) F, φ (g * k) = φ g :=
  φ.2.2 hϖ

/-- Additive commutative group structure on `UnramifiedPrincipalSeries 𝒪 F n z`. -/
scoped instance instAddCommGroupUnramifiedPrincipalSeries {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    AddCommGroup (UnramifiedPrincipalSeries 𝒪 F n z) :=
  inferInstanceAs (AddCommGroup ↥(unramifiedPrincipalSeriesSubmodule 𝒪 F n z))

/-- `ℂ`-vector space structure on `UnramifiedPrincipalSeries 𝒪 F n z`. -/
scoped instance instModuleComplexUnramifiedPrincipalSeries {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    Module ℂ (UnramifiedPrincipalSeries 𝒪 F n z) :=
  inferInstanceAs (Module ℂ ↥(unramifiedPrincipalSeriesSubmodule 𝒪 F n z))

/-- Right-translation `GL_n(F)`-action `(g • φ)(x) = φ(x * g)` on `UnramifiedPrincipalSeries`. -/
scoped instance instDistribMulActionGLUnramifiedPrincipalSeries {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    DistribMulAction (GL (Fin n) F) (UnramifiedPrincipalSeries 𝒪 F n z) where
  smul g φ :=
    ⟨fun x ↦ φ (x * g),
      ⟨fun b x ↦ by
          dsimp only
          rw [mul_assoc b.1 x g]
          exact φ.borel_equivariant b (x * g),
        fun {ϖ} hϖ ↦ by
          obtain ⟨r, hr⟩ := φ.smooth_right hϖ
          obtain ⟨M, _, hconj⟩ := exists_conj_congruenceGL_le hϖ g⁻¹ r
          refine ⟨M, fun k hk x ↦ ?_⟩
          dsimp only
          have hk_g : g⁻¹ * k * g ∈ congruenceGL 𝒪 F ϖ n r := by
            simpa using hconj k hk
          have heq : x * k * g = (x * g) * (g⁻¹ * k * g) := by simp [mul_assoc]
          rw [heq]
          exact hr _ hk_g (x * g)⟩⟩
  one_smul φ := UnramifiedPrincipalSeries.ext fun x ↦ by
    change φ (x * 1) = φ x
    rw [mul_one]
  mul_smul g₁ g₂ φ := UnramifiedPrincipalSeries.ext fun x ↦ by
    change φ (x * (g₁ * g₂)) = φ (x * g₁ * g₂)
    rw [mul_assoc]
  smul_zero _ := UnramifiedPrincipalSeries.ext fun _ ↦ rfl
  smul_add _ _ _ := UnramifiedPrincipalSeries.ext fun _ ↦ rfl

/-- Commutativity of `ℂ`-scalars and `GL_n(F)`-translations on `UnramifiedPrincipalSeries`. -/
scoped instance instSMulCommClassUnramifiedPrincipalSeries {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    SMulCommClass ℂ (GL (Fin n) F) (UnramifiedPrincipalSeries 𝒪 F n z) where
  smul_comm _ _ _ := UnramifiedPrincipalSeries.ext fun _ ↦ rfl

@[scoped simp]
theorem UnramifiedPrincipalSeries.zero_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} (x : GL (Fin n) F) :
    (0 : UnramifiedPrincipalSeries 𝒪 F n z) x = 0 :=
  rfl

@[scoped simp]
theorem UnramifiedPrincipalSeries.add_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    (φ₁ φ₂ : UnramifiedPrincipalSeries 𝒪 F n z) (x : GL (Fin n) F) :
    (φ₁ + φ₂) x = φ₁ x + φ₂ x :=
  rfl

@[scoped simp]
theorem UnramifiedPrincipalSeries.smul_gl_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    (g : GL (Fin n) F) (φ : UnramifiedPrincipalSeries 𝒪 F n z) (x : GL (Fin n) F) :
    (g • φ) x = φ (x * g) :=
  rfl

@[scoped simp]
theorem UnramifiedPrincipalSeries.smul_complex_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    (c : ℂ) (φ : UnramifiedPrincipalSeries 𝒪 F n z) (x : GL (Fin n) F) :
    (c • φ) x = c * φ x :=
  rfl

/-- Every `UnramifiedPrincipalSeries 𝒪 F n z` is a smooth `GL_n(F)`-representation. -/
theorem isSmoothRep_unramifiedPrincipalSeries (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    IsSmoothRep 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z) := by
  intro φ _ hϖ
  obtain ⟨m, hm⟩ := φ.smooth_right hϖ
  exact ⟨m, fun k hk ↦ UnramifiedPrincipalSeries.ext fun g ↦ hm k hk g⟩

/-- The canonical normalized `GL_n(𝒪)`-spherical vector `φ_z^0 ∈ UnramifiedPrincipalSeries 𝒪 F n z`
satisfying `φ_z^0(1) = 1`. -/
def canonicalSphericalVec (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    UnramifiedPrincipalSeries 𝒪 F n z :=
  ⟨fun g ↦
      (modularHalfWeight 𝒪 (iwasawaWeight 𝒪 F (QuotientGroup.mk g)) : ℂ) *
        laurentMonomial z (iwasawaWeight 𝒪 F (QuotientGroup.mk g)),
    ⟨fun b g ↦ by
        dsimp only
        have hwt : iwasawaWeight 𝒪 F (QuotientGroup.mk (b.1 * g)) =
            borelWeight 𝒪 F b + iwasawaWeight 𝒪 F (QuotientGroup.mk g) :=
          iwasawaWeight_smul_of_mem_borel b.2 (QuotientGroup.mk g)
        rw [hwt, modularHalfWeight_add, Units.val_mul, laurentMonomial_add]
        ring,
      fun {ϖ} _ ↦ ⟨0, fun k hk g ↦ by
        dsimp only
        rw [congruenceGL_zero] at hk
        have hmk :
            (QuotientGroup.mk (g * k) : GL (Fin n) F ⧸ integralGL 𝒪 F n) = QuotientGroup.mk g := by
          rw [QuotientGroup.eq]
          simpa [mul_assoc] using (integralGL 𝒪 F n).inv_mem hk
        rw [hmk]⟩⟩⟩

/-- Pointwise evaluation formula for `canonicalSphericalVec 𝒪 F n z`. -/
theorem canonicalSphericalVec_apply (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) (g : GL (Fin n) F) :
    canonicalSphericalVec 𝒪 F n z g =
      (modularHalfWeight 𝒪 (iwasawaWeight 𝒪 F (QuotientGroup.mk g)) : ℂ) *
        laurentMonomial z (iwasawaWeight 𝒪 F (QuotientGroup.mk g)) :=
  rfl

@[scoped simp]
theorem canonicalSphericalVec_one (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    canonicalSphericalVec 𝒪 F n z 1 = 1 := by
  rw [canonicalSphericalVec_apply]
  simp

/-- `canonicalSphericalVec 𝒪 F n z` is nonzero (`φ_z^0(1) = 1 ≠ 0`). -/
theorem canonicalSphericalVec_ne_zero (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    canonicalSphericalVec 𝒪 F n z ≠ 0 := by
  intro h0
  have h1 := congrArg (fun φ : UnramifiedPrincipalSeries 𝒪 F n z ↦ φ 1) h0
  rw [canonicalSphericalVec_one, UnramifiedPrincipalSeries.zero_apply] at h1
  exact one_ne_zero h1

/-- `canonicalSphericalVec 𝒪 F n z` belongs to `sphericalSubspace`. -/
theorem canonicalSphericalVec_mem_spherical (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    canonicalSphericalVec 𝒪 F n z ∈
      sphericalSubspace 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z) := by
  intro k hk
  apply UnramifiedPrincipalSeries.ext
  intro g
  rw [UnramifiedPrincipalSeries.smul_gl_apply, canonicalSphericalVec_apply,
    canonicalSphericalVec_apply]
  have hmk :
      (QuotientGroup.mk (g * k) : GL (Fin n) F ⧸ integralGL 𝒪 F n) = QuotientGroup.mk g := by
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using (integralGL 𝒪 F n).inv_mem hk
  rw [hmk]

/-- By the Iwasawa decomposition `GL_n(F) = B_n(F) GL_n(𝒪)`, every `GL_n(𝒪)`-fixed vector `φ ∈ I(z)`
satisfies `φ = φ(1) • canonicalSphericalVec 𝒪 F n z`. -/
theorem eq_smul_canonicalSphericalVec_of_mem_spherical {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    {φ : UnramifiedPrincipalSeries 𝒪 F n z}
    (hφ : φ ∈ sphericalSubspace 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z)) :
    φ = φ 1 • canonicalSphericalVec 𝒪 F n z := by
  apply UnramifiedPrincipalSeries.ext
  intro g
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_borel_mul_integralGL (𝒪 := 𝒪) g
  have hφ_bk : φ (b * k) = φ (b * 1) := by
    have hfix := congrArg (fun ψ : UnramifiedPrincipalSeries 𝒪 F n z ↦ ψ b) (hφ k hk)
    rw [UnramifiedPrincipalSeries.smul_gl_apply] at hfix
    simpa [mul_one] using hfix
  rw [hφ_bk, φ.borel_equivariant ⟨b, hb⟩ 1, UnramifiedPrincipalSeries.smul_complex_apply,
    canonicalSphericalVec_apply]
  have hmk : (QuotientGroup.mk (b * k) : GL (Fin n) F ⧸ integralGL 𝒪 F n) =
      QuotientGroup.mk b := by
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using (integralGL 𝒪 F n).inv_mem hk
  rw [hmk, iwasawaWeight_mk_of_mem_borel hb]
  ring

/-- `1`-dimensionality of the spherical line `I(z)^{GL_n(𝒪)} ≃ₗ[ℂ] ℂ` via `c ↦ c • φ_z^0`. -/
def sphericalLineEquiv (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    ℂ ≃ₗ[ℂ] sphericalSubspace 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z) where
  toFun c :=
    ⟨c • canonicalSphericalVec 𝒪 F n z,
      (sphericalSubspace 𝒪 F n _).smul_mem c (canonicalSphericalVec_mem_spherical 𝒪 F n z)⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' a b := Subtype.ext (mul_smul a b _)
  invFun v := v.1 1
  left_inv c := by
    change (c • canonicalSphericalVec 𝒪 F n z) 1 = c
    rw [UnramifiedPrincipalSeries.smul_complex_apply, canonicalSphericalVec_one, mul_one]
  right_inv v := Subtype.ext (eq_smul_canonicalSphericalVec_of_mem_spherical v.2).symm

/-- `UnramifiedPrincipalSeries 𝒪 F n z` is unramified (`Nontrivial I(z)^{K_n}`). -/
theorem isUnramifiedRep_unramifiedPrincipalSeries (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    IsUnramifiedRep 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z) :=
  (sphericalLineEquiv 𝒪 F n z).symm.toEquiv.nontrivial

/-- Joint spherical Hecke eigenvalue theorem on `I(z)^{GL_n(𝒪)}`: every `h ∈ SphericalHeckeAlgebra`
acts on `canonicalSphericalVec` by `laurentEval z (satakeConstantTransform h)`. -/
theorem sphericalHeckeAction_canonicalSphericalVec {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (z : Fin n → ℂˣ)
    (h : SphericalHeckeAlgebra 𝒪 F n) :
    sphericalHeckeAction 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z) h
        ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_spherical 𝒪 F n z⟩ =
      laurentEval z (satakeConstantTransform 𝒪 F n h) •
        ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_spherical 𝒪 F n z⟩ := by
  classical
  let v₀ : sphericalSubspace 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z) :=
    ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_spherical 𝒪 F n z⟩
  let hv := sphericalHeckeAction 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z) h v₀
  have hscalar : hv.1 = (hv.1 1) • v₀.1 :=
    eq_smul_canonicalSphericalVec_of_mem_spherical hv.2
  apply Subtype.ext
  change hv.1 = laurentEval z (satakeConstantTransform 𝒪 F n h) • v₀.1
  rw [hscalar]
  congr 1
  have heval1 :
      hv.1 1 =
        h.toCosetFinsupp.sum fun q c ↦ c * (canonicalSphericalVec 𝒪 F n z (Quotient.out q)) := by
    dsimp only [hv]
    rw [coe_sphericalHeckeAction_apply, Finsupp.sum, Finsupp.sum]
    have hsum_app : ∀ s : Finset (GL (Fin n) F ⧸ integralGL 𝒪 F n),
        (∑ q ∈ s, h.toCosetFinsupp q • (Quotient.out q • v₀.1)) 1 =
          ∑ q ∈ s, h.toCosetFinsupp q * v₀.1 (Quotient.out q) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert q s hq ih =>
        rw [Finset.sum_insert hq, Finset.sum_insert hq, UnramifiedPrincipalSeries.add_apply,
          UnramifiedPrincipalSeries.smul_complex_apply, UnramifiedPrincipalSeries.smul_gl_apply,
          one_mul, ih]
    exact hsum_app h.toCosetFinsupp.support
  rw [heval1, satakeConstantTransform_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [laurentEval_single, canonicalSphericalVec_apply]
  have hout : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
  rw [hout, mul_assoc]

/-! ### 2. Canonical Unramified Irreducible Smooth Subquotient `J(z)` -/

/-- The cyclic `GL_n(F)`-subrepresentation `W(z) ≤ I(z)` generated by `canonicalSphericalVec`. -/
def sphericalGeneratedSubmodule (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    Submodule ℂ (UnramifiedPrincipalSeries 𝒪 F n z) :=
  Submodule.span ℂ (Set.range fun g : GL (Fin n) F ↦ g • canonicalSphericalVec 𝒪 F n z)

/-- `GL_n(F)`-invariance of `sphericalGeneratedSubmodule 𝒪 F n z`. -/
theorem isGLInvariant_sphericalGeneratedSubmodule (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    IsGLInvariantSubmodule F n (sphericalGeneratedSubmodule 𝒪 F n z) := by
  intro g w hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨x, rfl⟩
    rw [← mul_smul]
    exact Submodule.subset_span ⟨g * x, rfl⟩
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [smul_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [← smul_comm c g]
    exact Submodule.smul_mem _ c ha

/-- `canonicalSphericalVec 𝒪 F n z` belongs to `sphericalGeneratedSubmodule 𝒪 F n z`. -/
theorem canonicalSphericalVec_mem_generated (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    canonicalSphericalVec 𝒪 F n z ∈ sphericalGeneratedSubmodule 𝒪 F n z := by
  have h1 : (1 : GL (Fin n) F) • canonicalSphericalVec 𝒪 F n z =
      canonicalSphericalVec 𝒪 F n z := one_smul _ _
  rw [← h1]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- Induced `GL_n(F)`-action on `sphericalGeneratedSubmodule 𝒪 F n z`. -/
scoped instance instDistribMulActionGLSphericalGenerated {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    DistribMulAction (GL (Fin n) F) (sphericalGeneratedSubmodule 𝒪 F n z) where
  smul g w := ⟨g • w.1, isGLInvariant_sphericalGeneratedSubmodule 𝒪 F n z g w.1 w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul g₁ g₂ w := Subtype.ext (mul_smul g₁ g₂ w.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g w₁ w₂ := Subtype.ext (smul_add g w₁.1 w₂.1)

/-- Commutativity of `ℂ`-scalars and `GL_n(F)` on `sphericalGeneratedSubmodule 𝒪 F n z`. -/
scoped instance instSMulCommClassSphericalGenerated {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    SMulCommClass ℂ (GL (Fin n) F) (sphericalGeneratedSubmodule 𝒪 F n z) where
  smul_comm c g w := Subtype.ext (smul_comm c g w.1)

/-- Existence (by Zorn's lemma) of a maximal proper `GL_n(F)`-invariant submodule of `W(z)`. -/
theorem exists_maxProperInvariantSubmodule (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    let W := sphericalGeneratedSubmodule 𝒪 F n z
    let φW : W := ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_generated 𝒪 F n z⟩
    ∃ M : Submodule ℂ W,
      (IsGLInvariantSubmodule F n M ∧ φW ∉ M) ∧
        ∀ U : Submodule ℂ W, IsGLInvariantSubmodule F n U → φW ∉ U → M ≤ U → U = M := by
  let W := sphericalGeneratedSubmodule 𝒪 F n z
  let φW : W := ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_generated 𝒪 F n z⟩
  let ProperInv : Set (Submodule ℂ W) :=
    {U | IsGLInvariantSubmodule F n U ∧ φW ∉ U}
  have hbot : (⊥ : Submodule ℂ W) ∈ ProperInv := by
    refine ⟨fun g u hu ↦ ?_, ?_⟩
    · rw [Submodule.mem_bot] at hu ⊢
      rw [hu, smul_zero]
    · rw [Submodule.mem_bot]
      intro h0
      exact canonicalSphericalVec_ne_zero 𝒪 F n z (congrArg Subtype.val h0)
  have hzorn := zorn_le_nonempty₀ ProperInv (fun C hC hchain u₀ hu₀ ↦ ?_) ⊥ hbot
  · obtain ⟨M, _, hmax⟩ := hzorn
    refine ⟨M, hmax.prop, fun U hU_inv hU_not hMU ↦ ?_⟩
    exact (hmax.eq_of_le ⟨hU_inv, hU_not⟩ hMU).symm
  · let U_sup : Submodule ℂ W :=
      { carrier := {w | ∃ U ∈ C, w ∈ U}
        zero_mem' := ⟨u₀, hu₀, u₀.zero_mem⟩
        add_mem' := fun ⟨U₁, hU₁, hw₁⟩ ⟨U₂, hU₂, hw₂⟩ ↦ by
          rcases hchain.total hU₁ hU₂ with hle | hle
          · exact ⟨U₂, hU₂, U₂.add_mem (hle hw₁) hw₂⟩
          · exact ⟨U₁, hU₁, U₁.add_mem hw₁ (hle hw₂)⟩
        smul_mem' := fun c _ ⟨U, hU, hw⟩ ↦ ⟨U, hU, U.smul_mem c hw⟩ }
    refine ⟨U_sup, ⟨?_, ?_⟩, fun U hU w hw ↦ ⟨U, hU, hw⟩⟩
    · intro g w ⟨U, hU, hw⟩
      exact ⟨U, hU, (hC hU).1 g w hw⟩
    · rintro ⟨U, hU, hφ⟩
      exact (hC hU).2 hφ

/-- Selected maximal proper `GL_n(F)`-invariant submodule of `sphericalGeneratedSubmodule`. -/
def maxProperInvariantSubmodule (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    Submodule ℂ (sphericalGeneratedSubmodule 𝒪 F n z) :=
  Classical.choose (exists_maxProperInvariantSubmodule 𝒪 F n z)

/-- The canonical unramified irreducible smooth representation `J(z) = W(z) ⧸ M_max(z)` attached to
Satake parameters `z : Fin n → ℂˣ`. -/
def CanonicalUnramifiedQuotient (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) : Type _ :=
  sphericalGeneratedSubmodule 𝒪 F n z ⧸ maxProperInvariantSubmodule 𝒪 F n z

/-- Additive commutative group structure on `CanonicalUnramifiedQuotient 𝒪 F n z`. -/
scoped instance instAddCommGroupCanonicalUnramifiedQuotient {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    AddCommGroup (CanonicalUnramifiedQuotient 𝒪 F n z) :=
  inferInstanceAs
    (AddCommGroup (sphericalGeneratedSubmodule 𝒪 F n z ⧸ maxProperInvariantSubmodule 𝒪 F n z))

/-- `ℂ`-vector space structure on `CanonicalUnramifiedQuotient 𝒪 F n z`. -/
scoped instance instModuleComplexCanonicalUnramifiedQuotient {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    Module ℂ (CanonicalUnramifiedQuotient 𝒪 F n z) :=
  inferInstanceAs
    (Module ℂ (sphericalGeneratedSubmodule 𝒪 F n z ⧸ maxProperInvariantSubmodule 𝒪 F n z))

/-- Induced `ℂ`-linear `GL_n(F)`-translation map on `CanonicalUnramifiedQuotient 𝒪 F n z`. -/
def quotientGLActionLinearMap {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    (g : GL (Fin n) F) :
    (sphericalGeneratedSubmodule 𝒪 F n z ⧸ maxProperInvariantSubmodule 𝒪 F n z) →ₗ[ℂ]
      (sphericalGeneratedSubmodule 𝒪 F n z ⧸ maxProperInvariantSubmodule 𝒪 F n z) :=
  Submodule.mapQ (maxProperInvariantSubmodule 𝒪 F n z) (maxProperInvariantSubmodule 𝒪 F n z)
    { toFun := fun w ↦ g • w
      map_add' := smul_add g
      map_smul' := fun c w ↦ (smul_comm c g w).symm }
    (fun w hw ↦ (Classical.choose_spec (exists_maxProperInvariantSubmodule 𝒪 F n z)).1.1 g w hw)

/-- Induced `GL_n(F)`-action on `CanonicalUnramifiedQuotient 𝒪 F n z`. -/
scoped instance instDistribMulActionGLCanonicalUnramifiedQuotient {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    DistribMulAction (GL (Fin n) F) (CanonicalUnramifiedQuotient 𝒪 F n z) where
  smul g x := quotientGLActionLinearMap g x
  one_smul x := by
    obtain ⟨w, rfl⟩ :=
      Submodule.Quotient.mk_surjective (maxProperInvariantSubmodule 𝒪 F n z) x
    change Submodule.Quotient.mk ((1 : GL (Fin n) F) • w) = Submodule.Quotient.mk w
    rw [one_smul]
  mul_smul g₁ g₂ x := by
    obtain ⟨w, rfl⟩ :=
      Submodule.Quotient.mk_surjective (maxProperInvariantSubmodule 𝒪 F n z) x
    change Submodule.Quotient.mk ((g₁ * g₂) • w) = Submodule.Quotient.mk (g₁ • (g₂ • w))
    rw [mul_smul]
  smul_zero g := (quotientGLActionLinearMap g).map_zero
  smul_add g x y := (quotientGLActionLinearMap g).map_add x y

/-- Commutativity of `ℂ`-scalars and `GL_n(F)` on `CanonicalUnramifiedQuotient 𝒪 F n z`. -/
scoped instance instSMulCommClassCanonicalUnramifiedQuotient {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ} :
    SMulCommClass ℂ (GL (Fin n) F) (CanonicalUnramifiedQuotient 𝒪 F n z) where
  smul_comm c g x := ((quotientGLActionLinearMap g).map_smul c x).symm

/-- Canonical `ℂ`-linear quotient projection `W(z) →ₗ[ℂ] CanonicalUnramifiedQuotient 𝒪 F n z`. -/
def canonicalQuotientProj (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    sphericalGeneratedSubmodule 𝒪 F n z →ₗ[ℂ] CanonicalUnramifiedQuotient 𝒪 F n z :=
  Submodule.mkQ (maxProperInvariantSubmodule 𝒪 F n z)

@[scoped simp]
theorem canonicalQuotientProj_smul_gl {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {z : Fin n → ℂˣ}
    (g : GL (Fin n) F) (w : sphericalGeneratedSubmodule 𝒪 F n z) :
    canonicalQuotientProj 𝒪 F n z (g • w) = g • canonicalQuotientProj 𝒪 F n z w :=
  rfl

/-- Surjectivity of `canonicalQuotientProj 𝒪 F n z`. -/
theorem canonicalQuotientProj_surjective (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    Function.Surjective (canonicalQuotientProj 𝒪 F n z) :=
  Submodule.mkQ_surjective (maxProperInvariantSubmodule 𝒪 F n z)

/-- Smoothness of `CanonicalUnramifiedQuotient 𝒪 F n z`. -/
theorem isSmoothRep_canonicalUnramifiedQuotient (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    IsSmoothRep 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z) := by
  intro x _ hϖ
  obtain ⟨w, rfl⟩ := canonicalQuotientProj_surjective 𝒪 F n z x
  obtain ⟨m, hm⟩ := isSmoothRep_unramifiedPrincipalSeries 𝒪 F n z w.1 hϖ
  refine ⟨m, fun k hk ↦ ?_⟩
  rw [← canonicalQuotientProj_smul_gl]
  congr 1
  exact Subtype.ext (hm k hk)

/-- The canonical nonzero spherical vector in `CanonicalUnramifiedQuotient 𝒪 F n z`. -/
def quotientSphericalVec (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    CanonicalUnramifiedQuotient 𝒪 F n z :=
  canonicalQuotientProj 𝒪 F n z
    ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_generated 𝒪 F n z⟩

/-- `quotientSphericalVec 𝒪 F n z` is nonzero and belongs to `sphericalSubspace`. -/
theorem quotientSphericalVec_mem_and_ne_zero (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    quotientSphericalVec 𝒪 F n z ∈
        sphericalSubspace 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z) ∧
      quotientSphericalVec 𝒪 F n z ≠ 0 := by
  refine ⟨fun k hk ↦ ?_, fun h0 ↦ ?_⟩
  · unfold quotientSphericalVec
    rw [← canonicalQuotientProj_smul_gl]
    congr 1
    exact Subtype.ext (canonicalSphericalVec_mem_spherical 𝒪 F n z k hk)
  · have hmem := (Submodule.Quotient.mk_eq_zero (maxProperInvariantSubmodule 𝒪 F n z)).mp h0
    exact (Classical.choose_spec (exists_maxProperInvariantSubmodule 𝒪 F n z)).1.2 hmem

/-- `CanonicalUnramifiedQuotient 𝒪 F n z` is unramified. -/
theorem isUnramifiedRep_canonicalUnramifiedQuotient (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    IsUnramifiedRep 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z) := by
  obtain ⟨hmem, hne⟩ := quotientSphericalVec_mem_and_ne_zero 𝒪 F n z
  exact ⟨⟨quotientSphericalVec 𝒪 F n z, hmem⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- `CanonicalUnramifiedQuotient 𝒪 F n z` is an irreducible `GL_n(F)`-representation. -/
theorem isIrreducibleRep_canonicalUnramifiedQuotient (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    IsIrreducibleRep F n (CanonicalUnramifiedQuotient 𝒪 F n z) := by
  let W := sphericalGeneratedSubmodule 𝒪 F n z
  let φW : W := ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_generated 𝒪 F n z⟩
  let M := maxProperInvariantSubmodule 𝒪 F n z
  let π := canonicalQuotientProj 𝒪 F n z
  have hM_spec := Classical.choose_spec (exists_maxProperInvariantSubmodule 𝒪 F n z)
  refine ⟨⟨quotientSphericalVec 𝒪 F n z, 0,
    (quotientSphericalVec_mem_and_ne_zero 𝒪 F n z).2⟩, fun U hU ↦ ?_⟩
  let U_pre : Submodule ℂ W := U.comap π
  have hU_pre_inv : IsGLInvariantSubmodule F n U_pre := by
    intro g w hw
    change π (g • w) ∈ U
    rw [canonicalQuotientProj_smul_gl]
    exact hU g (π w) hw
  have hM_le : M ≤ U_pre := by
    intro m hm
    change π m ∈ U
    have h0 : π m = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hm
    rw [h0]
    exact U.zero_mem
  by_cases hφ_mem : φW ∈ U_pre
  · right
    have hU_pre_top : U_pre = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw_map : w.1 ∈ Submodule.map W.subtype U_pre := by
        have hle_span : W ≤ Submodule.map W.subtype U_pre := by
          dsimp only [W, sphericalGeneratedSubmodule]
          rw [Submodule.span_le]
          rintro _ ⟨g, rfl⟩
          exact ⟨g • φW, hU_pre_inv g φW hφ_mem, rfl⟩
        exact hle_span w.2
      obtain ⟨w', hw', hw'_eq⟩ := hw_map
      have heq : w' = w := Subtype.ext hw'_eq
      rwa [← heq]
    rw [eq_top_iff]
    intro x _
    obtain ⟨w, rfl⟩ := canonicalQuotientProj_surjective 𝒪 F n z x
    have hw_in : w ∈ U_pre := hU_pre_top ▸ Submodule.mem_top
    exact hw_in
  · left
    have hU_pre_eq : U_pre = M := hM_spec.2 U_pre hU_pre_inv hφ_mem hM_le
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨w, rfl⟩ := canonicalQuotientProj_surjective 𝒪 F n z x
    have hwM : w ∈ M := hU_pre_eq ▸ hx
    rw [Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero M).mpr hwM

/-- `1`-dimensionality of the spherical line `J(z)^{GL_n(𝒪)} ≃ₗ[ℂ] ℂ` via congruence averaging. -/
def quotientSphericalLineEquiv (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    ℂ ≃ₗ[ℂ] sphericalSubspace 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z) := by
  let vJ : sphericalSubspace 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z) :=
    ⟨quotientSphericalVec 𝒪 F n z, (quotientSphericalVec_mem_and_ne_zero 𝒪 F n z).1⟩
  have hvJ_ne : vJ ≠ 0 := fun h ↦
    (quotientSphericalVec_mem_and_ne_zero 𝒪 F n z).2 (congrArg Subtype.val h)
  refine LinearEquiv.ofBijective
    { toFun := fun c ↦ c • vJ
      map_add' := fun a b ↦ add_smul a b vJ
      map_smul' := fun a b ↦ mul_smul a b vJ }
    ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · change a • vJ = b • vJ at hab
    by_contra hne
    have hsub : (a - b) • vJ = 0 := by rw [sub_smul, sub_eq_zero, hab]
    have h0 := inv_smul_smul₀ (sub_ne_zero.mpr hne) vJ
    rw [hsub, smul_zero] at h0
    exact hvJ_ne h0.symm
  · obtain ⟨w, hw_proj⟩ := canonicalQuotientProj_surjective 𝒪 F n z y.1
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    obtain ⟨m, hm⟩ := isSmoothRep_unramifiedPrincipalSeries 𝒪 F n z w.1 hϖ
    let hsmoothI := isSmoothRep_unramifiedPrincipalSeries 𝒪 F n z
    let w_avg : UnramifiedPrincipalSeries 𝒪 F n z :=
      (sphericalProjection 𝒪 F n _ hsmoothI w.1).1
    have hw_avg_mem_W : w_avg ∈ sphericalGeneratedSubmodule 𝒪 F n z :=
      sphericalProjection_mem_of_isGLInvariant hsmoothI
        (isGLInvariant_sphericalGeneratedSubmodule 𝒪 F n z) w.2
    have hw_avg_sph : w_avg ∈ sphericalSubspace 𝒪 F n (UnramifiedPrincipalSeries 𝒪 F n z) :=
      (sphericalProjection 𝒪 F n _ hsmoothI w.1).2
    have hw_avg_eq : w_avg = (w_avg 1) • canonicalSphericalVec 𝒪 F n z :=
      eq_smul_canonicalSphericalVec_of_mem_spherical hw_avg_sph
    refine ⟨w_avg 1, Subtype.ext ?_⟩
    change (w_avg 1) • quotientSphericalVec 𝒪 F n z = y.1
    have hproj_avg :
        canonicalQuotientProj 𝒪 F n z ⟨w_avg, hw_avg_mem_W⟩ = y.1 := by
      have hlvl : w_avg = levelSphericalAverage 𝒪 F hϖ n m _ w.1 :=
        coe_sphericalProjection_eq_level hϖ hsmoothI hm
      let H_m := (congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)
      let ftQ : Fintype (integralGL 𝒪 F n ⧸ H_m) :=
        @Fintype.ofFinite _ (finite_quotient_congruenceGL hϖ n m)
      let W := sphericalGeneratedSubmodule 𝒪 F n z
      have hw_sub :
          (⟨w_avg, hw_avg_mem_W⟩ : W) =
            (@Fintype.card (integralGL 𝒪 F n ⧸ H_m) ftQ : ℂ)⁻¹ •
              (@Finset.univ (integralGL 𝒪 F n ⧸ H_m) ftQ).sum
                (fun q ↦ (Quotient.out q).1 • w) := by
        apply Subtype.ext
        change w_avg = W.subtype ((@Fintype.card (integralGL 𝒪 F n ⧸ H_m) ftQ : ℂ)⁻¹ •
          (@Finset.univ (integralGL 𝒪 F n ⧸ H_m) ftQ).sum (fun q ↦ (Quotient.out q).1 • w))
        rw [map_smul, map_sum, hlvl, levelSphericalAverage_apply]
        rfl
      rw [hw_sub, map_smul, map_sum]
      simp_rw [canonicalQuotientProj_smul_gl, hw_proj]
      exact (levelSphericalAverage_properties 𝒪 F hϖ n m _).1 y.1 y.2
    have hsmul_sub :
        (⟨w_avg, hw_avg_mem_W⟩ : sphericalGeneratedSubmodule 𝒪 F n z) =
          (w_avg 1) •
            ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_generated 𝒪 F n z⟩ :=
      Subtype.ext hw_avg_eq
    rw [← hproj_avg, hsmul_sub, map_smul]
    rfl

/-- Joint spherical Hecke eigenvalue theorem on `CanonicalUnramifiedQuotient 𝒪 F n z`: every
`h ∈ SphericalHeckeAlgebra 𝒪 F n` acts on `quotientSphericalVec` by `laurentEval z (𝒮(h))`. -/
theorem sphericalHeckeAction_quotientSphericalVec {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (z : Fin n → ℂˣ)
    (h : SphericalHeckeAlgebra 𝒪 F n) :
    sphericalHeckeAction 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z) h
        ⟨quotientSphericalVec 𝒪 F n z, (quotientSphericalVec_mem_and_ne_zero 𝒪 F n z).1⟩ =
      laurentEval z (satakeConstantTransform 𝒪 F n h) •
        ⟨quotientSphericalVec 𝒪 F n z, (quotientSphericalVec_mem_and_ne_zero 𝒪 F n z).1⟩ := by
  let W := sphericalGeneratedSubmodule 𝒪 F n z
  let φW : W :=
    ⟨canonicalSphericalVec 𝒪 F n z, canonicalSphericalVec_mem_generated 𝒪 F n z⟩
  let hsumW : W :=
    h.toCosetFinsupp.sum fun q c ↦ c • (Quotient.out q • φW)
  have hvalI :
      hsumW.1 = laurentEval z (satakeConstantTransform 𝒪 F n h) • φW.1 := by
    have heig := congrArg Subtype.val (sphericalHeckeAction_canonicalSphericalVec (𝒪 := 𝒪)
      (F := F) z h)
    rw [coe_sphericalHeckeAction_apply] at heig
    have hcoe : hsumW.1 =
        h.toCosetFinsupp.sum fun q c ↦ c • (Quotient.out q • canonicalSphericalVec 𝒪 F n z) := by
      change W.subtype (h.toCosetFinsupp.sum fun q c ↦ c • (Quotient.out q • φW)) = _
      rw [Finsupp.sum, Finsupp.sum, map_sum]
      rfl
    rw [hcoe]
    exact heig
  have hsubW : hsumW = laurentEval z (satakeConstantTransform 𝒪 F n h) • φW :=
    Subtype.ext hvalI
  apply Subtype.ext
  rw [coe_sphericalHeckeAction_apply]
  have hproj_sum :
      (h.toCosetFinsupp.sum fun q c ↦
          c • (Quotient.out q • quotientSphericalVec 𝒪 F n z)) =
        canonicalQuotientProj 𝒪 F n z hsumW := by
    dsimp only [hsumW, quotientSphericalVec]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, canonicalQuotientProj_smul_gl]
  rw [hproj_sum, hsubW, map_smul]
  rfl

/-! ### 3. Closed Concrete Rank-`2` `p`-Adic Ground Producers -/

/-- Canonical finiteness proof for the residue field of `ℤ_[p]` for any prime `p`. -/
theorem padicPrimeResidueFinite (p : ℕ) [Fact p.Prime] :
    Finite (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) :=
  Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv

/-- Closed non-degenerate rank-`2` Satake parameter tuple `z = (1, 2) : Fin 2 → ℂˣ`. -/
def padicSampleSatakeTuple : Fin 2 → ℂˣ :=
  fun i ↦ if i.val = 0 then 1 else Units.mk0 2 two_ne_zero

/-- Closed concrete `2`-adic rank-`2` spherical vector in `UnramifiedPrincipalSeries`. -/
def padicTwoPrincipalSphericalVec :
    @UnramifiedPrincipalSeries ℤ_[2] ℚ_[2] _ _ _ (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩)
      _ _ _ 2 padicSampleSatakeTuple :=
  @canonicalSphericalVec ℤ_[2] ℚ_[2] _ _ _ (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩)
    _ _ _ 2 padicSampleSatakeTuple

/-- Closed concrete `3`-adic rank-`2` spherical vector in `UnramifiedPrincipalSeries`. -/
def padicThreePrincipalSphericalVec :
    @UnramifiedPrincipalSeries ℤ_[3] ℚ_[3] _ _ _ (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩)
      _ _ _ 2 padicSampleSatakeTuple :=
  @canonicalSphericalVec ℤ_[3] ℚ_[3] _ _ _ (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩)
    _ _ _ 2 padicSampleSatakeTuple

/-- Closed concrete `2`-adic rank-`2` spherical vector in `CanonicalUnramifiedQuotient`. -/
def padicTwoQuotientSphericalVec :
    @CanonicalUnramifiedQuotient ℤ_[2] ℚ_[2] _ _ _ (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩)
      _ _ _ 2 padicSampleSatakeTuple :=
  @quotientSphericalVec ℤ_[2] ℚ_[2] _ _ _ (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩)
    _ _ _ 2 padicSampleSatakeTuple

/-- Closed concrete `3`-adic rank-`2` spherical vector in `CanonicalUnramifiedQuotient`. -/
def padicThreeQuotientSphericalVec :
    @CanonicalUnramifiedQuotient ℤ_[3] ℚ_[3] _ _ _ (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩)
      _ _ _ 2 padicSampleSatakeTuple :=
  @quotientSphericalVec ℤ_[3] ℚ_[3] _ _ _ (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩)
    _ _ _ 2 padicSampleSatakeTuple

/-- Non-degeneracy of the concrete rank-`2` `2`-adic and `3`-adic ground producers. -/
theorem padicPrincipalAndQuotientSphericalVec_ne_zero :
    padicTwoPrincipalSphericalVec ≠ 0 ∧
      padicThreePrincipalSphericalVec ≠ 0 ∧
      padicTwoQuotientSphericalVec ≠ 0 ∧
      padicThreeQuotientSphericalVec ≠ 0 :=
  ⟨@canonicalSphericalVec_ne_zero ℤ_[2] ℚ_[2] _ _ _ (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩)
      _ _ _ 2 padicSampleSatakeTuple,
    @canonicalSphericalVec_ne_zero ℤ_[3] ℚ_[3] _ _ _ (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩)
      _ _ _ 2 padicSampleSatakeTuple,
    (@quotientSphericalVec_mem_and_ne_zero ℤ_[2] ℚ_[2] _ _ _
      (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩) _ _ _ 2 padicSampleSatakeTuple).2,
    (@quotientSphericalVec_mem_and_ne_zero ℤ_[3] ℚ_[3] _ _ _
      (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩) _ _ _ 2 padicSampleSatakeTuple).2⟩

end SphericalHecke
