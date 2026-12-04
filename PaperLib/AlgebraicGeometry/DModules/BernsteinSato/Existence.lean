module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.ParametricHolonomic

/-!
# Existence, Uniqueness, and Explicit Examples of the Bernstein–Sato Polynomial

This module proves Bernstein's existence theorem (`WeylAlgebra.bernsteinSatoIdeal_ne_bot`) in
characteristic zero from Artinianity of `ParametricFsModule K σ f`, establishes the unit dichotomy
(`WeylAlgebra.bernsteinSatoIdeal_eq_top_iff_isUnit`, `WeylAlgebra.bernsteinSatoIdeal_ne_top_iff`)
via specialization at `s = -1`, derives monicity, generation, divisibility, and uniqueness of
`WeylAlgebra.bernsteinSatoPolynomial`, and computes explicit functional identities and
Bernstein–Sato polynomials for nonzero constants, coordinate variables, and coordinate powers.

## Main declarations

- `WeylAlgebra.bernsteinSatoIdeal_ne_bot`: nonvanishing of `bernsteinSatoIdeal K σ f` in
  characteristic zero.
- `WeylAlgebra.bernsteinSatoIdeal_eq_top_iff_isUnit`, `WeylAlgebra.bernsteinSatoIdeal_ne_top_iff`:
  unit dichotomy and properness criterion via specialization at `s = -1`.
- `WeylAlgebra.monic_bernsteinSatoPolynomial`, `WeylAlgebra.bernsteinSatoPolynomial_ne_zero`,
  `WeylAlgebra.span_bernsteinSatoPolynomial`,
  `WeylAlgebra.bernsteinSatoPolynomial_mem_bernsteinSatoIdeal`,
  `WeylAlgebra.bernsteinSatoPolynomial_dvd_iff`,
  `WeylAlgebra.eq_bernsteinSatoPolynomial_of_monic_of_span`: monicity, ideal generation,
  divisibility characterization, and uniqueness of `bernsteinSatoPolynomial K σ f`.
- `WeylAlgebra.D_smul_fsShiftGen_X`, `WeylAlgebra.D_pow_smul_fsShiftGen_X_pow`,
  `WeylAlgebra.bernsteinSatoPolynomial_C`, `WeylAlgebra.bernsteinSatoPolynomial_X`,
  `WeylAlgebra.eval_neg_one_bernsteinSatoPolynomial_X`,
  `WeylAlgebra.bernsteinSatoPolynomial_X_pow_dvd`,
  `WeylAlgebra.exists_nontrivial_bernsteinSatoIdeal_mem_and_notMem`: explicit identities,
  Bernstein–Sato computations, and a concrete nontrivial witness.
-/

public section

open scoped Polynomial

namespace WeylAlgebra

section BernsteinSatoExistence

private lemma ratFunc_clear_denom {K : Type*} [Field K] (r : RatFunc K) :
    algebraMap K[X] (RatFunc K) r.denom * r = algebraMap K[X] (RatFunc K) r.num := by
  rw [mul_comm, ← (div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp
    (RatFunc.num_div_denom r)]

private lemma exists_poly_smul_eq_polyToRatFunc {K σ : Type*} [Field K]
    (Q : WeylAlgebra (RatFunc K) σ) :
    ∃ c : K[X], c ≠ 0 ∧ ∃ P : WeylAlgebra K[X] σ, polyToRatFuncWeylAlgHom K σ P = c • Q := by
  set φ := polyToRatFuncWeylAlgHom K σ
  induction Q using induction_on with
  | halg r =>
    refine ⟨r.denom, r.denom_ne_zero, algebraMap K[X] (WeylAlgebra K[X] σ) r.num, ?_⟩
    rw [φ.commutes, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ) r.denom,
      ← RingHom.map_mul, ratFunc_clear_denom r,
      ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ)]
  | hX i => exact ⟨1, one_ne_zero, X K[X] i, by simp [φ]⟩
  | hD i => exact ⟨1, one_ne_zero, D K[X] i, by simp [φ]⟩
  | hadd _ _ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, P₁, h₁⟩ := ih₁; obtain ⟨c₂, hc₂, P₂, h₂⟩ := ih₂
    exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, c₂ • P₁ + c₁ • P₂, by
      rw [map_add, map_smul, map_smul, h₁, h₂, smul_add, smul_smul, smul_smul, mul_comm c₂ c₁]⟩
  | hmul _ _ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, P₁, h₁⟩ := ih₁; obtain ⟨c₂, hc₂, P₂, h₂⟩ := ih₂
    exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, P₁ * P₂, by
      rw [map_mul, h₁, h₂, mul_smul, smul_mul_assoc, mul_smul_comm]⟩

private lemma map_ratFunc_comp_C {K σ : Type*} [Field K] (f : MvPolynomial σ K) :
    MvPolynomial.map (algebraMap K[X] (RatFunc K)) (MvPolynomial.map Polynomial.C f) =
      MvPolynomial.map (algebraMap K (RatFunc K)) f := by
  rw [MvPolynomial.map_map, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C]

private noncomputable def polyTwistedToParametric {K σ : Type*} [Field K] (f : MvPolynomial σ K) :
    TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f) →+ ParametricFsModule K σ f :=
  (TwistedLoc.congr RatFunc.algebraMap_X (map_ratFunc_comp_C f)).toAddMonoidHom.comp
    (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)))

private lemma polyTwistedToParametric_injective {K σ : Type*} [Field K] (f : MvPolynomial σ K) :
    Function.Injective (polyTwistedToParametric f) := by
  refine (TwistedLoc.congr _ _).injective.comp fun _ _ h ↦ TwistedLoc.ext ?_
  have hval := congrArg TwistedLoc.val h
  rw [TwistedLoc.val_mapScalars, TwistedLoc.val_mapScalars] at hval
  refine (Localization.awayMap_injective_iff.mpr fun g hg ↦ ?_) hval
  have hg0 := MvPolynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K))
    (hg.trans (map_zero _).symm)
  exact ⟨0, by rw [hg0, mul_zero]⟩

private lemma polyTwistedToParametric_weylSMul {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    (P : WeylAlgebra K[X] σ)
    (u : TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)) :
    polyTwistedToParametric f (P • u) =
      polyToRatFuncWeylAlgHom K σ P • polyTwistedToParametric f u := by
  change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ (P • u)) =
    polyToRatFuncWeylAlgHom K σ P • TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ u)
  rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
    polyToRatFuncWeylAlgHom_def, ← coe_mapScalarsAlgHom]; rfl

private lemma polyTwistedToParametric_scalarSMul {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    (c : K[X]) (u : TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)) :
    polyTwistedToParametric f (c • u) =
      algebraMap K[X] (RatFunc K) c • polyTwistedToParametric f u := by
  rw [weyl_scalar_smul_eq c, polyTwistedToParametric_weylSMul, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ),
    ← weyl_scalar_smul_eq]

private lemma polyTwistedToParametric_pow {K σ : Type*} [Field K] (f : MvPolynomial σ K) (k : ℕ) :
    polyTwistedToParametric f ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f ^ k)⟩ =
      fsPowGen K σ f k :=
  (TwistedLoc.congr_mapScalars_pow (algebraMap K[X] (RatFunc K)) RatFunc.algebraMap_X
    (map_ratFunc_comp_C f) k).trans (fsPowGen_def K σ f k).symm

private lemma shift_poly_ne_zero {K : Type*} [Field K] {c : K[X]} (hc : c ≠ 0) (k : ℕ) :
    Polynomial.aeval (Polynomial.X - Polynomial.C (k : K) : K[X]) c ≠ 0 := fun h0 ↦ by
  let φ : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X - Polynomial.C (k : K))
  let ψ : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X + Polynomial.C (k : K))
  have hinv : ψ.comp φ = AlgHom.id K K[X] := by ext; simp [φ, ψ]
  exact hc ((AlgHom.congr_fun hinv c).symm.trans (by change ψ (φ c) = 0; rw [h0, map_zero]))

/-- **Bernstein's theorem on the nonvanishing of the Bernstein–Sato ideal**: over any
characteristic-zero field `K` and finite index set `σ`, `bernsteinSatoIdeal K σ f ≠ ⊥`. -/
theorem bernsteinSatoIdeal_ne_bot (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) : bernsteinSatoIdeal K σ f ≠ ⊥ := by
  have _ := isArtinian_parametricFsModule K σ f
  let N : ℕ → Submodule (WeylAlgebra (RatFunc K) σ) (ParametricFsModule K σ f) :=
    fun k ↦ Submodule.span (WeylAlgebra (RatFunc K) σ) {fsPowGen K σ f k}
  have hanti : Antitone N := antitone_nat_of_succ_le fun k ↦ by
    rw [Submodule.span_singleton_le_iff_mem, ← ofMvPolynomialX_map_smul_fsPowGen]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  let ch : ℕ →o (Submodule (WeylAlgebra (RatFunc K) σ) (ParametricFsModule K σ f))ᵒᵈ :=
    ⟨fun k ↦ OrderDual.toDual (N k), fun _ _ hkl ↦ hanti hkl⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_artinian.mpr inferInstance ch
  have hNk : N k = N (k + 1) := congrArg OrderDual.ofDual (hk (k + 1) (Nat.le_succ k))
  have hmem_k : fsPowGen K σ f k ∈ N (k + 1) := hNk ▸ Submodule.mem_span_singleton_self _
  obtain ⟨Q, hQ⟩ := Submodule.mem_span_singleton.mp hmem_k
  obtain ⟨c, hc0, P₀, hP₀⟩ := exists_poly_smul_eq_polyToRatFunc Q
  let fP : MvPolynomial σ K[X] := MvPolynomial.map Polynomial.C f
  let genP : ℕ → TwistedLoc K[X] σ Polynomial.X fP :=
    fun m ↦ ⟨algebraMap (MvPolynomial σ K[X]) (Localization.Away fP) (fP ^ m)⟩
  have hpoly_eq : P₀ • genP (k + 1) = c • genP k := polyTwistedToParametric_injective f <| by
    rw [polyTwistedToParametric_weylSMul, polyTwistedToParametric_pow,
      polyTwistedToParametric_scalarSMul, polyTwistedToParametric_pow, hP₀, smul_assoc, hQ,
      IsScalarTower.algebraMap_smul (RatFunc K)]
  let sh : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X - Polynomial.C (k : K))
  have hfP_sh : MvPolynomial.map sh.toRingHom fP = fP := by
    rw [MvPolynomial.map_map, show sh.toRingHom.comp Polynomial.C = Polynomial.C from
      RingHom.ext fun r ↦ sh.commutes r]
  have hsh_X : sh.toRingHom Polynomial.X = Polynomial.X - (k : K[X]) := by
    change sh Polynomial.X = _; rw [Polynomial.aeval_X, Polynomial.C_eq_natCast]
  let φ_sh := (TwistedLoc.congr hsh_X hfP_sh).toAddMonoidHom.comp
    (TwistedLoc.mapScalars sh.toRingHom)
  have hφ_pow : ∀ m : ℕ, φ_sh (genP m) = ⟨algebraMap _ _ (fP ^ m)⟩ :=
    TwistedLoc.congr_mapScalars_pow sh.toRingHom hsh_X hfP_sh
  have hφ_smul : ∀ (P : WeylAlgebra K[X] σ) (u : TwistedLoc K[X] σ Polynomial.X fP),
      φ_sh (P • u) = mapScalars sh.toRingHom P • φ_sh u := fun P u ↦ by
    change TwistedLoc.congr hsh_X hfP_sh (TwistedLoc.mapScalars sh.toRingHom (P • u)) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr hsh_X hfP_sh).map_smul]; rfl
  let P_sh : WeylAlgebra K[X] σ := mapScalars sh.toRingHom P₀
  let b : K[X] := sh c
  have hsh_eq : P_sh • (⟨algebraMap _ _ (fP ^ (k + 1))⟩ :
      TwistedLoc K[X] σ (Polynomial.X - (k : K[X])) fP) = b • ⟨algebraMap _ _ (fP ^ k)⟩ := by
    have h1 := congrArg φ_sh hpoly_eq
    rwa [hφ_smul, hφ_pow, weyl_scalar_smul_eq c, hφ_smul, mapScalars_algebraMap,
      ← weyl_scalar_smul_eq, hφ_pow] at h1
  let E := TwistedLoc.shiftPowLinearEquiv (Polynomial.X : K[X]) fP k
  have hpull : P_sh • genP 1 = b • genP 0 := E.injective <| by
    have hE1 : E (genP 1) = ⟨algebraMap _ _ (fP ^ (k + 1))⟩ := by ext; simp [E, genP, pow_succ]
    have hE0 : E (genP 0) = ⟨algebraMap _ _ (fP ^ k)⟩ := by ext; simp [E, genP]
    rw [E.map_smul, hE1, hsh_eq, weyl_scalar_smul_eq b (genP 0), E.map_smul,
      ← weyl_scalar_smul_eq, hE0]
  have hmem : b ∈ bernsteinSatoIdeal K σ f :=
    mem_bernsteinSatoIdeal_iff.mpr
      ⟨polyToRatFuncWeylAlgHom K σ P_sh, (mem_parametricSubalgebra_iff K σ).mpr ⟨P_sh, rfl⟩, by
        have h2 := congrArg (polyTwistedToParametric f) hpull
        rwa [polyTwistedToParametric_weylSMul, polyTwistedToParametric_pow, fsPowGen_one,
          polyTwistedToParametric_scalarSMul, polyTwistedToParametric_pow, fsPowGen_zero] at h2⟩
  intro hbot; rw [hbot, Submodule.mem_bot] at hmem; exact shift_poly_ne_zero hc0 k hmem

private noncomputable abbrev evalNegOneAlgHom (K : Type*) [Field K] : K[X] →ₐ[K] K :=
  Polynomial.aeval (-1 : K)

private lemma map_evalNegOne_comp_C {K σ : Type*} [Field K] (f : MvPolynomial σ K) :
    MvPolynomial.map (evalNegOneAlgHom K).toRingHom (MvPolynomial.map Polynomial.C f) = f := by
  rw [MvPolynomial.map_map, show (evalNegOneAlgHom K).toRingHom.comp Polynomial.C = RingHom.id K
    from RingHom.ext fun r ↦ (evalNegOneAlgHom K).commutes r, MvPolynomial.map_id]

private lemma evalNegOne_X (K : Type*) [Field K] :
    (evalNegOneAlgHom K).toRingHom Polynomial.X = (0 : K) - ((1 : ℕ) : K) := by
  change evalNegOneAlgHom K Polynomial.X = _; simp [evalNegOneAlgHom]

private noncomputable def specializeNegOneToLoc {K σ : Type*} [Field K] (f : MvPolynomial σ K) :
    TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f) →+ Localization.Away f :=
  (twistedLocZeroLinearEquiv K σ f).toAddMonoidHom.comp <|
    (TwistedLoc.shiftPowLinearEquiv (0 : K) f 1).symm.toAddMonoidHom.comp <|
      (TwistedLoc.congr (evalNegOne_X K) (map_evalNegOne_comp_C f)).toAddMonoidHom.comp
        (TwistedLoc.mapScalars (evalNegOneAlgHom K).toRingHom)

private lemma specializeNegOneToLoc_weylSMul {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    (P : WeylAlgebra K[X] σ)
    (u : TwistedLoc K[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)) :
    specializeNegOneToLoc f (P • u) =
      mapScalars (evalNegOneAlgHom K).toRingHom P • specializeNegOneToLoc f u := by
  change twistedLocZeroLinearEquiv K σ f ((TwistedLoc.shiftPowLinearEquiv (0 : K) f 1).symm
    (TwistedLoc.congr _ _ (TwistedLoc.mapScalars (evalNegOneAlgHom K).toRingHom (P • u)))) = _
  rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
    (TwistedLoc.shiftPowLinearEquiv (0 : K) f 1).symm.map_smul,
    (twistedLocZeroLinearEquiv K σ f).map_smul]; rfl

private lemma specializeNegOneToLoc_pow {K σ : Type*} [Field K] (f : MvPolynomial σ K) (m : ℕ) :
    specializeNegOneToLoc f ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f ^ m)⟩ =
      IsLocalization.mk' (Localization.Away f) 1 (⟨f ^ 1, 1, rfl⟩ : Submonoid.powers f) *
        algebraMap (MvPolynomial σ K) (Localization.Away f) (f ^ m) := by
  change twistedLocZeroLinearEquiv K σ f ((TwistedLoc.shiftPowLinearEquiv (0 : K) f 1).symm
    (TwistedLoc.congr (evalNegOne_X K) (map_evalNegOne_comp_C f)
      (TwistedLoc.mapScalars (evalNegOneAlgHom K).toRingHom
        ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f ^ m)⟩))) = _
  rw [TwistedLoc.congr_mapScalars_pow _ (evalNegOne_X K) (map_evalNegOne_comp_C f) m,
    twistedLocZeroLinearEquiv_apply, TwistedLoc.val_shiftPowLinearEquiv_symm_apply]

private lemma specializeNegOne_relation {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    {b : K[X]} {P : WeylAlgebra K[X] σ}
    (hP : polyToRatFuncWeylAlgHom K σ P • fsShiftGen K σ f =
      algebraMap K[X] (RatFunc K) b • fsGen K σ f) :
    ∃ g : MvPolynomial σ K, algebraMap (MvPolynomial σ K) (Localization.Away f) (f * g) =
      algebraMap (MvPolynomial σ K) (Localization.Away f) (MvPolynomial.C (b.eval (-1 : K))) := by
  let fP : MvPolynomial σ K[X] := MvPolynomial.map Polynomial.C f
  have hpoly : P • (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) = b • ⟨1⟩ := by
    apply polyTwistedToParametric_injective f
    change polyTwistedToParametric f (P • _) = polyTwistedToParametric f _
    rw [show (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) = ⟨algebraMap _ _ (fP ^ 1)⟩
        by ext; rw [pow_one],
      show (⟨1⟩ : TwistedLoc K[X] σ Polynomial.X fP) = ⟨algebraMap _ _ (fP ^ 0)⟩
        by ext; rw [pow_zero, map_one],
      polyTwistedToParametric_weylSMul, polyTwistedToParametric_pow, fsPowGen_one, hP,
      polyTwistedToParametric_scalarSMul, polyTwistedToParametric_pow, fsPowGen_zero]
  have hsp := congrArg (specializeNegOneToLoc f) hpoly
  let s1 : Submonoid.powers f := ⟨f ^ 1, 1, rfl⟩
  have hs1 : algebraMap (MvPolynomial σ K) (Localization.Away f) f *
      IsLocalization.mk' (Localization.Away f) 1 s1 = 1 := by
    rw [show algebraMap _ (Localization.Away f) f = algebraMap _ _ (f ^ 1) by rw [pow_one]]
    exact (IsLocalization.mk'_spec' (Localization.Away f) 1 s1).trans (map_one _)
  have hgen1 : specializeNegOneToLoc f ⟨algebraMap _ _ fP⟩ = 1 := by
    have hp := specializeNegOneToLoc_pow f 1; rw [pow_one] at hp
    exact hp.trans ((mul_comm _ _).trans
      ((IsLocalization.mk'_spec' (Localization.Away f) 1 s1).trans (map_one _)))
  have hgen0 : specializeNegOneToLoc f ⟨1⟩ = IsLocalization.mk' (Localization.Away f) 1 s1 := by
    have hp := specializeNegOneToLoc_pow f 0
    rw [pow_zero, map_one, pow_zero, map_one, mul_one] at hp; exact hp
  have hb_smul : specializeNegOneToLoc f (b • (⟨1⟩ : TwistedLoc K[X] σ Polynomial.X fP)) =
      b.eval (-1 : K) • specializeNegOneToLoc f ⟨1⟩ := by
    rw [weyl_scalar_smul_eq b, specializeNegOneToLoc_weylSMul, mapScalars_algebraMap,
      show (evalNegOneAlgHom K).toRingHom b = b.eval (-1 : K) from Polynomial.aeval_def (-1 : K) b,
      Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  rw [specializeNegOneToLoc_weylSMul, hgen1, hb_smul, hgen0] at hsp
  let P₀ : WeylAlgebra K σ := mapScalars (evalNegOneAlgHom K).toRingHom P
  refine ⟨P₀ • (1 : MvPolynomial σ K), ?_⟩
  have hg := (mvPolyToLocalizationLinearMap K f).map_smul P₀ (1 : MvPolynomial σ K)
  rw [mvPolyToLocalizationLinearMap_apply, mvPolyToLocalizationLinearMap_apply, map_one] at hg
  rw [map_mul, hg, hsp, mul_smul_comm, hs1, Algebra.smul_def, mul_one,
    ← MvPolynomial.algebraMap_eq,
    IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (Localization.Away f)]

/-- **Unit dichotomy of the Bernstein–Sato ideal**: for `hf : f ≠ 0`,
`bernsteinSatoIdeal K σ f = ⊤ ↔ IsUnit f`. -/
theorem bernsteinSatoIdeal_eq_top_iff_isUnit {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} (hf : f ≠ 0) : bernsteinSatoIdeal K σ f = ⊤ ↔ IsUnit f := by
  rw [Ideal.eq_top_iff_one, mem_bernsteinSatoIdeal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hmem, hP⟩
    rcases (mem_parametricSubalgebra_iff K σ).mp hmem with ⟨P, rfl⟩
    obtain ⟨g, hmul⟩ := specializeNegOne_relation f hP
    rw [Polynomial.eval_one, map_one] at hmul
    exact .of_mul_eq_one g (IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf)) hmul)
  · rintro ⟨u, rfl⟩
    let P := ofMvPolynomialX K[X] σ (MvPolynomial.map Polynomial.C (↑u⁻¹ : MvPolynomial σ K))
    refine ⟨polyToRatFuncWeylAlgHom K σ P, (mem_parametricSubalgebra_iff K σ).mpr ⟨P, rfl⟩, ?_⟩
    have hp : polyToRatFuncWeylAlgHom K σ P = ofMvPolynomialX (RatFunc K) σ
        (MvPolynomial.map (algebraMap K (RatFunc K)) (↑u⁻¹ : MvPolynomial σ K)) := by
      rw [polyToRatFuncWeylAlgHom_def, ← AlgHom.coe_toRingHom, coe_mapScalarsAlgHom,
        mapScalars_ofMvPolynomialX, map_ratFunc_comp_C]
    rw [map_one, one_smul, hp]; ext; rw [val_ofMvPolynomialX_smul_twistedLoc, val_fsShiftGen,
      val_fsGen, ← map_mul, ← RingHom.map_mul, Units.inv_mul, map_one, map_one]

/-- Properness criterion: for `hf : f ≠ 0`, `bernsteinSatoIdeal K σ f ≠ ⊤ ↔ ¬ IsUnit f`. -/
theorem bernsteinSatoIdeal_ne_top_iff {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} (hf : f ≠ 0) : bernsteinSatoIdeal K σ f ≠ ⊤ ↔ ¬ IsUnit f :=
  (bernsteinSatoIdeal_eq_top_iff_isUnit hf).not

section MonicGeneratorProperties

variable {K σ : Type*} [Field K] [CharZero K] [Finite σ]

private lemma generator_bernsteinSatoIdeal_ne_zero (f : MvPolynomial σ K) :
    Submodule.IsPrincipal.generator (bernsteinSatoIdeal K σ f) ≠ 0 := fun h0 ↦ by
  have hg := Submodule.IsPrincipal.span_singleton_generator (bernsteinSatoIdeal K σ f)
  rw [h0, Submodule.span_zero_singleton] at hg
  exact bernsteinSatoIdeal_ne_bot K σ f hg.symm

/-- **Monicity of the Bernstein–Sato polynomial**: `bernsteinSatoPolynomial K σ f` is monic. -/
theorem monic_bernsteinSatoPolynomial (f : MvPolynomial σ K) :
    (bernsteinSatoPolynomial K σ f).Monic := by
  rw [bernsteinSatoPolynomial_def]
  exact Polynomial.monic_mul_leadingCoeff_inv (generator_bernsteinSatoIdeal_ne_zero f)

/-- `bernsteinSatoPolynomial K σ f` is nonzero. -/
theorem bernsteinSatoPolynomial_ne_zero (f : MvPolynomial σ K) :
    bernsteinSatoPolynomial K σ f ≠ 0 := (monic_bernsteinSatoPolynomial f).ne_zero

/-- `bernsteinSatoPolynomial K σ f` generates `bernsteinSatoIdeal K σ f`. -/
theorem span_bernsteinSatoPolynomial (f : MvPolynomial σ K) :
    Ideal.span {bernsteinSatoPolynomial K σ f} = bernsteinSatoIdeal K σ f := by
  have hg_ne := generator_bernsteinSatoIdeal_ne_zero f
  have hunit : IsUnit (Polynomial.C
      (Submodule.IsPrincipal.generator (bernsteinSatoIdeal K σ f)).leadingCoeff⁻¹) :=
    (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))).map Polynomial.C
  exact bernsteinSatoPolynomial_def K σ f ▸ (Ideal.span_singleton_mul_right_unit hunit _).trans
    (Submodule.IsPrincipal.span_singleton_generator (bernsteinSatoIdeal K σ f))

/-- `bernsteinSatoPolynomial K σ f` belongs to `bernsteinSatoIdeal K σ f`. -/
theorem bernsteinSatoPolynomial_mem_bernsteinSatoIdeal (f : MvPolynomial σ K) :
    bernsteinSatoPolynomial K σ f ∈ bernsteinSatoIdeal K σ f := by
  rw [← span_bernsteinSatoPolynomial]; exact Ideal.mem_span_singleton_self _

/-- **Divisibility characterization of the Bernstein–Sato polynomial**: `b_f(s) ∣ b(s)` in `K[X]`
iff `∃ P ∈ parametricSubalgebra K σ, P • fsShiftGen K σ f = b(s) • fsGen K σ f`. -/
theorem bernsteinSatoPolynomial_dvd_iff (f : MvPolynomial σ K) (b : K[X]) :
    bernsteinSatoPolynomial K σ f ∣ b ↔
      ∃ P ∈ parametricSubalgebra K σ,
        P • fsShiftGen K σ f = algebraMap K[X] (RatFunc K) b • fsGen K σ f := by
  rw [← Ideal.mem_span_singleton, span_bernsteinSatoPolynomial, mem_bernsteinSatoIdeal_iff]

/-- **Uniqueness of the Bernstein–Sato polynomial**: any monic generator of
`bernsteinSatoIdeal K σ f` equals `bernsteinSatoPolynomial K σ f`. -/
theorem eq_bernsteinSatoPolynomial_of_monic_of_span {f : MvPolynomial σ K} {q : K[X]}
    (hq_monic : q.Monic) (hq_span : Ideal.span {q} = bernsteinSatoIdeal K σ f) :
    q = bernsteinSatoPolynomial K σ f :=
  Polynomial.eq_of_monic_of_associated hq_monic (monic_bernsteinSatoPolynomial f)
    (Ideal.span_singleton_eq_span_singleton.mp
      (hq_span.trans (span_bernsteinSatoPolynomial f).symm))

end MonicGeneratorProperties

end BernsteinSatoExistence

section ParametricIdentities

variable {K σ : Type*} [Field K]

/-- Explicit functional identity `D_i • X_i^{s + 1} = (s + 1) • X_i^s` in
`ParametricFsModule K σ (MvPolynomial.X i)`. -/
theorem D_smul_fsShiftGen_X (i : σ) :
    D (RatFunc K) i • fsShiftGen K σ (MvPolynomial.X i) =
      algebraMap K[X] (RatFunc K) (Polynomial.X + 1) • fsGen K σ (MvPolynomial.X i) := by
  ext
  let xi : MvPolynomial σ (RatFunc K) :=
    MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.X i)
  have hpd : MvPolynomial.pderiv i xi = 1 := by
    change MvPolynomial.pderiv i (MvPolynomial.map _ (MvPolynomial.X i)) = 1
    rw [MvPolynomial.map_X, MvPolynomial.pderiv_X_self]
  let sf : Submonoid.powers xi := ⟨xi, Submonoid.mem_powers xi⟩
  have hdlog : logDeriv (RatFunc K) σ xi i * algebraMap _ _ xi = 1 := by
    rw [mul_comm, logDeriv_def, IsLocalization.mk'_spec' _ _ sf, hpd, map_one]
  rw [val_D_smul_twistedLoc, val_fsShiftGen, locPderiv_algebraMap, hdlog,
    TwistedLoc.val_smul, val_fsGen, hpd, map_one, map_add, RatFunc.algebraMap_X,
    map_one, add_smul, one_smul, add_comm]

private lemma twisted_D_step_X_pow {S : Type*} [CommRing S] (s : S) (i : σ) {r : ℕ}
    (hr : 1 ≤ r) (m : ℕ) :
    let xr : MvPolynomial σ S := MvPolynomial.X i ^ r
    D S i • (⟨algebraMap (MvPolynomial σ S) (Localization.Away xr)
      (MvPolynomial.X i ^ (m + 1))⟩ : TwistedLoc S σ s xr) =
      ((r : S) * s + ((m + 1 : ℕ) : S)) •
        ⟨algebraMap (MvPolynomial σ S) (Localization.Away xr) (MvPolynomial.X i ^ m)⟩ := by
  intro xr
  let sf : Submonoid.powers xr := ⟨xr, Submonoid.mem_powers xr⟩
  have hdlog : logDeriv S σ xr i *
      algebraMap (MvPolynomial σ S) (Localization.Away xr) (MvPolynomial.X i ^ (m + 1)) =
      algebraMap (MvPolynomial σ S) (Localization.Away xr) (r • MvPolynomial.X i ^ m) := by
    rw [logDeriv_def]
    apply (IsLocalization.map_units (Localization.Away xr) sf).mul_right_inj.mp
    change algebraMap _ _ xr * _ = algebraMap _ _ xr * _
    rw [← mul_assoc, IsLocalization.mk'_spec' _ _ sf, ← map_mul, ← map_mul]; congr 1
    change MvPolynomial.pderiv i (MvPolynomial.X i ^ r) * MvPolynomial.X i ^ (m + 1) =
      MvPolynomial.X i ^ r * (r • MvPolynomial.X i ^ m)
    rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, ← pow_add, ← pow_add, show r - 1 + (m + 1) = r + m by omega]
  ext; rw [val_D_smul_twistedLoc, TwistedLoc.val_smul, locPderiv_algebraMap,
    Derivation.leibniz_pow, Nat.add_sub_cancel, MvPolynomial.pderiv_X_self, smul_eq_mul,
    mul_one, hdlog, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S (m + 1),
    ← Nat.cast_smul_eq_nsmul S r, smul_smul, mul_comm s (r : S), ← add_smul, add_comm]

/-- **Iterated differential identity for coordinate powers**: for every `i : σ` and `r : ℕ`,
`(D_i ^ r) • (X_i^r)^{s + 1} = (∏_{j = 0}^{r - 1} (r s + (j + 1))) • (X_i^r)^s`. -/
theorem D_pow_smul_fsShiftGen_X_pow (i : σ) (r : ℕ) :
    (D (RatFunc K) i ^ r) • fsShiftGen K σ (MvPolynomial.X i ^ r) =
      algebraMap K[X] (RatFunc K)
        (∏ j ∈ Finset.range r,
          (Polynomial.C (r : K) * Polynomial.X + Polynomial.C ((j + 1 : ℕ) : K))) •
        fsGen K σ (MvPolynomial.X i ^ r) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [pow_zero (D (RatFunc K) i), one_smul, Finset.range_zero, Finset.prod_empty,
      RingHom.map_one, one_smul]
    ext; rw [val_fsShiftGen, val_fsGen, pow_zero, map_one, map_one]
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let xr : MvPolynomial σ (RatFunc K) := MvPolynomial.X i ^ r
    have hmap : MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.X i ^ r) = xr := by
      rw [map_pow, MvPolynomial.map_X]
    have hiter : ∀ k : ℕ, (D (RatFunc K) i ^ k) •
        (⟨algebraMap (MvPolynomial σ (RatFunc K)) (Localization.Away xr)
          (MvPolynomial.X i ^ k)⟩ : TwistedLoc (RatFunc K) σ RatFunc.X xr) =
        algebraMap K[X] (RatFunc K) (∏ j ∈ Finset.range k,
          (Polynomial.C (r : K) * Polynomial.X + Polynomial.C ((j + 1 : ℕ) : K))) • ⟨1⟩ := by
      intro k; induction k with
      | zero => rw [pow_zero, one_smul, Finset.range_zero, Finset.prod_empty, map_one, one_smul,
          pow_zero, map_one]
      | succ k ih =>
        have hfactor : ((r : RatFunc K) * RatFunc.X + ((k + 1 : ℕ) : RatFunc K)) =
            algebraMap K[X] (RatFunc K)
              (Polynomial.C (r : K) * Polynomial.X + Polynomial.C ((k + 1 : ℕ) : K)) := by
          simp [RatFunc.algebraMap_X]
        rw [pow_succ, mul_smul, twisted_D_step_X_pow RatFunc.X i hr k,
          smul_comm (D (RatFunc K) i ^ k), ih, hfactor, smul_smul, ← map_mul,
          mul_comm _ (∏ j ∈ Finset.range k, _), ← Finset.prod_range_succ]
    have htop := congrArg (TwistedLoc.congr (rfl : RatFunc.X = RatFunc.X) hmap.symm) (hiter r)
    rwa [(TwistedLoc.congr _ _).map_smul, TwistedLoc.congr_algebraMap,
      weyl_scalar_smul_eq (algebraMap K[X] (RatFunc K) _), (TwistedLoc.congr _ _).map_smul,
      ← weyl_scalar_smul_eq,
      show (⟨1⟩ : TwistedLoc (RatFunc K) σ RatFunc.X xr) =
        ⟨algebraMap (MvPolynomial σ (RatFunc K)) _ 1⟩ by ext; exact (map_one _).symm,
      TwistedLoc.congr_algebraMap,
      show (⟨algebraMap (MvPolynomial σ (RatFunc K)) _ 1⟩ :
        ParametricFsModule K σ (MvPolynomial.X i ^ r)) = fsGen K σ _ by
          ext; rw [val_fsGen, map_one],
      show (⟨algebraMap (MvPolynomial σ (RatFunc K)) _ (MvPolynomial.X i ^ r)⟩ :
        ParametricFsModule K σ (MvPolynomial.X i ^ r)) = fsShiftGen K σ _ by
          ext; rw [val_fsShiftGen, hmap]] at htop

end ParametricIdentities

section ExplicitExamples

variable {K σ : Type*} [Field K] [CharZero K] [Finite σ]

/-- **Bernstein–Sato polynomial of a nonzero constant**: for `hc : c ≠ 0`,
`bernsteinSatoPolynomial K σ (MvPolynomial.C c) = 1`. -/
theorem bernsteinSatoPolynomial_C {c : K} (hc : c ≠ 0) :
    bernsteinSatoPolynomial K σ (MvPolynomial.C c) = 1 := by
  have hunit : IsUnit (MvPolynomial.C c : MvPolynomial σ K) := (IsUnit.mk0 c hc).map MvPolynomial.C
  exact (eq_bernsteinSatoPolynomial_of_monic_of_span Polynomial.monic_one
    (Ideal.span_singleton_one.trans
      ((bernsteinSatoIdeal_eq_top_iff_isUnit hunit.ne_zero).mpr hunit).symm)).symm

/-- **Bernstein–Sato polynomial of a coordinate variable**: for every `i : σ`,
`bernsteinSatoPolynomial K σ (MvPolynomial.X i) = Polynomial.X + 1`. -/
theorem bernsteinSatoPolynomial_X (i : σ) :
    bernsteinSatoPolynomial K σ (MvPolynomial.X i) = Polynomial.X + 1 := by
  symm; refine eq_bernsteinSatoPolynomial_of_monic_of_span (Polynomial.monic_X_add_C 1)
    (le_antisymm ?_ fun b hb ↦ ?_)
  · rw [Ideal.span_singleton_le_iff_mem, mem_bernsteinSatoIdeal_iff]
    exact ⟨D (RatFunc K) i, D_mem_parametricSubalgebra K σ i, D_smul_fsShiftGen_X i⟩
  · rw [Ideal.mem_span_singleton]
    rcases (mem_bernsteinSatoIdeal_iff (K := K) (σ := σ)).mp hb with ⟨_, hmem, hP⟩
    rcases (mem_parametricSubalgebra_iff K σ).mp hmem with ⟨P, rfl⟩
    obtain ⟨g, hmul⟩ := specializeNegOne_relation (MvPolynomial.X i) hP
    have hXne : (MvPolynomial.X i : MvPolynomial σ K) ≠ 0 := MvPolynomial.X_ne_zero i
    have hinj := IsLocalization.injective (Localization.Away (MvPolynomial.X i : MvPolynomial σ K))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hXne))
    have hroot : b.IsRoot (-1 : K) := by
      change b.eval (-1 : K) = 0
      simpa using (congrArg MvPolynomial.constantCoeff (hinj hmul)).symm
    simpa [sub_neg_eq_add] using Polynomial.dvd_iff_isRoot.mpr hroot

/-- The Bernstein–Sato polynomial of `MvPolynomial.X i` vanishes at `s = -1`. -/
theorem eval_neg_one_bernsteinSatoPolynomial_X (i : σ) :
    (bernsteinSatoPolynomial K σ (MvPolynomial.X i)).eval (-1 : K) = 0 := by
  rw [bernsteinSatoPolynomial_X]; simp

/-- **Bernstein–Sato divisibility bound for coordinate powers**: for `1 ≤ r`,
`bernsteinSatoPolynomial K σ (MvPolynomial.X i ^ r)` divides
`∏_{j = 0}^{r - 1} (X + (j + 1) / r)`. -/
theorem bernsteinSatoPolynomial_X_pow_dvd (i : σ) {r : ℕ} (hr : 1 ≤ r) :
    bernsteinSatoPolynomial K σ (MvPolynomial.X i ^ r) ∣
      ∏ j ∈ Finset.range r, (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : K) / (r : K))) := by
  have hdvd := (bernsteinSatoPolynomial_dvd_iff _ _).mpr
    ⟨D (RatFunc K) i ^ r, pow_mem (D_mem_parametricSubalgebra K σ i) r,
      D_pow_smul_fsShiftGen_X_pow i r⟩
  have hr0 : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : (∏ j ∈ Finset.range r,
        (Polynomial.C (r : K) * Polynomial.X + Polynomial.C ((j + 1 : ℕ) : K))) *
      Polynomial.C ((r : K)⁻¹ ^ r) =
      ∏ j ∈ Finset.range r, (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : K) / (r : K))) := by
    rw [show Polynomial.C ((r : K)⁻¹ ^ r) = ∏ _j ∈ Finset.range r, Polynomial.C (r : K)⁻¹ by
      rw [Finset.prod_const, Finset.card_range, map_pow], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [add_mul, mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hr0,
      Polynomial.C_1, one_mul, ← Polynomial.C_mul, div_eq_mul_inv]
  exact hprod ▸ dvd_mul_of_dvd_left hdvd _

/-- Concrete `[Nontrivial]` positive and negative witness for `bernsteinSatoIdeal` over `ℚ` and
`Fin 2`: `Polynomial.X + 1 ∈ bernsteinSatoIdeal ℚ (Fin 2) (MvPolynomial.X 0)` whereas `1` is not. -/
theorem exists_nontrivial_bernsteinSatoIdeal_mem_and_notMem :
    Polynomial.X + 1 ∈ bernsteinSatoIdeal ℚ (Fin 2) (MvPolynomial.X 0) ∧
      (1 : ℚ[X]) ∉ bernsteinSatoIdeal ℚ (Fin 2) (MvPolynomial.X 0) := by
  refine ⟨?_, fun h1 ↦ ?_⟩
  · rw [← span_bernsteinSatoPolynomial, bernsteinSatoPolynomial_X]
    exact Ideal.mem_span_singleton_self _
  · rw [← span_bernsteinSatoPolynomial, bernsteinSatoPolynomial_X, Ideal.mem_span_singleton] at h1
    have hdeg := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
    rw [show (Polynomial.X + 1 : ℚ[X]) = Polynomial.X + Polynomial.C 1 by simp,
      Polynomial.natDegree_X_add_C, Polynomial.natDegree_one] at hdeg
    omega

end ExplicitExamples

end WeylAlgebra
