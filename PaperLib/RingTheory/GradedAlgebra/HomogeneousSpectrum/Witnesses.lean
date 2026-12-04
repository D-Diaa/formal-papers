module

public import PaperLib.Algebra.Group.PositiveDegrees.Filtration
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import PaperLib.RingTheory.GradedAlgebra.HomogeneousSpectrum.TwistZero

/-!
# Concrete Witnesses and Sharpness Counterexamples for `HomogeneousSpectrum`

This module provides concrete `[Nontrivial]` witnesses and hypothesis-sharpness counterexamples for
the homogeneous prime spectrum theory developed in
`PaperLib.RingTheory.GradedAlgebra.HomogeneousSpectrum.{Basic,Localization,TwistZero}`:

1. **Polynomial ring over `ℚ`** (`HomogeneousSpectrum.polynomial_rat_witness`):
   - On `ℚ[X]` with its standard `ℕ`-grading `Polynomial.homogeneousSubmodule ℚ`, `(0)` and `(X)`
     witness `Nontrivial (HomogeneousSpectrum (Polynomial.homogeneousSubmodule ℚ))`, and
     `basicOpen X` is nonempty and proper.
   - On `ℚ[X]` with its `ℤ`-grading `PaperLib.PositiveDegrees.polynomialIntGrade ℚ`, localizing at
     `Submonoid.powers X` openly embeds the singleton `HomogeneousSpectrum` of `ℚ[X, X⁻¹]` onto
     `basicOpen X`.
2. **Bivariate twist-zero localization**
   (`HomogeneousSpectrum.mvPolynomial_fin2_twistZero_witness`):
   - On `MvPolynomial (Fin 2) ℚ` graded by `ℕ × ℤ` with weights `(1, 0)` and `(0, 1)`, the
     twist-cofinal submonoid `Submonoid.powers (X 0)` yields an open embedding of
     `HomogeneousSpectrum (Localization.twistZeroGrading _ _)` onto `basicOpen (X 0)`, and the
     twist-zero spectrum is nontrivial (witnessed by `(0)` and `(X 1)`).
3. **Sharpness of injective degree map for pullback**
   (`HomogeneousSpectrum.eval_one_not_isHomogeneous_comap_witness`):
   - `Polynomial.evalRingHom 1 : ℚ[X] →+* ℚ` sends every homogeneous polynomial to a homogeneous
     element of trivially graded `ℚ`, yet pulls back the homogeneous prime `⊥` to the
     non-homogeneous ideal `(X - 1)`.
4. **Sharpness of ordered twist monoid for twist-zero homeomorphism**
   (`HomogeneousSpectrum.zmod2_twistZero_not_bijective_witness`):
   - On `ℚ × ℚ` graded by `ZMod 2 × Unit` with `(1, 1)` in `(0, ())` and `(1, -1)` in `(1, ())`,
     `Submonoid.powers (1, -1)` is homogeneous and twist-cofinal, `HomogeneousSpectrum` of the
     ambient ring is empty, while `HomogeneousSpectrum` of `twistZeroGrading` is nonempty (`⊥` is
     prime).

## Main declarations

- `HomogeneousSpectrum.polynomial_rat_witness`
- `HomogeneousSpectrum.mvPolynomial_fin2_twistZero_witness`
- `HomogeneousSpectrum.eval_one_not_isHomogeneous_comap_witness`
- `HomogeneousSpectrum.zmod2_twistZero_not_bijective_witness`
-/

public section

open DirectSum SetLike Topology

namespace HomogeneousSpectrum

/-! ### 1. Polynomial ring `ℚ[X]` witness (`ℕ`-grading and `ℤ`-graded localization) -/

/-- Concrete `[Nontrivial]` and open-immersion witness on `ℚ[X]`:
1. `(0)` and `(X)` are distinct points of `HomogeneousSpectrum (Polynomial.homogeneousSubmodule ℚ)`,
   witnessing nontriviality and proper nonemptiness of `basicOpen X`.
2. Over the `ℤ`-grading `PaperLib.PositiveDegrees.polynomialIntGrade ℚ`, localizing at
   `Submonoid.powers X` openly embeds the singleton `HomogeneousSpectrum` of the localized graded
   ring onto `basicOpen X`. -/
theorem polynomial_rat_witness :
    let 𝒜 := Polynomial.homogeneousSubmodule ℚ
    let ℬ := PaperLib.PositiveDegrees.polynomialIntGrade ℚ
    let hX : SetLike.IsHomogeneousElem ℬ (Polynomial.X : Polynomial ℚ) :=
      ⟨1, (PaperLib.PositiveDegrees.mem_polynomialIntGrade_iff).mpr fun m hm ↦ by
        rw [Polynomial.support_X, Finset.mem_singleton] at hm; exact congr_arg Nat.cast hm⟩
    let _ : (Submonoid.powers (Polynomial.X : Polynomial ℚ)).IsHomogeneous ℬ :=
      Submonoid.isHomogeneous_powers hX
    Nontrivial (HomogeneousSpectrum 𝒜) ∧
      (basicOpen 𝒜 (Polynomial.X : Polynomial ℚ)).Nonempty ∧
      basicOpen 𝒜 (Polynomial.X : Polynomial ℚ) ≠ Set.univ ∧
      IsOpenEmbedding (HomogeneousSpectrum.comap
        (Localization.gradedAlgebraMap ℬ (Submonoid.powers (Polynomial.X : Polynomial ℚ)))) ∧
      Set.range (HomogeneousSpectrum.comap
        (Localization.gradedAlgebraMap ℬ (Submonoid.powers (Polynomial.X : Polynomial ℚ)))) =
        basicOpen ℬ (Polynomial.X : Polynomial ℚ) ∧
      Nonempty (HomogeneousSpectrum
        (Localization.gradedSubmodule ℬ (Submonoid.powers (Polynomial.X : Polynomial ℚ)))) ∧
      Subsingleton (HomogeneousSpectrum
        (Localization.gradedSubmodule ℬ (Submonoid.powers (Polynomial.X : Polynomial ℚ)))) := by
  dsimp only
  set 𝒜 := Polynomial.homogeneousSubmodule ℚ
  set ℬ := PaperLib.PositiveDegrees.polynomialIntGrade ℚ
  have hX_mem : (Polynomial.X : Polynomial ℚ) ∈ ℬ 1 :=
    (PaperLib.PositiveDegrees.mem_polynomialIntGrade_iff).mpr fun m hm ↦ by
      rw [Polynomial.support_X, Finset.mem_singleton] at hm; exact congr_arg Nat.cast hm
  have hX : SetLike.IsHomogeneousElem ℬ (Polynomial.X : Polynomial ℚ) := ⟨1, hX_mem⟩
  let _ : (Submonoid.powers (Polynomial.X : Polynomial ℚ)).IsHomogeneous ℬ :=
    Submonoid.isHomogeneous_powers hX
  let p0 : HomogeneousSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot⟩
  have hX_prime : (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))).IsPrime := by
    rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
    exact Polynomial.prime_X
  let pX : HomogeneousSpectrum 𝒜 :=
    ⟨⟨Ideal.span {Polynomial.X},
      Ideal.isHomogeneous_span_singleton 𝒜 ⟨1, Polynomial.X_mem_homogeneousSubmodule ℚ⟩⟩,
      hX_prime⟩
  have hp0_ne_pX : p0 ≠ pX := fun h ↦ by
    have hmem : (Polynomial.X : Polynomial ℚ) ∈ p0.asHomogeneousIdeal := by
      rw [h]; exact Ideal.subset_span rfl
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)
  have hp0_mem : p0 ∈ basicOpen 𝒜 (Polynomial.X : Polynomial ℚ) := by
    rw [mem_basicOpen]
    exact fun h ↦ Polynomial.X_ne_zero (Ideal.mem_bot.mp h)
  have hpX_not : pX ∉ basicOpen 𝒜 (Polynomial.X : Polynomial ℚ) := by
    rw [mem_basicOpen, not_not]
    exact Ideal.subset_span rfl
  have hopen := HomogeneousSpectrum.localizationAway_isOpenEmbedding ℬ hX
  have hrange := HomogeneousSpectrum.localizationAway_range ℬ hX
  let q0 : HomogeneousSpectrum ℬ := ⟨⊥, Ideal.isPrime_bot⟩
  have hq0_mem : q0 ∈ basicOpen ℬ (Polynomial.X : Polynomial ℚ) := by
    rw [mem_basicOpen]
    exact fun h ↦ Polynomial.X_ne_zero (Ideal.mem_bot.mp h)
  have huniq : ∀ p ∈ basicOpen ℬ (Polynomial.X : Polynomial ℚ), p = q0 := by
    intro p hp
    rw [mem_basicOpen] at hp
    refine HomogeneousSpectrum.ext (HomogeneousIdeal.ext' fun n f hf ↦ ?_)
    refine ⟨fun hfp ↦ ?_, fun hf0 ↦ (Ideal.mem_bot.mp hf0) ▸ p.asHomogeneousIdeal.toIdeal.zero_mem⟩
    by_contra hf_ne
    obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr hf_ne
    have hmn : (m : ℤ) = n := (PaperLib.PositiveDegrees.mem_polynomialIntGrade_iff).mp hf m hm
    have hf_eq : f = Polynomial.C (f.coeff m) * Polynomial.X ^ m := by
      ext k
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hkm
      · subst hkm; rfl
      · by_contra hck
        have hkn := (PaperLib.PositiveDegrees.mem_polynomialIntGrade_iff).mp hf k
          (Polynomial.mem_support_iff.mpr hck)
        exact hkm (Int.ofNat.inj (hkn.trans hmn.symm))
    have hcm : f.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
    rw [hf_eq] at hfp
    rcases p.isPrime.mem_or_mem hfp with hc | hXm
    · exact p.isPrime.ne_top (p.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem hc
        ((isUnit_iff_ne_zero.mpr hcm).map Polynomial.C))
    · exact hp (p.isPrime.mem_of_pow_mem m hXm)
  have hne : Nonempty (HomogeneousSpectrum
      (Localization.gradedSubmodule ℬ (Submonoid.powers (Polynomial.X : Polynomial ℚ)))) := by
    obtain ⟨x, _⟩ := hrange ▸ hq0_mem
    exact ⟨x⟩
  have hsub : Subsingleton (HomogeneousSpectrum
      (Localization.gradedSubmodule ℬ (Submonoid.powers (Polynomial.X : Polynomial ℚ)))) := by
    refine ⟨fun x y ↦ hopen.injective ?_⟩
    have hx : HomogeneousSpectrum.comap
        (Localization.gradedAlgebraMap ℬ (Submonoid.powers (Polynomial.X : Polynomial ℚ))) x ∈
        basicOpen ℬ (Polynomial.X : Polynomial ℚ) := hrange ▸ ⟨x, rfl⟩
    have hy : HomogeneousSpectrum.comap
        (Localization.gradedAlgebraMap ℬ (Submonoid.powers (Polynomial.X : Polynomial ℚ))) y ∈
        basicOpen ℬ (Polynomial.X : Polynomial ℚ) := hrange ▸ ⟨y, rfl⟩
    exact (huniq _ hx).trans (huniq _ hy).symm
  exact ⟨⟨⟨p0, pX, hp0_ne_pX⟩⟩, ⟨p0, hp0_mem⟩, fun h ↦ hpX_not (h ▸ Set.mem_univ _),
    hopen, hrange, hne, hsub⟩

/-! ### 2. Bivariate `ℕ × ℤ`-graded twist-zero localization witness -/

/-- Concrete `[Nontrivial]` witness for `twistZeroSubring`, `twistZeroGrading`, and
`twistZeroComap_away_isOpenEmbedding` on `MvPolynomial (Fin 2) ℚ` graded by `ℕ × ℤ` with
`deg (X 0) = (1, 0)` and `deg (X 1) = (0, 1)`, localized at `Submonoid.powers (X 0)`. -/
theorem mvPolynomial_fin2_twistZero_witness :
    let w : Fin 2 → ℕ × ℤ := ![(1, 0), (0, 1)]
    let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℚ w
    let _ : GradedAlgebra 𝒜 := MvPolynomial.weightedGradedAlgebra ℚ w
    let hX0 : SetLike.IsHomogeneousElem 𝒜 (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) :=
      ⟨(1, 0), by
        rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
        simpa [w] using MvPolynomial.isWeightedHomogeneous_X ℚ w (0 : Fin 2)⟩
    let hcofinal : ∀ m : ℕ, ∃ (s : Submonoid.powers (MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) ℚ)) (d : ℤ), (s : MvPolynomial (Fin 2) ℚ) ∈ 𝒜 (m, d) := fun m ↦
      ⟨⟨MvPolynomial.X 0 ^ m, m, rfl⟩, 0, by
        rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
        simpa [w] using (MvPolynomial.isWeightedHomogeneous_X ℚ w (0 : Fin 2)).pow m⟩
    let _ : (Submonoid.powers (MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) ℚ)).IsHomogeneous 𝒜 := Submonoid.isHomogeneous_powers hX0
    IsOpenEmbedding (twistZeroComap 𝒜 (Submonoid.powers (MvPolynomial.X (0 : Fin 2))) hcofinal) ∧
      Set.range (twistZeroComap 𝒜 (Submonoid.powers (MvPolynomial.X (0 : Fin 2))) hcofinal) =
        basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) ∧
      Nontrivial (HomogeneousSpectrum (Localization.twistZeroGrading 𝒜
        (Submonoid.powers (MvPolynomial.X (0 : Fin 2))))) := by
  dsimp only
  let w : Fin 2 → ℕ × ℤ := ![(1, 0), (0, 1)]
  let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℚ w
  let _ : GradedAlgebra 𝒜 := MvPolynomial.weightedGradedAlgebra ℚ w
  have hX0_mem : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ 𝒜 (1, 0) := by
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    simpa [w] using MvPolynomial.isWeightedHomogeneous_X ℚ w (0 : Fin 2)
  have hX1_mem : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ 𝒜 (0, 1) := by
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    simpa [w] using MvPolynomial.isWeightedHomogeneous_X ℚ w (1 : Fin 2)
  have hX0 : SetLike.IsHomogeneousElem 𝒜 (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) :=
    ⟨(1, 0), hX0_mem⟩
  let hcofinal : ∀ m : ℕ, ∃ (s : Submonoid.powers (MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) ℚ)) (d : ℤ), (s : MvPolynomial (Fin 2) ℚ) ∈ 𝒜 (m, d) := fun m ↦
    ⟨⟨MvPolynomial.X 0 ^ m, m, rfl⟩, 0, by
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      simpa [w] using (MvPolynomial.isWeightedHomogeneous_X ℚ w (0 : Fin 2)).pow m⟩
  let _ : (Submonoid.powers (MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) ℚ)).IsHomogeneous 𝒜 := Submonoid.isHomogeneous_powers hX0
  obtain ⟨hopen, hrange⟩ := twistZeroComap_away_isOpenEmbedding 𝒜 hX0 hcofinal
  let ev : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
  have hev_ker : RingHom.ker ev = Ideal.span {MvPolynomial.X (1 : Fin 2)} := by
    have hev_mon : ∀ (e : Fin 2 →₀ ℕ) (c : ℚ),
        ev (MvPolynomial.monomial e c) =
          if e 1 = 0 then Polynomial.C c * Polynomial.X ^ (e 0) else 0 := fun e c ↦ by
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      by_cases he1 : e 1 = 0
      · simp [he1]
      · simp [he1, zero_pow he1]
    refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [RingHom.mem_ker] at hp
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun d hd ↦ ?_
      by_cases hd1 : d 1 = 0
      · exfalso
        have hcoeff : (ev p).coeff (d 0) = p.coeff d := by
          conv_lhs => rw [p.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
          refine (Finset.sum_eq_single d (fun e _ hed ↦ ?_)
            (fun hn ↦ absurd hd hn)).trans ?_
          · rw [Polynomial.lcoeff_apply, hev_mon]
            split_ifs with he1
            · have he0 : e 0 ≠ d 0 := fun h0 ↦ hed (Finsupp.ext fun i ↦ by
                fin_cases i
                · exact h0
                · exact he1.trans hd1.symm)
              simp [he0.symm]
            · exact Polynomial.coeff_zero _
          · simp [Polynomial.lcoeff_apply, hev_mon, hd1]
        have h0 : p.coeff d = 0 := by rw [← hcoeff, hp, Polynomial.coeff_zero]
        exact (MvPolynomial.mem_support_iff.mp hd) h0
      · have hsplit : (d - Finsupp.single (1 : Fin 2) 1) + Finsupp.single (1 : Fin 2) 1 = d := by
          ext i
          by_cases hi : i = 1
          · subst hi; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hd1)]
          · simp [Finsupp.single_eq_of_ne hi]
        have hmon : MvPolynomial.monomial d (p.coeff d) =
            MvPolynomial.monomial (d - Finsupp.single (1 : Fin 2) 1) (p.coeff d) *
              MvPolynomial.X (1 : Fin 2) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hsplit]
        rw [hmon]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rintro _ rfl
      simp [ev, RingHom.mem_ker]
  have hX1_prime :
      (Ideal.span ({MvPolynomial.X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).IsPrime :=
    hev_ker ▸ RingHom.ker_isPrime ev
  let p0 : HomogeneousSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot⟩
  let p1 : HomogeneousSpectrum 𝒜 :=
    ⟨⟨Ideal.span {MvPolynomial.X (1 : Fin 2)},
      Ideal.isHomogeneous_span_singleton 𝒜 ⟨(0, 1), hX1_mem⟩⟩, hX1_prime⟩
  have hp0_mem : p0 ∈ Set.range
      (twistZeroComap 𝒜 (Submonoid.powers (MvPolynomial.X (0 : Fin 2))) hcofinal) := by
    rw [hrange, mem_basicOpen]
    exact fun h ↦ MvPolynomial.X_ne_zero (0 : Fin 2) (Ideal.mem_bot.mp h)
  have hp1_mem : p1 ∈ Set.range
      (twistZeroComap 𝒜 (Submonoid.powers (MvPolynomial.X (0 : Fin 2))) hcofinal) := by
    rw [hrange, mem_basicOpen]
    intro h
    have hker : MvPolynomial.X (0 : Fin 2) ∈ RingHom.ker ev := hev_ker ▸ h
    rw [RingHom.mem_ker] at hker
    simp [ev] at hker
  obtain ⟨q0, hq0⟩ := hp0_mem
  obtain ⟨q1, hq1⟩ := hp1_mem
  have hq0_ne_q1 : q0 ≠ q1 := fun heq ↦ by
    have hp : p0 = p1 := by rw [← hq0, ← hq1, heq]
    have hmem : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ p0.asHomogeneousIdeal := by
      rw [hp]; exact Ideal.subset_span rfl
    exact MvPolynomial.X_ne_zero (1 : Fin 2) (Ideal.mem_bot.mp hmem)
  exact ⟨hopen, hrange, ⟨⟨q0, q1, hq0_ne_q1⟩⟩⟩

/-! ### 3. Sharpness of injective degree map for homogeneous pullback -/

private def unitTopGrading : Unit → Submodule ℚ ℚ := fun _ ↦ ⊤

private instance instGradedMonoidUnitTopGrading : SetLike.GradedMonoid unitTopGrading where
  one_mem := Submodule.mem_top
  mul_mem _ _ _ _ _ _ := Submodule.mem_top

private def unitTopDecompose : ℚ →+ ⨁ u : Unit, unitTopGrading u where
  toFun x := DirectSum.of (fun u ↦ unitTopGrading u) () ⟨x, Submodule.mem_top⟩
  map_zero' := map_zero (DirectSum.of (fun u ↦ unitTopGrading u) ())
  map_add' x y :=
    map_add (DirectSum.of (fun u ↦ unitTopGrading u) ())
      ⟨x, Submodule.mem_top⟩ ⟨y, Submodule.mem_top⟩

private instance instDecompositionUnitTopGrading : DirectSum.Decomposition unitTopGrading where
  decompose' := unitTopDecompose
  left_inv x := by simp [unitTopDecompose]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of u z =>
      rcases u with ⟨⟩
      simp [unitTopDecompose]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

private instance instGradedAlgebraUnitTopGrading : GradedAlgebra unitTopGrading where

/-- Counterexample showing that `Ideal.IsHomogeneous.comap` fails if `φ : A →+* B` merely maps
homogeneous elements to homogeneous elements without an injective degree map:
`Polynomial.evalRingHom 1 : ℚ[X] →+* ℚ` sends every homogeneous polynomial to a homogeneous element
of trivially `Unit`-graded `ℚ`, yet the pullback of the homogeneous prime `⊥` is `(X - 1)`, which
is not homogeneous. -/
theorem eval_one_not_isHomogeneous_comap_witness :
    ∃ (ℬ : Unit → Submodule ℚ ℚ) (_ : GradedAlgebra ℬ),
      let 𝒜 := Polynomial.homogeneousSubmodule ℚ
      let φ : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 1
      (∀ x, SetLike.IsHomogeneousElem 𝒜 x → SetLike.IsHomogeneousElem ℬ (φ x)) ∧
        (⊥ : Ideal ℚ).IsHomogeneous ℬ ∧
        ¬ ((⊥ : Ideal ℚ).comap φ).IsHomogeneous 𝒜 := by
  refine ⟨unitTopGrading, inferInstance, fun _ _ ↦ ⟨(), Submodule.mem_top⟩,
    (⊥ : HomogeneousIdeal unitTopGrading).isHomogeneous, fun hhom ↦ ?_⟩
  have hmem : (Polynomial.X - 1 : Polynomial ℚ) ∈
      (⊥ : Ideal ℚ).comap (Polynomial.evalRingHom 1) := by
    simp [Ideal.mem_comap]
  have h1 := hhom 1 hmem
  have hproj : GradedRing.proj (Polynomial.homogeneousSubmodule ℚ) 1
      (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X := by
    rw [map_sub, GradedRing.proj_apply, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same _ (Polynomial.X_mem_homogeneousSubmodule ℚ),
      DirectSum.decompose_of_mem_ne _ (SetLike.one_mem_graded (Polynomial.homogeneousSubmodule ℚ))
        (by decide), sub_zero]
  rw [← GradedRing.proj_apply, hproj, Ideal.mem_comap, Ideal.mem_bot] at h1
  simp at h1

/-! ### 4. Sharpness of ordered twist monoid for twist-zero homeomorphism -/

private def zmod2UnitGrading (i : ZMod 2 × Unit) : Submodule ℚ (ℚ × ℚ) :=
  if i.1 = 0 then
    { carrier := {p | p.1 = p.2}
      add_mem' := fun {a b} ha hb ↦ by change a.1 + b.1 = a.2 + b.2; rw [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by change c * a.1 = c * a.2; rw [ha] }
  else
    { carrier := {p | p.1 = -p.2}
      add_mem' := fun {a b} ha hb ↦ by change a.1 + b.1 = -(a.2 + b.2); rw [ha, hb]; ring
      zero_mem' := by change (0 : ℚ) = -(0 : ℚ); ring
      smul_mem' := fun c {a} ha ↦ by change c * a.1 = -(c * a.2); rw [ha]; ring }

private lemma zmod2_eq_zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i; decide

private lemma mem_zmod2UnitGrading_zero {p : ℚ × ℚ} :
    p ∈ zmod2UnitGrading (0, ()) ↔ p.1 = p.2 := by
  simp [zmod2UnitGrading]

private lemma mem_zmod2UnitGrading_one {p : ℚ × ℚ} :
    p ∈ zmod2UnitGrading (1, ()) ↔ p.1 = -p.2 := by
  simp [zmod2UnitGrading]

private instance instGradedMonoidZmod2UnitGrading :
    SetLike.GradedMonoid zmod2UnitGrading where
  one_mem := mem_zmod2UnitGrading_zero.mpr rfl
  mul_mem := fun ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩ x y hx hy ↦ by
    rcases zmod2_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one j with rfl | rfl
    · rw [mem_zmod2UnitGrading_zero] at hx hy
      have h0 : ((0 : ZMod 2), ()) + ((0 : ZMod 2), ()) = (0, ()) := by decide
      rw [h0, mem_zmod2UnitGrading_zero]; change x.1 * y.1 = x.2 * y.2; rw [hx, hy]
    · rw [mem_zmod2UnitGrading_zero] at hx; rw [mem_zmod2UnitGrading_one] at hy
      have h1 : ((0 : ZMod 2), ()) + ((1 : ZMod 2), ()) = (1, ()) := by decide
      rw [h1, mem_zmod2UnitGrading_one]; change x.1 * y.1 = -(x.2 * y.2); rw [hx, hy]; ring
    · rw [mem_zmod2UnitGrading_one] at hx; rw [mem_zmod2UnitGrading_zero] at hy
      have h1 : ((1 : ZMod 2), ()) + ((0 : ZMod 2), ()) = (1, ()) := by decide
      rw [h1, mem_zmod2UnitGrading_one]; change x.1 * y.1 = -(x.2 * y.2); rw [hx, hy]; ring
    · rw [mem_zmod2UnitGrading_one] at hx hy
      have h0 : ((1 : ZMod 2), ()) + ((1 : ZMod 2), ()) = (0, ()) := by decide
      rw [h0, mem_zmod2UnitGrading_zero]; change x.1 * y.1 = x.2 * y.2; rw [hx, hy]; ring

private def zmod2UnitDecompose :
    ℚ × ℚ →+ ⨁ i : ZMod 2 × Unit, zmod2UnitGrading i where
  toFun p :=
    DirectSum.of (fun i ↦ zmod2UnitGrading i) (0, ())
      ⟨((p.1 + p.2) / 2, (p.1 + p.2) / 2), mem_zmod2UnitGrading_zero.mpr rfl⟩ +
    DirectSum.of (fun i ↦ zmod2UnitGrading i) (1, ())
      ⟨((p.1 - p.2) / 2, -(p.1 - p.2) / 2), mem_zmod2UnitGrading_one.mpr (by ring)⟩
  map_zero' := by
    have h0 : (⟨(((0 : ℚ × ℚ).1 + (0 : ℚ × ℚ).2) / 2, ((0 : ℚ × ℚ).1 + (0 : ℚ × ℚ).2) / 2),
        mem_zmod2UnitGrading_zero.mpr rfl⟩ : zmod2UnitGrading (0, ())) = 0 :=
      Subtype.ext (Prod.ext (by norm_num) (by norm_num))
    have h1 : (⟨(((0 : ℚ × ℚ).1 - (0 : ℚ × ℚ).2) / 2, -((0 : ℚ × ℚ).1 - (0 : ℚ × ℚ).2) / 2),
        mem_zmod2UnitGrading_one.mpr (by ring)⟩ : zmod2UnitGrading (1, ())) = 0 :=
      Subtype.ext (Prod.ext (by norm_num) (by norm_num))
    rw [h0, h1, map_zero, map_zero, add_zero]
  map_add' p q := by
    rw [add_add_add_comm, ← map_add, ← map_add]
    congr 1 <;> congr 1 <;>
      exact Subtype.ext (Prod.ext (by dsimp; ring) (by dsimp; ring))

private instance instDecompositionZmod2UnitGrading :
    DirectSum.Decomposition zmod2UnitGrading where
  decompose' := zmod2UnitDecompose
  left_inv p := by
    simp only [zmod2UnitDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add,
      DirectSum.coeAddMonoidHom_of]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i z =>
      rcases i with ⟨i, ⟨⟩⟩
      rw [DirectSum.coeAddMonoidHom_of]
      rcases zmod2_eq_zero_or_one i with rfl | rfl
      · have hz := mem_zmod2UnitGrading_zero.mp z.2
        have h1 : (⟨((z.1.1 - z.1.2) / 2, -(z.1.1 - z.1.2) / 2),
            mem_zmod2UnitGrading_one.mpr (by ring)⟩ : zmod2UnitGrading (1, ())) = 0 :=
          Subtype.ext (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
        have h0 : (⟨((z.1.1 + z.1.2) / 2, (z.1.1 + z.1.2) / 2),
            mem_zmod2UnitGrading_zero.mpr rfl⟩ : zmod2UnitGrading (0, ())) = z :=
          Subtype.ext (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
        change DirectSum.of (fun i ↦ zmod2UnitGrading i) (0, ()) _ +
          DirectSum.of (fun i ↦ zmod2UnitGrading i) (1, ()) _ = _
        rw [h0, h1, map_zero, add_zero]
      · have hz := mem_zmod2UnitGrading_one.mp z.2
        have h0 : (⟨((z.1.1 + z.1.2) / 2, (z.1.1 + z.1.2) / 2),
            mem_zmod2UnitGrading_zero.mpr rfl⟩ : zmod2UnitGrading (0, ())) = 0 :=
          Subtype.ext (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
        have h1 : (⟨((z.1.1 - z.1.2) / 2, -(z.1.1 - z.1.2) / 2),
            mem_zmod2UnitGrading_one.mpr (by ring)⟩ : zmod2UnitGrading (1, ())) = z :=
          Subtype.ext (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
        change DirectSum.of (fun i ↦ zmod2UnitGrading i) (0, ()) _ +
          DirectSum.of (fun i ↦ zmod2UnitGrading i) (1, ()) _ = _
        rw [h0, h1, map_zero, zero_add]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

private instance instGradedAlgebraZmod2UnitGrading : GradedAlgebra zmod2UnitGrading where

/-- Counterexample showing that `[LinearOrder M] [IsOrderedCancelAddMonoid M]` is sharp for the
twist-zero spectrum homeomorphism: on `ℚ × ℚ` graded by `ZMod 2 × Unit` with `(1, 1)` in `(0, ())`
and `(1, -1)` in `(1, ())`, the submonoid `S = Submonoid.powers (1, -1)` is homogeneous and
twist-cofinal, `HomogeneousSpectrum` of the ambient ring is empty, while `HomogeneousSpectrum` of
`Localization.twistZeroGrading` is nonempty (its zero ideal is prime). -/
theorem zmod2_twistZero_not_bijective_witness :
    ∃ (𝒜 : ZMod 2 × Unit → Submodule ℚ (ℚ × ℚ)) (_ : GradedAlgebra 𝒜)
      (S : Submonoid (ℚ × ℚ)) (_ : S.IsHomogeneous 𝒜),
      (∀ m : ZMod 2, ∃ (s : S) (d : Unit), (s : ℚ × ℚ) ∈ 𝒜 (m, d)) ∧
        IsEmpty (HomogeneousSpectrum 𝒜) ∧
        Nonempty (HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S)) := by
  let u : ℚ × ℚ := (1, -1)
  let S : Submonoid (ℚ × ℚ) := Submonoid.powers u
  have hu : SetLike.IsHomogeneousElem zmod2UnitGrading u :=
    ⟨(1, ()), mem_zmod2UnitGrading_one.mpr (by norm_num [u])⟩
  let _ : S.IsHomogeneous zmod2UnitGrading := Submonoid.isHomogeneous_powers hu
  refine ⟨zmod2UnitGrading, inferInstance, S, inferInstance, fun m ↦ ?_, ⟨fun p ↦ ?_⟩, ?_⟩
  · rcases zmod2_eq_zero_or_one m with rfl | rfl
    · exact ⟨1, (), SetLike.one_mem_graded zmod2UnitGrading⟩
    · exact ⟨⟨u, Submonoid.mem_powers u⟩, (), mem_zmod2UnitGrading_one.mpr (by norm_num [u])⟩
  · have hprod : ((1, 0) : ℚ × ℚ) * (0, 1) ∈ p.asHomogeneousIdeal.toIdeal := by
      have h0 : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := Prod.ext (by norm_num) (by norm_num)
      exact h0 ▸ p.asHomogeneousIdeal.toIdeal.zero_mem
    have hproj0 : ∀ a : ℚ × ℚ,
        (DirectSum.decompose zmod2UnitGrading a (0, ()) : ℚ × ℚ) =
          ((a.1 + a.2) / 2, (a.1 + a.2) / 2) := fun a ↦ by
      change (zmod2UnitDecompose a (0, ()) : ℚ × ℚ) = _
      simp only [zmod2UnitDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DirectSum.add_apply,
        DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne _ _ _ (by decide : ((0 : ZMod 2), ()) ≠ (1, ())), add_zero]
    have hhalf : ((1 / 2, 1 / 2) : ℚ × ℚ) ∈ p.asHomogeneousIdeal.toIdeal := by
      rcases p.isPrime.mem_or_mem hprod with h1 | h2
      · have h := p.asHomogeneousIdeal.isHomogeneous (0, ()) h1
        rw [hproj0] at h; simpa using h
      · have h := p.asHomogeneousIdeal.isHomogeneous (0, ()) h2
        rw [hproj0] at h; simpa using h
    have h1 : (1 : ℚ × ℚ) ∈ p.asHomogeneousIdeal.toIdeal := by
      have heq : (1 : ℚ × ℚ) = ((2, 2) : ℚ × ℚ) * (1 / 2, 1 / 2) :=
        Prod.ext (by norm_num) (by norm_num)
      exact heq ▸ p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hhalf
    exact p.isPrime.ne_top (p.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr h1)
  · have hbot_prime : (⊥ : Ideal (Localization.twistZeroSubring zmod2UnitGrading S)).IsPrime := by
      have hunit : ∀ s : S, IsUnit (s : ℚ × ℚ) := by
        rintro ⟨_, n, rfl⟩
        exact (IsUnit.of_mul_eq_one u (Prod.ext (by norm_num) (by norm_num))).pow n
      have hmk_zero : ∀ (a : ℚ × ℚ) (s : S), Localization.mk a s = 0 → a = 0 := by
        intro a s h0
        rw [← Localization.mk_zero (1 : S), Localization.mk_eq_mk_iff,
          Localization.r_iff_exists] at h0
        obtain ⟨c, hc⟩ := h0
        have hc' : (c : ℚ × ℚ) * a = 0 := by simpa using hc
        exact (hunit c).mul_right_eq_zero.mp hc'
      have hne10 : (1 : Localization.twistZeroSubring zmod2UnitGrading S) ≠ 0 := fun h ↦ by
        have hloc : Localization.mk (1 : ℚ × ℚ) (1 : S) = 0 := by
          simpa [Localization.mk_one] using congr_arg Subtype.val h
        exact one_ne_zero (hmk_zero 1 1 hloc)
      refine ⟨fun htop ↦ hne10 (Ideal.mem_bot.mp (htop ▸ Submodule.mem_top)), fun {z₁ z₂} hz ↦ ?_⟩
      obtain ⟨m₁, ⟨⟩, a₁, s₁, ha₁, hs₁, hz₁⟩ :=
        (Localization.mem_twistZeroSubring_iff zmod2UnitGrading S z₁).mp z₁.2
      obtain ⟨m₂, ⟨⟩, a₂, s₂, ha₂, hs₂, hz₂⟩ :=
        (Localization.mem_twistZeroSubring_iff zmod2UnitGrading S z₂).mp z₂.2
      have hproj0 : ∀ a : ℚ × ℚ, GradedRing.proj zmod2UnitGrading (0, ()) a =
          ((a.1 + a.2) / 2, (a.1 + a.2) / 2) := fun a ↦ by
        rw [GradedRing.proj_apply]
        change (zmod2UnitDecompose a (0, ()) : ℚ × ℚ) = _
        simp only [zmod2UnitDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DirectSum.add_apply,
          DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ (by decide : ((0 : ZMod 2), ()) ≠ (1, ())), add_zero]
      have hproj1 : ∀ a : ℚ × ℚ, GradedRing.proj zmod2UnitGrading (1, ()) a =
          ((a.1 - a.2) / 2, -(a.1 - a.2) / 2) := fun a ↦ by
        rw [GradedRing.proj_apply]
        change (zmod2UnitDecompose a (1, ()) : ℚ × ℚ) = _
        simp only [zmod2UnitDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DirectSum.add_apply,
          DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ (by decide : ((1 : ZMod 2), ()) ≠ (0, ())), zero_add]
      have ha_mem : ∀ {m : ZMod 2} {a : ℚ × ℚ},
          (∀ m' d', m' ≠ m → GradedRing.proj zmod2UnitGrading (m', d') a = 0) →
          a ∈ zmod2UnitGrading (m, ()) := fun {m a} ha ↦ by
        rcases zmod2_eq_zero_or_one m with rfl | rfl
        · have h1 := ha 1 () (by decide)
          rw [hproj1] at h1
          have heq : (a.1 - a.2) / 2 = 0 := congr_arg Prod.fst h1
          exact mem_zmod2UnitGrading_zero.mpr (by linarith)
        · have h0 := ha 0 () (by decide)
          rw [hproj0] at h0
          have heq : (a.1 + a.2) / 2 = 0 := congr_arg Prod.fst h0
          exact mem_zmod2UnitGrading_one.mpr (by linarith)
      have ha₁' := ha_mem ha₁
      have ha₂' := ha_mem ha₂
      have hmul0 : a₁ * a₂ = 0 := by
        apply hmk_zero (a₁ * a₂) (s₁ * s₂)
        rw [← Localization.mk_mul, ← hz₁, ← hz₂]
        exact congr_arg Subtype.val (Ideal.mem_bot.mp hz)
      have ha_zero_or : a₁ = 0 ∨ a₂ = 0 := by
        have h1 : a₁.1 * a₂.1 = 0 := congr_arg Prod.fst hmul0
        rcases mul_eq_zero.mp h1 with h | h
        · left
          rcases zmod2_eq_zero_or_one m₁ with rfl | rfl
          · rw [mem_zmod2UnitGrading_zero] at ha₁'; exact Prod.ext h (ha₁'.symm.trans h)
          · rw [mem_zmod2UnitGrading_one] at ha₁'
            exact Prod.ext h (by change a₁.2 = 0; linarith)
        · right
          rcases zmod2_eq_zero_or_one m₂ with rfl | rfl
          · rw [mem_zmod2UnitGrading_zero] at ha₂'; exact Prod.ext h (ha₂'.symm.trans h)
          · rw [mem_zmod2UnitGrading_one] at ha₂'
            exact Prod.ext h (by change a₂.2 = 0; linarith)
      rcases ha_zero_or with rfl | rfl
      · left; exact Ideal.mem_bot.mpr (Subtype.ext (hz₁.trans (Localization.mk_zero s₁)))
      · right; exact Ideal.mem_bot.mpr (Subtype.ext (hz₂.trans (Localization.mk_zero s₂)))
    exact ⟨⟨⊥, hbot_prime⟩⟩

end HomogeneousSpectrum
