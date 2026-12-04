module

public import PaperLib.Algebra.KTheory.DedekindHomologyStability
public import PaperLib.Algebra.KTheory.SuslinLinearStability
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Split Unimodular Frame Acyclicity and Soulé Stability Bounds over Dedekind Rings

Following H. Bass (*Publ. Math. IHÉS* **22** (1964), 5–60), L. N. Vaserstein (*Mat. Sb.* **79**
(1969), 405–424), W. van der Kallen (*Invent. Math.* **60** (1980), 269–295), and C. Soulé
(*J. Reine Angew. Math.* **517** (1999), 199–209, and **564** (2003), 235–236), this module
develops under standard Lean axioms (`0` megatheorems) the arithmetic localization, elementary
frame transitivity, simplicial acyclicity, and finite-rank stability threshold infrastructure for
general linear groups over Dedekind rings and $S_\ell$-integer rings of number fields:

1. **Arithmetic $S_\ell$-integer localizations and Chinese Remainder $\mathrm{SL}_N$ lifting**:
   identifies `(primesAboveSet F ℓ).integer F` as a localization of `𝓞 F` away from `(ℓ : 𝓞 F)`,
   establishing `IsDedekindDomain`, `Ring.HasStableRange 2`, `Ring.bassStableRank ≤ 2`, and
   surjective ideal-quotient lifting on `SpecialLinearGroup (Fin N)` ($N \ge 2$) across `𝓞 F` and
   `(primesAboveSet F ℓ).integer F`.
2. **Link fibration and transitive elementary action on split unimodular $k$-frames**:
   proves the exact terminal-basis link fibration for `UnimodularFrame`, constructs simultaneous
   lower-row elementary clearing shears as products of transvections, and proves by induction on $k$
   that `E_N(R)` acts transitively on `UnimodularFrame k N R` whenever `Ring.HasStableRange 2 R`
   and $k + 2 \le N$.
3. **Simplicial acyclicity of unimodular frame complexes**:
   establishes $\mathrm{GL}_N(R)$-equivariance of the simplicial boundary and augmentation on
   `UnimodularFrame`, unconditional surjectivity of augmentation ($N \ge 1$), exactness
   $\ker(\varepsilon) = \mathrm{range}(\partial_0)$ ($\tilde{H}_0(U_*(R^N)) = 0$) for all $N \ge 3$
   under `Ring.HasStableRange 2 R`, all-degree cycle annihilation upon one-step stabilization, and
   rank-$1$ sharpness over $\mathbb{Z}$.
4. **Van der Kallen $2k + 2$ stability, Soulé rank $N(i) = 4i + 2$, and polynomial Voronoï bounds**:
   relates `vdkIsoBound k = 2 * k + 2` and `souleRank i = 4 * i + 2` to `DedekindHomologyStability`,
   reduces stable homology receivers to rank `souleRank i`, and proves the explicit polynomial
   exponent absorption $(d \cdot (4i + 2))^B \le 5^B (d \cdot i)^B$ for $i \ge 2$.

Paired 1-to-1
(`\label{sec:scs-ufa-main}`).
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open PaperLib.Algebra.KTheory.HomologyStability (exists_elementary_mulVec_eq_lastBasisVec
  hasStableRange_two_of_isDedekindDomain glHomologyStabilize glHomologyStabilizeLe
  isIso_glHomologyStabilizeLe_of_step_isIso StableHomologyHom trivialGLRep
  dedekindStabilityBound stableDetHomologyMap)
open PaperLib.Algebra.KTheory.SuslinLinearStability (IsUnimodularFrame UnimodularFrame
  unimodularFrameBoundary unimodularChainStabilize unimodularConeHomotopy
  unimodularConeHomotopy_contract)
open PaperLib.NumberTheory.Iwasawa (primesAboveSet mem_primesAboveSet_iff finite_primesAboveSet)
open scoped BigOperators Matrix NumberField nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic

universe u

/-! ### 1. Arithmetic $S_\ell$-Integer Localizations and Dedekind Stable Rank $\le 2$ -/

section ArithmeticSIntegers

private theorem mem_sInteger_inv_pow {F : Type u} [Field F] [NumberField F] (ℓ k : ℕ) :
    (((algebraMap (𝓞 F) F (ℓ : 𝓞 F)) ^ k)⁻¹ : F) ∈ (primesAboveSet F ℓ).integer F := by
  intro v hv
  have hnot_mem : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hm ↦ hv (mem_primesAboveSet_iff.mpr hm)
  have hval1 : v.valuation F (algebraMap (𝓞 F) F (ℓ : 𝓞 F)) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F)).mpr hnot_mem
  rw [map_inv₀, map_pow, hval1, one_pow, inv_one]

private theorem exists_pow_mul_valuation_le_one {F : Type u} [Field F] [NumberField F] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) (z : (primesAboveSet F ℓ).integer F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ primesAboveSet F ℓ) :
    ∃ k : ℕ, ∀ m : ℕ, k ≤ m →
      v.valuation F ((algebraMap (𝓞 F) F (ℓ : 𝓞 F)) ^ m * z.1) ≤ 1 := by
  by_cases hz0 : z.1 = 0
  · refine ⟨0, fun m _ ↦ ?_⟩
    rw [hz0, mul_zero, Valuation.map_zero]
    exact zero_le
  · have hmem : (ℓ : 𝓞 F) ∈ v.asIdeal := mem_primesAboveSet_iff.mp hv
    have hℓF_ne : algebraMap (𝓞 F) F (ℓ : 𝓞 F) ≠ 0 := by
      simpa using hℓ
    have hvℓ_ne : v.valuation F (algebraMap (𝓞 F) F (ℓ : 𝓞 F)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hℓF_ne
    have hvz_ne : v.valuation F z.1 ≠ 0 := (Valuation.ne_zero_iff _).mpr hz0
    have hvℓ_lt : v.valuation F (algebraMap (𝓞 F) F (ℓ : 𝓞 F)) < 1 :=
      (v.valuation_lt_one_iff_mem (K := F) (ℓ : 𝓞 F)).mpr hmem
    have hlog_ℓ : WithZero.log (v.valuation F (algebraMap (𝓞 F) F (ℓ : 𝓞 F))) ≤ -1 := by
      have hlt0 : WithZero.log (v.valuation F (algebraMap (𝓞 F) F (ℓ : 𝓞 F))) < 0 := by
        rw [← WithZero.log_one]
        exact (WithZero.log_lt_log hvℓ_ne one_ne_zero).mpr hvℓ_lt
      omega
    let k : ℕ := (WithZero.log (v.valuation F z.1)).toNat
    refine ⟨k, fun m hm ↦ ?_⟩
    have hprod_ne : v.valuation F ((algebraMap (𝓞 F) F (ℓ : 𝓞 F)) ^ m * z.1) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (mul_ne_zero (pow_ne_zero m hℓF_ne) hz0)
    rw [← WithZero.log_le_log hprod_ne one_ne_zero, WithZero.log_one, Valuation.map_mul,
      map_pow, WithZero.log_mul (pow_ne_zero m hvℓ_ne) hvz_ne, WithZero.log_pow, nsmul_eq_mul]
    have hmul :
        (m : ℤ) * WithZero.log (v.valuation F (algebraMap (𝓞 F) F (ℓ : 𝓞 F))) ≤ -(m : ℤ) :=
      calc
        (m : ℤ) * WithZero.log (v.valuation F (algebraMap (𝓞 F) F (ℓ : 𝓞 F)))
          ≤ (m : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left hlog_ℓ (Nat.cast_nonneg m)
        _ = -(m : ℤ) := by ring
    have hz_le : WithZero.log (v.valuation F z.1) ≤ (k : ℤ) := Int.self_le_toNat _
    omega

/-- Localization structure identifying `(primesAboveSet F ℓ).integer F` with the localization of
`𝓞 F` at powers of `(ℓ : 𝓞 F)` whenever `ℓ ≠ 0` (`\label{thm:scs-ufa-sinteger-loc}`). -/
theorem isLocalization_sInteger_primesAbove (F : Type u) [Field F] [NumberField F] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) :
    IsLocalization (Submonoid.powers (ℓ : 𝓞 F)) ((primesAboveSet F ℓ).integer F) where
  map_units y := by
    obtain ⟨k, hk⟩ := y.2
    let invVal : (primesAboveSet F ℓ).integer F :=
      ⟨((algebraMap (𝓞 F) F (ℓ : 𝓞 F)) ^ k)⁻¹, mem_sInteger_inv_pow ℓ k⟩
    have hℓF_ne : (algebraMap (𝓞 F) F (ℓ : 𝓞 F)) ^ k ≠ 0 :=
      pow_ne_zero k (by simpa using hℓ)
    have hcoe : ((algebraMap (𝓞 F) ((primesAboveSet F ℓ).integer F) y.1) : F) =
        (algebraMap (𝓞 F) F (ℓ : 𝓞 F)) ^ k := by
      rw [← hk, map_pow]
      rfl
    have hmul_r : ((algebraMap (𝓞 F) ((primesAboveSet F ℓ).integer F) y.1) : F) * invVal.1 = 1 := by
      rw [hcoe]
      exact mul_inv_cancel₀ hℓF_ne
    have hmul_l : invVal.1 * ((algebraMap (𝓞 F) ((primesAboveSet F ℓ).integer F) y.1) : F) = 1 := by
      rw [hcoe]
      exact inv_mul_cancel₀ hℓF_ne
    exact ⟨⟨algebraMap (𝓞 F) _ y.1, invVal, Subtype.ext hmul_r, Subtype.ext hmul_l⟩, rfl⟩
  surj z := by
    classical
    let Sfin := (finite_primesAboveSet F hℓ).toFinset
    choose kFn hkFn using fun v : Sfin ↦
      exists_pow_mul_valuation_le_one hℓ z v.1 ((Set.Finite.mem_toFinset _).mp v.2)
    let K : ℕ := Finset.univ.sup kFn
    have hall : ∀ v : HeightOneSpectrum (𝓞 F),
        v.valuation F ((algebraMap (𝓞 F) F (ℓ : 𝓞 F)) ^ K * z.1) ≤ 1 := by
      intro v
      by_cases hv : v ∈ primesAboveSet F ℓ
      · let vS : Sfin := ⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩
        exact hkFn vS K (Finset.le_sup (Finset.mem_univ vS))
      · rw [Valuation.map_mul, map_pow]
        have h1 : v.valuation F (algebraMap (𝓞 F) F (ℓ : 𝓞 F)) = 1 :=
          (v.valuation_eq_one_iff_notMem (K := F)).mpr (fun hm ↦ hv (mem_primesAboveSet_iff.mpr hm))
        rw [h1, one_pow, one_mul]
        exact z.2 v hv
    obtain ⟨x, hx⟩ := mem_integers_of_valuation_le_one F _ hall
    refine ⟨⟨x, ⟨(ℓ : 𝓞 F) ^ K, ⟨K, rfl⟩⟩⟩, Subtype.ext ?_⟩
    change z.1 * algebraMap (𝓞 F) F ((ℓ : 𝓞 F) ^ K) = algebraMap (𝓞 F) F x
    rw [map_pow, mul_comm, hx]
  exists_of_eq {x y} hxy := by
    have hF : algebraMap (𝓞 F) F x = algebraMap (𝓞 F) F y :=
      congrArg (Subtype.val : (primesAboveSet F ℓ).integer F → F) hxy
    exact ⟨1, by rw [IsFractionRing.injective (𝓞 F) F hF]⟩

/-- Canonical `𝓞 F`-algebra isomorphism between `Localization.Away (ℓ : 𝓞 F)` and
`(primesAboveSet F ℓ).integer F` (`\label{def:scs-ufa-away-equiv}`). -/
def awayIntegerEquiv (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Localization.Away (ℓ : 𝓞 F) ≃ₐ[𝓞 F] (primesAboveSet F ℓ).integer F :=
  let _ := isLocalization_sInteger_primesAbove F hℓ
  IsLocalization.algEquiv (Submonoid.powers (ℓ : 𝓞 F))
    (Localization.Away (ℓ : 𝓞 F)) ((primesAboveSet F ℓ).integer F)

/-- `awayIntegerEquiv` commutes with `algebraMap` on elements of `𝓞 F`
(`\label{def:scs-ufa-away-equiv}`). -/
@[scoped simp]
theorem awayIntegerEquiv_algebraMap (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (r : 𝓞 F) :
    awayIntegerEquiv F hℓ (algebraMap (𝓞 F) (Localization.Away (ℓ : 𝓞 F)) r) =
      algebraMap (𝓞 F) ((primesAboveSet F ℓ).integer F) r :=
  (awayIntegerEquiv F hℓ).commutes r

/-- Dedekind domain, Bass stable range `2`, and `bassStableRank ≤ 2` properties of the
$S_\ell$-integer ring `(primesAboveSet F ℓ).integer F` (`\label{thm:scs-ufa-sinteger-loc}`). -/
theorem isDedekindDomain_and_stableRange_sInteger (F : Type u) [Field F] [NumberField F] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) :
    IsDedekindDomain ((primesAboveSet F ℓ).integer F) ∧
      Ring.HasStableRange 2 ((primesAboveSet F ℓ).integer F) ∧
      Ring.bassStableRank ((primesAboveSet F ℓ).integer F) ≤ 2 := by
  let _ : IsLocalization (Submonoid.powers (ℓ : 𝓞 F)) ((primesAboveSet F ℓ).integer F) :=
    isLocalization_sInteger_primesAbove F hℓ
  have hle : Submonoid.powers (ℓ : 𝓞 F) ≤ (𝓞 F)⁰ := by
    rintro _ ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hℓ)) k
  have hded : IsDedekindDomain ((primesAboveSet F ℓ).integer F) :=
    IsLocalization.isDedekindDomain (𝓞 F) hle ((primesAboveSet F ℓ).integer F)
  have hsr : Ring.HasStableRange 2 ((primesAboveSet F ℓ).integer F) :=
    hasStableRange_two_of_isDedekindDomain ((primesAboveSet F ℓ).integer F)
  exact ⟨hded, hsr, Ring.bassStableRank_le_two_iff.mpr hsr⟩

/-- Chinese Remainder / ideal-quotient $\mathrm{SL}_N$-lifting ($N \ge 2$) over `𝓞 F` and
`(primesAboveSet F ℓ).integer F` (`\label{thm:scs-ufa-sinteger-loc}`). -/
theorem surjective_sl_quotient_numberField (F : Type u) [Field F] [NumberField F] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) {N : ℕ} (hN : 2 ≤ N) (I : Ideal (𝓞 F))
    (J : Ideal ((primesAboveSet F ℓ).integer F)) :
    Function.Surjective (SpecialLinearGroup.map (n := Fin N) (Ideal.Quotient.mk I)) ∧
      Function.Surjective (SpecialLinearGroup.map (n := Fin N) (Ideal.Quotient.mk J)) := by
  have _ : Ring.HasStableRange 2 (𝓞 F) := hasStableRange_two_of_isDedekindDomain (𝓞 F)
  have _ : Ring.HasStableRange 2 ((primesAboveSet F ℓ).integer F) :=
    (isDedekindDomain_and_stableRange_sInteger F hℓ).2.1
  exact ⟨SpecialLinearGroup.map_surjective_of_hasStableRange_two Ideal.Quotient.mk_surjective hN,
    SpecialLinearGroup.map_surjective_of_hasStableRange_two Ideal.Quotient.mk_surjective hN⟩

end ArithmeticSIntegers

/-! ### 2. Link Fibration and Transitive Elementary Action on Split Unimodular $k$-Frames -/

section UnimodularFrameTransitivity

/-- Standard coordinate split `k`-frame `(e₀, …, e_{k-1})` in `UnimodularFrame k N R` (`k ≤ N`)
(`\label{def:scs-ufa-lower-shear}`). -/
@[expose]
def stdFrame (k N : ℕ) (R : Type*) [CommRing R] (hkn : k ≤ N) : UnimodularFrame k N R :=
  ⟨fun a ↦ Pi.single (Fin.castLE hkn a) 1, ⟨fun a ↦ Pi.single (Fin.castLE hkn a) 1, fun a b ↦ by
    rw [Finset.sum_eq_single (Fin.castLE hkn a)
      (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, (Fin.castLE_injective hkn).ne hab]⟩⟩

/-- Columnwise left action of `GL (Fin N) R` on `UnimodularFrame k N R`
(`\label{def:scs-ufa-lower-shear}`). -/
@[expose]
def frameAct {k N : ℕ} {R : Type*} [CommRing R] (g : GL (Fin N) R) (u : UnimodularFrame k N R) :
    UnimodularFrame k N R :=
  ⟨fun a ↦ g.val *ᵥ u.1 a, by
    obtain ⟨w, hw⟩ := u.2
    refine ⟨fun a ↦ (g⁻¹).val.transpose *ᵥ w a, fun a b ↦ ?_⟩
    change dotProduct ((g⁻¹).val.transpose *ᵥ w a) (g.val *ᵥ u.1 b) = _
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Units.inv_mul, Matrix.vecMul_one]
    exact hw a b⟩

/-- Pointwise evaluation of `frameAct` (`\label{def:scs-ufa-lower-shear}`). -/
@[scoped simp]
theorem val_frameAct {k N : ℕ} {R : Type*} [CommRing R] (g : GL (Fin N) R)
    (u : UnimodularFrame k N R) (a : Fin k) :
    (frameAct g u).1 a = g.val *ᵥ u.1 a := rfl

private theorem frameAct_one {k N : ℕ} {R : Type*} [CommRing R] (u : UnimodularFrame k N R) :
    frameAct 1 u = u :=
  Subtype.ext (funext fun a ↦ Matrix.one_mulVec (u.1 a))

private theorem frameAct_mul {k N : ℕ} {R : Type*} [CommRing R] (g h : GL (Fin N) R)
    (u : UnimodularFrame k N R) : frameAct (g * h) u = frameAct g (frameAct h u) :=
  Subtype.ext (funext fun a ↦ (Matrix.mulVec_mulVec (u.1 a) g.val h.val).symm)

private theorem lowerRowVecMulVec_apply {M : ℕ} {R : Type*} [CommRing R] (c : Fin M → R)
    (i j : Fin (M + 1)) :
    Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) c) i j =
      if i = Fin.last M then Fin.lastCases (0 : R) c j else 0 := by
  rw [Matrix.vecMulVec_apply]
  by_cases hi : i = Fin.last M
  · subst hi
    simp
  · simp [hi]

private theorem lowerRowVecMulVec_mul {M : ℕ} {R : Type*} [CommRing R] (u v : Fin M → R) :
    Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) u) *
      Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) v) = 0 :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [lowerRowVecMulVec_apply, lowerRowVecMulVec_apply]
    refine Fin.lastCases ?_ (fun m' ↦ ?_) m
    · simp
    · simp [Fin.castSucc_ne_last]

private theorem lowerRowVecMulVec_add {M : ℕ} {R : Type*} [CommRing R] (u v : Fin M → R) :
    Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) u) +
      Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) v) =
      Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) (u + v)) :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.add_apply, lowerRowVecMulVec_apply]
    by_cases hi : i = Fin.last M
    · subst hi
      exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
    · simp [hi]

private theorem one_add_lowerRowVecMulVec_mul {M : ℕ} {R : Type*} [CommRing R] (u v : Fin M → R) :
    (1 + Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) u)) *
      (1 + Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) v)) =
      1 + Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) (u + v)) := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, lowerRowVecMulVec_mul, add_zero,
    add_assoc, lowerRowVecMulVec_add, add_comm v u]

/-- Lower-row elementary shear `L_M(c) ∈ GL_{M+1}(R)` adding `∑ j, c j * x j` to the terminal
coordinate while fixing the first `M` coordinates (`\label{def:scs-ufa-lower-shear}`). -/
def lowerRowShear {M : ℕ} {R : Type*} [CommRing R] (c : Fin M → R) : GL (Fin (M + 1)) R where
  val := 1 + Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) c)
  inv := 1 + Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) (-c))
  val_inv := (one_add_lowerRowVecMulVec_mul c (-c)).trans (by
    rw [add_neg_cancel]
    ext i j
    simp only [Matrix.add_apply, lowerRowVecMulVec_apply]
    by_cases hi : i = Fin.last M
    · subst hi
      refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
    · simp [hi])
  inv_val := (one_add_lowerRowVecMulVec_mul (-c) c).trans (by
    rw [neg_add_cancel]
    ext i j
    simp only [Matrix.add_apply, lowerRowVecMulVec_apply]
    by_cases hi : i = Fin.last M
    · subst hi
      refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
    · simp [hi])

private theorem lowerRowShear_add {M : ℕ} {R : Type*} [CommRing R] (u v : Fin M → R) :
    lowerRowShear (u + v) = lowerRowShear u * lowerRowShear v :=
  Units.ext (one_add_lowerRowVecMulVec_mul u v).symm

private theorem lowerRowShear_single_eq_transvection {M : ℕ} {R : Type*} [CommRing R] (j : Fin M)
    (r : R) :
    lowerRowShear (Pi.single j r) = TauCeti.transvectionUnit (Fin.castSucc_ne_last j).symm r := by
  refine Units.ext (Matrix.ext fun a b ↦ ?_)
  change ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) R) +
    Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) (Pi.single j r))) a b =
    (TauCeti.transvectionUnit (Fin.castSucc_ne_last j).symm r).val a b
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
  simp only [Matrix.add_apply, lowerRowVecMulVec_apply, add_right_inj]
  by_cases ha : a = Fin.last M
  · subst ha
    refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · simp
    · by_cases hbj : b' = j
      · subst hbj
        simp
      · have hne : j.castSucc ≠ b'.castSucc := (Fin.castSucc_injective M).ne (Ne.symm hbj)
        simp [Pi.single_eq_of_ne hbj, hne]
  · simp [ha, Ne.symm ha]

/-- Every `lowerRowShear c` belongs to `TauCeti.elementarySubgroup (Fin (M + 1)) R`
(`\label{def:scs-ufa-lower-shear}`). -/
theorem lowerRowShear_mem_elementary {M : ℕ} {R : Type*} [CommRing R] (c : Fin M → R) :
    lowerRowShear c ∈ TauCeti.elementarySubgroup (Fin (M + 1)) R := by
  have hsum : c = ∑ j : Fin M, Pi.single j (c j) := funext fun i ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single i
      (fun j _ hji ↦ Pi.single_eq_of_ne (Ne.symm hji) _)
      (fun h ↦ False.elim (h (Finset.mem_univ i))), Pi.single_eq_same]
  rw [hsum]
  have hind : ∀ s : Finset (Fin M),
      lowerRowShear (∑ j ∈ s, Pi.single j (c j)) ∈
        TauCeti.elementarySubgroup (Fin (M + 1)) R := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : lowerRowShear (0 : Fin M → R) = 1 := Units.ext (Matrix.ext fun i j ↦ by
        change ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) R) +
          Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R))
            (Fin.lastCases (0 : R) (0 : Fin M → R))) i j =
          (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) R) i j
        simp only [Matrix.add_apply, lowerRowVecMulVec_apply]
        by_cases hi : i = Fin.last M
        · subst hi
          refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
        · simp [hi])
      simp [h0]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, lowerRowShear_add, lowerRowShear_single_eq_transvection]
      exact mul_mem (TauCeti.transvectionUnit_mem_elementarySubgroup _ _) ih
  exact hind Finset.univ

private theorem mulVec_lowerRowShear_castSucc {M : ℕ} {R : Type*} [CommRing R] (c : Fin M → R)
    (x : Fin (M + 1) → R) (j : Fin M) :
    ((lowerRowShear c).val *ᵥ x) j.castSucc = x j.castSucc := by
  change (((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) R) +
    Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) c)) *ᵥ x) j.castSucc =
    x j.castSucc
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct]
  have h0 : (∑ m : Fin (M + 1),
      Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) c)
        j.castSucc m * x m) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [lowerRowVecMulVec_apply, Fin.castSucc_ne_last]
  rw [h0, add_zero]

private theorem mulVec_lowerRowShear_last {M : ℕ} {R : Type*} [CommRing R] (c : Fin M → R)
    (x : Fin (M + 1) → R) :
    ((lowerRowShear c).val *ᵥ x) (Fin.last M) =
      (∑ i : Fin M, c i * x i.castSucc) + x (Fin.last M) := by
  change (((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) R) +
    Matrix.vecMulVec (Pi.single (Fin.last M) (1 : R)) (Fin.lastCases (0 : R) c)) *ᵥ x)
      (Fin.last M) = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_castSucc]
  simp [lowerRowVecMulVec_apply, add_comm]

/-- `lowerRowShear c` fixes the terminal standard basis vector `Pi.single (Fin.last M) 1`
(`\label{def:scs-ufa-lower-shear}`). -/
@[scoped simp]
theorem mulVec_lowerRowShear_lastSingle {M : ℕ} {R : Type*} [CommRing R] (c : Fin M → R) :
    (lowerRowShear c : Matrix (Fin (M + 1)) (Fin (M + 1)) R) *ᵥ
      (Pi.single (Fin.last M) (1 : R) : Fin (M + 1) → R) = Pi.single (Fin.last M) 1 := by
  ext m
  refine Fin.lastCases ?_ (fun j ↦ ?_) m
  · rw [mulVec_lowerRowShear_last]
    have h0 : (∑ i : Fin M,
        c i * (Pi.single (Fin.last M) (1 : R) : Fin (M + 1) → R) i.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [h0, zero_add]
  · rw [mulVec_lowerRowShear_castSucc]

/-- **Exact Link Fibration Theorem** (`\label{thm:scs-ufa-link-fibration}`): prepending
`Pi.single (Fin.last M) 1` to `v : Fin k → Fin (M + 1) → R` forms a split `(k + 1)`-frame in
`R^{M+1}` iff `fun a j ↦ v a j.castSucc` forms a split `k`-frame in `R^M`. -/
theorem isUnimodularFrame_cons_last_iff {k M : ℕ} {R : Type*} [CommRing R]
    (v : Fin k → Fin (M + 1) → R) :
    IsUnimodularFrame (Fin.cons (Pi.single (Fin.last M) 1) v) ↔
      IsUnimodularFrame (fun a (j : Fin M) ↦ v a j.castSucc) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w', hw'⟩ ↦ ?_⟩
  · refine ⟨fun a j ↦ w a.succ j.castSucc, fun a b ↦ ?_⟩
    have ha0 : w a.succ (Fin.last M) = 0 := by
      have h0 := hw a.succ 0
      simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.cons_zero] at h0
      rw [Finset.sum_eq_single (Fin.last M)
        (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))] at h0
      simpa using h0
    have hab := hw a.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj] at hab
    rw [Fin.sum_univ_castSucc, ha0, zero_mul, add_zero] at hab
    exact hab
  · let w₀ : Fin (M + 1) → R :=
      Fin.snoc (fun j : Fin M ↦ -∑ c : Fin k, v c (Fin.last M) * w' c j) 1
    let ws : Fin k → Fin (M + 1) → R := fun a ↦ Fin.snoc (w' a) 0
    refine ⟨Fin.cons w₀ ws, fun a b ↦ ?_⟩
    refine Fin.cases (Fin.cases ?_ fun b' ↦ ?_) (fun a' ↦ Fin.cases ?_ fun b' ↦ ?_) a b
    · rw [Fin.sum_univ_castSucc]
      simp [w₀, Fin.castSucc_ne_last]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero b').symm, ↓reduceIte, w₀,
        Fin.snoc_castSucc, Fin.snoc_last, one_mul]
      have hsum : (∑ j : Fin M, (-∑ c : Fin k, v c (Fin.last M) * w' c j) * v b' j.castSucc) =
          -v b' (Fin.last M) := by
        have h1 : (∑ j : Fin M, (-∑ c : Fin k, v c (Fin.last M) * w' c j) * v b' j.castSucc) =
            -∑ c : Fin k, v c (Fin.last M) * (∑ j : Fin M, w' c j * v b' j.castSucc) := by
          simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        rw [h1]
        have h2 : (∑ c : Fin k, v c (Fin.last M) * (∑ j : Fin M, w' c j * v b' j.castSucc)) =
            v b' (Fin.last M) := by
          have h3 : ∀ c : Fin k, v c (Fin.last M) * (∑ j : Fin M, w' c j * v b' j.castSucc) =
              if c = b' then v b' (Fin.last M) else 0 := fun c ↦ by
            rw [hw' c b']
            by_cases hcb : c = b' <;> simp [hcb]
          simp [h3]
        rw [h2]
      rw [hsum, neg_add_cancel]
    · rw [Fin.sum_univ_castSucc]
      simp [ws, Fin.castSucc_ne_last, Fin.succ_ne_zero]
    · rw [Fin.sum_univ_castSucc]
      simpa [ws, Fin.succ_inj] using hw' a' b'

/-- Analogous terminal-slot link characterization for `Fin.snoc v (Pi.single (Fin.last M) 1)`
(`\label{thm:scs-ufa-link-fibration}`). -/
theorem isUnimodularFrame_snoc_last_iff {k M : ℕ} {R : Type*} [CommRing R]
    (v : Fin k → Fin (M + 1) → R) :
    IsUnimodularFrame (Fin.snoc v (Pi.single (Fin.last M) 1)) ↔
      IsUnimodularFrame (fun a (j : Fin M) ↦ v a j.castSucc) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w', hw'⟩ ↦ ?_⟩
  · refine ⟨fun a j ↦ w a.castSucc j.castSucc, fun a b ↦ ?_⟩
    have ha0 : w a.castSucc (Fin.last M) = 0 := by
      have h0 := hw a.castSucc (Fin.last k)
      simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.snoc_last] at h0
      rw [Finset.sum_eq_single (Fin.last M)
        (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))] at h0
      simpa using h0
    have hab := hw a.castSucc b.castSucc
    simp only [Fin.snoc_castSucc, (Fin.castSucc_injective k).eq_iff] at hab
    rw [Fin.sum_univ_castSucc, ha0, zero_mul, add_zero] at hab
    exact hab
  · let wl : Fin (M + 1) → R :=
      Fin.snoc (fun j : Fin M ↦ -∑ c : Fin k, v c (Fin.last M) * w' c j) 1
    let ws : Fin k → Fin (M + 1) → R := fun a ↦ Fin.snoc (w' a) 0
    refine ⟨Fin.snoc ws wl, fun a b ↦ ?_⟩
    refine Fin.lastCases (Fin.lastCases ?_ fun b' ↦ ?_) (fun a' ↦ Fin.lastCases ?_ fun b' ↦ ?_) a b
    · rw [Fin.sum_univ_castSucc]
      simp [wl, Fin.castSucc_ne_last]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last b').symm, ↓reduceIte, wl,
        one_mul]
      have hsum : (∑ j : Fin M, (-∑ c : Fin k, v c (Fin.last M) * w' c j) * v b' j.castSucc) =
          -v b' (Fin.last M) := by
        have h1 : (∑ j : Fin M, (-∑ c : Fin k, v c (Fin.last M) * w' c j) * v b' j.castSucc) =
            -∑ c : Fin k, v c (Fin.last M) * (∑ j : Fin M, w' c j * v b' j.castSucc) := by
          simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        rw [h1]
        have h2 : (∑ c : Fin k, v c (Fin.last M) * (∑ j : Fin M, w' c j * v b' j.castSucc)) =
            v b' (Fin.last M) := by
          have h3 : ∀ c : Fin k, v c (Fin.last M) * (∑ j : Fin M, w' c j * v b' j.castSucc) =
              if c = b' then v b' (Fin.last M) else 0 := fun c ↦ by
            rw [hw' c b']
            by_cases hcb : c = b' <;> simp [hcb]
          simp [h3]
        rw [h2]
      rw [hsum, neg_add_cancel]
    · rw [Fin.sum_univ_castSucc]
      simp [ws, Fin.castSucc_ne_last]
    · rw [Fin.sum_univ_castSucc]
      simpa [ws, (Fin.castSucc_injective k).eq_iff] using hw' a' b'

private theorem mulVec_weyl_last_to_coord {M : ℕ} {R : Type*} [Ring R] (i : Fin (M + 1))
    (hil : i ≠ Fin.last M) :
    ((TauCeti.transvectionWeylElement hil : GL (Fin (M + 1)) R) :
      Matrix (Fin (M + 1)) (Fin (M + 1)) R) *ᵥ Pi.single (Fin.last M) 1 = Pi.single i 1 := by
  rw [TauCeti.transvectionWeylElement_def, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  have h1 : ((TauCeti.transvectionUnit hil (1 : R) : GL (Fin (M + 1)) R) :
      Matrix (Fin (M + 1)) (Fin (M + 1)) R) *ᵥ Pi.single (Fin.last M) 1 =
      Pi.single (Fin.last M) 1 + Pi.single i 1 := by
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec]
    congr 1
    ext m
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last M)
      (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    by_cases hmi : m = i
    · subst hmi
      simp
    · simp [Ne.symm hmi]
  have h2 : ((TauCeti.transvectionUnit hil.symm (-1 : R) : GL (Fin (M + 1)) R) :
      Matrix (Fin (M + 1)) (Fin (M + 1)) R) *ᵥ (Pi.single (Fin.last M) 1 + Pi.single i 1) =
      Pi.single i 1 := by
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec]
    ext m
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single i
      (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    by_cases hml : m = Fin.last M
    · subst hml
      simp [hil.symm]
    · simp [Ne.symm hml]
  rw [h1, h2, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec]
  ext m
  rw [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last M)
    (fun b _ hb ↦ by simp [hb.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [Pi.single_eq_of_ne hil.symm]

private theorem mulVec_weyl_other {M : ℕ} {R : Type*} [Ring R] {i j : Fin (M + 1)}
    (hil : i ≠ Fin.last M) (hji : j ≠ i) (hjl : j ≠ Fin.last M) :
    ((TauCeti.transvectionWeylElement hil : GL (Fin (M + 1)) R) :
      Matrix (Fin (M + 1)) (Fin (M + 1)) R) *ᵥ Pi.single j (1 : R) = Pi.single j 1 := by
  have htr : ∀ {a b : Fin (M + 1)} (hab : a ≠ b) (c : R), j ≠ b →
      ((TauCeti.transvectionUnit hab c : GL (Fin (M + 1)) R) :
        Matrix (Fin (M + 1)) (Fin (M + 1)) R) *ᵥ Pi.single j (1 : R) = Pi.single j 1 :=
    fun hab c hjb ↦ by
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec]
      ext m
      rw [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j
        (fun x _ hxj ↦ by simp [Pi.single_eq_of_ne hxj])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [hjb.symm]
  rw [TauCeti.transvectionWeylElement_def, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, htr hil 1 hjl, htr hil.symm (-1) hji, htr hil 1 hjl]

/-- **Bass–Vaserstein–van der Kallen Transitive Elementary Frame Theorem**
(`\label{thm:scs-ufa-elementary-transitive}`): over any commutative ring `R` with
`Ring.HasStableRange 2 R` and any `k, N : ℕ` with `k + 2 ≤ N`, the elementary subgroup
`TauCeti.elementarySubgroup (Fin N) R` acts transitively on `UnimodularFrame k N R`. -/
theorem exists_elementary_act_eq_stdFrame {R : Type*} [CommRing R] [Ring.HasStableRange 2 R]
    {k N : ℕ} (hN : k + 2 ≤ N) (u : UnimodularFrame k N R) :
    ∃ e ∈ TauCeti.elementarySubgroup (Fin N) R,
      frameAct e u = stdFrame k N R (by omega) := by
  induction k generalizing N with
  | zero =>
    exact ⟨1, one_mem _, Subtype.ext (funext fun a ↦ Fin.elim0 a)⟩
  | succ k ih =>
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
    have hM : k + 2 ≤ M := by omega
    have hM2 : 2 ≤ M := by omega
    have hv_last : Module.IsUnimodular R (u.1 (Fin.last k)) := by
      obtain ⟨w, hw⟩ := u.2
      exact Matrix.isRightUnimodularRow_iff_isUnimodular.mp
        (Matrix.isRightUnimodularRow_iff.mpr ⟨w (Fin.last k), by
          simpa [dotProduct, mul_comm] using hw (Fin.last k) (Fin.last k)⟩)
    obtain ⟨e₁, he₁, he₁_eq⟩ := exists_elementary_mulVec_eq_lastBasisVec hM2 hv_last
    let u₁ : UnimodularFrame (k + 1) (M + 1) R := frameAct e₁ u
    have hu₁_last : u₁.1 (Fin.last k) = Pi.single (Fin.last M) 1 := he₁_eq
    obtain ⟨w₁, hw₁⟩ := u₁.2
    have hw₁_ll : w₁ (Fin.last k) (Fin.last M) = 1 := by
      have h1 := hw₁ (Fin.last k) (Fin.last k)
      simp only [↓reduceIte, hu₁_last] at h1
      rw [Finset.sum_eq_single (Fin.last M)
        (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))] at h1
      simpa using h1
    let c : Fin M → R := fun j ↦ w₁ (Fin.last k) j.castSucc
    let e₂ : GL (Fin (M + 1)) R := lowerRowShear c
    have he₂ : e₂ ∈ TauCeti.elementarySubgroup (Fin (M + 1)) R := lowerRowShear_mem_elementary c
    let u₂ : UnimodularFrame (k + 1) (M + 1) R := frameAct e₂ u₁
    have hu₂_last : u₂.1 (Fin.last k) = Pi.single (Fin.last M) 1 := by
      rw [val_frameAct, hu₁_last]
      exact mulVec_lowerRowShear_lastSingle c
    have hu₂_clear : ∀ a : Fin k, u₂.1 a.castSucc (Fin.last M) = 0 := fun a ↦ by
      rw [val_frameAct, mulVec_lowerRowShear_last]
      have h0 := hw₁ (Fin.last k) a.castSucc
      simp only [(Fin.castSucc_ne_last a).symm, ↓reduceIte] at h0
      rw [Fin.sum_univ_castSucc, hw₁_ll, one_mul] at h0
      exact h0
    have hsnoc_eq :
        Fin.snoc (fun a : Fin k ↦ u₂.1 a.castSucc) (Pi.single (Fin.last M) 1) = u₂.1 :=
      funext (Fin.lastCases (by simp [hu₂_last]) fun _ ↦ by simp)
    have htop_frame :
        IsUnimodularFrame (fun (a : Fin k) (j : Fin M) ↦ u₂.1 a.castSucc j.castSucc) :=
      (isUnimodularFrame_snoc_last_iff (fun a : Fin k ↦ u₂.1 a.castSucc)).mp
        (hsnoc_eq.symm ▸ u₂.2)
    obtain ⟨e₃, he₃, he₃_eq⟩ := ih hM ⟨fun a j ↦ u₂.1 a.castSucc j.castSucc, htop_frame⟩
    let e₃' : GL (Fin (M + 1)) R := TauCeti.stabilizeGL R (Nat.le_succ M) e₃
    have he₃' : e₃' ∈ TauCeti.elementarySubgroup (Fin (M + 1)) R :=
      TauCeti.map_stabilizeGL_elementarySubgroup_le (Nat.le_succ M) ⟨e₃, he₃, rfl⟩
    let u₃ : UnimodularFrame (k + 1) (M + 1) R := frameAct e₃' u₂
    have hu₃_last : u₃.1 (Fin.last k) = Pi.single (Fin.last M) 1 := by
      rw [val_frameAct, hu₂_last]
      ext m
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last M)
        (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      change (TauCeti.stabilizeGL R (Nat.le_succ M) e₃ : Matrix _ _ R) m (Fin.last M) *
          (Pi.single (Fin.last M) (1 : R) : Fin (M + 1) → R) (Fin.last M) =
        (Pi.single (Fin.last M) (1 : R) : Fin (M + 1) → R) m
      rw [TauCeti.coe_stabilizeGL_apply]
      simp [Matrix.one_apply, Pi.single_apply]
    have hu₃_cast : ∀ a : Fin k, u₃.1 a.castSucc =
        Pi.single (Fin.castLE (by omega) a.castSucc) (1 : R) := fun a ↦ by
      have ha_top :
          e₃.val *ᵥ (fun j : Fin M ↦ u₂.1 a.castSucc j.castSucc) =
            Pi.single (Fin.castLE (by omega) a) (1 : R) :=
        congrFun (congrArg Subtype.val he₃_eq) a
      ext m
      refine Fin.lastCases ?_ (fun j ↦ ?_) m
      · rw [val_frameAct, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hu₂_clear a, mul_zero,
          add_zero]
        have hrow0 : ∀ i : Fin M, e₃'.val (Fin.last M) i.castSucc = 0 := fun i ↦ by
          change (TauCeti.stabilizeGL R (Nat.le_succ M) e₃ : Matrix _ _ R)
            (Fin.last M) i.castSucc = 0
          rw [TauCeti.coe_stabilizeGL_apply]
          simp [(Fin.castSucc_ne_last i).symm]
        have hne : Fin.last M ≠ Fin.castLE (by omega) a.castSucc :=
          Fin.ne_of_val_ne (by
            simp only [Fin.val_last, Fin.val_castLE, Fin.val_castSucc]
            have := a.isLt
            omega)
        rw [Finset.sum_eq_zero fun i _ ↦ by rw [hrow0 i, zero_mul],
          Pi.single_eq_of_ne hne]
      · rw [val_frameAct, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hu₂_clear a, mul_zero,
          add_zero]
        have hblk : ∀ i : Fin M, e₃'.val j.castSucc i.castSucc =
            e₃.val j i := fun i ↦ by
          change (TauCeti.stabilizeGL R (Nat.le_succ M) e₃ : Matrix _ _ R)
            j.castSucc i.castSucc = _
          rw [TauCeti.coe_stabilizeGL_apply]
          simp [j.isLt, i.isLt]
        have hlhs : (∑ i : Fin M, e₃'.val j.castSucc i.castSucc *
            u₂.1 a.castSucc i.castSucc) =
            (e₃.val *ᵥ (fun i : Fin M ↦ u₂.1 a.castSucc i.castSucc)) j := by
          simp [hblk, Matrix.mulVec, dotProduct]
        rw [hlhs, ha_top]
        have hinj : (j = Fin.castLE (by omega) a) ↔
            (j.castSucc = Fin.castLE (by omega) a.castSucc) := by
          simp [Fin.ext_iff]
        by_cases hja : j = Fin.castLE (by omega) a
        · subst hja
          rw [Pi.single_eq_same, ← hinj.mp rfl, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne (mt hinj.mpr hja)]
    let idxK : Fin (M + 1) := Fin.castLE (by omega) (Fin.last k)
    have hil : idxK ≠ Fin.last M :=
      Fin.ne_of_val_ne (by simp only [idxK, Fin.val_castLE, Fin.val_last]; omega)
    let e₄ : GL (Fin (M + 1)) R := TauCeti.transvectionWeylElement hil
    have he₄ : e₄ ∈ TauCeti.elementarySubgroup (Fin (M + 1)) R :=
      TauCeti.transvectionWeylElement_mem_elementarySubgroup hil
    refine ⟨e₄ * (e₃' * (e₂ * e₁)), mul_mem he₄ (mul_mem he₃' (mul_mem he₂ he₁)), ?_⟩
    rw [frameAct_mul, frameAct_mul, frameAct_mul]
    change frameAct e₄ u₃ = stdFrame (k + 1) (M + 1) R (by omega)
    refine Subtype.ext (funext (Fin.lastCases ?_ fun a ↦ ?_))
    · change e₄.val *ᵥ u₃.1 (Fin.last k) = Pi.single idxK 1
      rw [hu₃_last]
      exact mulVec_weyl_last_to_coord idxK hil
    · change e₄.val *ᵥ u₃.1 a.castSucc =
        Pi.single (Fin.castLE (by omega : k + 1 ≤ M + 1) a.castSucc) 1
      rw [hu₃_cast a]
      exact mulVec_weyl_other hil
        (Fin.ne_of_val_ne (by
          simp only [Fin.val_castLE, Fin.val_castSucc, idxK, Fin.val_last]
          exact ne_of_lt a.isLt))
        (Fin.ne_of_val_ne (by
          simp only [Fin.val_castLE, Fin.val_castSucc, Fin.val_last]
          have := a.isLt
          omega))

/-- Every two split `k`-frames in `R^N` (`k + 2 ≤ N`, `Ring.HasStableRange 2 R`) lie in the same
`TauCeti.elementarySubgroup (Fin N) R`-orbit (`\label{thm:scs-ufa-elementary-transitive}`). -/
theorem exists_elementary_frame_orbit {R : Type*} [CommRing R] [Ring.HasStableRange 2 R]
    {k N : ℕ} (hN : k + 2 ≤ N) (u v : UnimodularFrame k N R) :
    ∃ e ∈ TauCeti.elementarySubgroup (Fin N) R, frameAct e u = v := by
  obtain ⟨e₁, he₁, h₁⟩ := exists_elementary_act_eq_stdFrame hN u
  obtain ⟨e₂, he₂, h₂⟩ := exists_elementary_act_eq_stdFrame hN v
  refine ⟨e₂⁻¹ * e₁, mul_mem (inv_mem he₂) he₁, ?_⟩
  rw [frameAct_mul, h₁, ← h₂, ← frameAct_mul, inv_mul_cancel, frameAct_one]

/-- Stabilizer subgroup in `GL (Fin N) R` of `stdFrame k N R hkn` (`k ≤ N`)
(`\label{def:scs-ufa-lower-shear}`). -/
def frameLastStab (k N : ℕ) (R : Type*) [CommRing R] (hkn : k ≤ N) :
    Subgroup (GL (Fin N) R) where
  carrier := {g | frameAct g (stdFrame k N R hkn) = stdFrame k N R hkn}
  one_mem' := frameAct_one _
  mul_mem' {a b} ha hb := by
    change frameAct (a * b) (stdFrame k N R hkn) = stdFrame k N R hkn
    rw [frameAct_mul, hb, ha]
  inv_mem' {a} ha := by
    change frameAct a⁻¹ (stdFrame k N R hkn) = stdFrame k N R hkn
    have h := congrArg (frameAct a⁻¹) ha
    rw [← frameAct_mul, inv_mul_cancel, frameAct_one] at h
    exact h.symm

/-- Membership in `frameLastStab` (`\label{def:scs-ufa-lower-shear}`). -/
@[scoped simp]
theorem mem_frameLastStab_iff {k N : ℕ} {R : Type*} [CommRing R] {hkn : k ≤ N}
    {g : GL (Fin N) R} :
    g ∈ frameLastStab k N R hkn ↔ frameAct g (stdFrame k N R hkn) = stdFrame k N R hkn :=
  Iff.rfl

end UnimodularFrameTransitivity

/-! ### 3. Acyclicity of Split Unimodular Frame Chains and Rank-$1$ Sharpness -/

section SimplicialFrameAcyclicity

/-- Simplicial face deletion `dᵢ : U_{k+1}(R^N) → U_k(R^N)` on `UnimodularFrame`
(`\label{thm:scs-ufa-reduced-acyclicity}`). -/
def frameFace {k N : ℕ} {R : Type*} [CommRing R] (i : Fin (k + 1))
    (u : UnimodularFrame (k + 1) N R) : UnimodularFrame k N R :=
  ⟨u.1 ∘ i.succAbove, by
    obtain ⟨w, hw⟩ := u.2
    refine ⟨w ∘ i.succAbove, fun a b ↦ ?_⟩
    simpa only [Function.comp_apply, (Fin.strictMono_succAbove i).injective.eq_iff] using
      hw (i.succAbove a) (i.succAbove b)⟩

/-- Simplicial boundary `∂_k : ℤ[U_{k+2}(R^N)] →ₗ[ℤ] ℤ[U_{k+1}(R^N)]`
(`\label{thm:scs-ufa-reduced-acyclicity}`). -/
def frameBoundary (k N : ℕ) (R : Type*) [CommRing R] :
    (UnimodularFrame (k + 2) N R →₀ ℤ) →ₗ[ℤ] (UnimodularFrame (k + 1) N R →₀ ℤ) :=
  Finsupp.lsum ℤ fun u ↦ ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lsingle (frameFace i u)

/-- Evaluation of `frameBoundary` on a single generator (`\label{thm:scs-ufa-reduced-acyclicity}`).
-/
@[scoped simp]
theorem frameBoundary_single {k N : ℕ} {R : Type*} [CommRing R]
    (u : UnimodularFrame (k + 2) N R) (c : ℤ) :
    frameBoundary k N R (Finsupp.single u c) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (frameFace i u) c := by
  simp [frameBoundary]

/-- Augmentation `ε : ℤ[U₁(R^N)] →ₗ[ℤ] ℤ` summing generator coefficients
(`\label{thm:scs-ufa-reduced-acyclicity}`). -/
def frameAugment (N : ℕ) (R : Type*) [CommRing R] :
    (UnimodularFrame 1 N R →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (R := ℤ) fun _ ↦ LinearMap.id

/-- Evaluation of `frameAugment` on a single generator (`\label{thm:scs-ufa-reduced-acyclicity}`).
-/
@[scoped simp]
theorem frameAugment_single {N : ℕ} {R : Type*} [CommRing R] (u : UnimodularFrame 1 N R) (c : ℤ) :
    frameAugment N R (Finsupp.single u c) = c := by
  simp [frameAugment]

/-- Augmentation annihilates `frameBoundary 0 N R`: `ε ∘ ∂₀ = 0`
(`\label{thm:scs-ufa-reduced-acyclicity}`). -/
@[scoped simp]
theorem frameAugment_comp_boundary (N : ℕ) (R : Type*) [CommRing R] :
    (frameAugment N R).comp (frameBoundary 0 N R) = 0 := by
  refine Finsupp.lhom_ext fun u c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, frameBoundary_single, Fin.sum_univ_two, map_add,
    LinearMap.map_smul, LinearMap.map_smul]
  simp

/-- Induced `GL_N(R)`-action on unimodular frame chains `ℤ[U_k(R^N)]`
(`\label{thm:scs-ufa-reduced-acyclicity}`). -/
def frameChainAct (k N : ℕ) {R : Type*} [CommRing R] (g : GL (Fin N) R) :
    (UnimodularFrame k N R →₀ ℤ) →ₗ[ℤ] (UnimodularFrame k N R →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (frameAct g)

private theorem frameFace_frameAct {k N : ℕ} {R : Type*} [CommRing R] (g : GL (Fin N) R)
    (i : Fin (k + 1)) (u : UnimodularFrame (k + 1) N R) :
    frameFace i (frameAct g u) = frameAct g (frameFace i u) :=
  Subtype.ext rfl

/-- `frameBoundary` is `GL_N(R)`-equivariant (`\label{thm:scs-ufa-reduced-acyclicity}`). -/
theorem frameBoundary_frameChainAct (k N : ℕ) {R : Type*} [CommRing R] (g : GL (Fin N) R)
    (z : UnimodularFrame (k + 2) N R →₀ ℤ) :
    frameBoundary k N R (frameChainAct (k + 2) N g z) =
      frameChainAct (k + 1) N g (frameBoundary k N R z) := by
  refine Finsupp.induction_linear z (by simp)
    (fun a b ha hb ↦ by simp [map_add, ha, hb]) fun u c ↦ ?_
  simp [frameChainAct, frameBoundary_single, map_sum, frameFace_frameAct]

/-- `frameAugment` is invariant under `frameChainAct` (`\label{thm:scs-ufa-reduced-acyclicity}`). -/
@[scoped simp]
theorem frameAugment_frameChainAct (N : ℕ) {R : Type*} [CommRing R] (g : GL (Fin N) R)
    (z : UnimodularFrame 1 N R →₀ ℤ) :
    frameAugment N R (frameChainAct 1 N g z) = frameAugment N R z := by
  refine Finsupp.induction_linear z (by simp)
    (fun a b ha hb ↦ by simp [map_add, ha, hb]) fun u c ↦ ?_
  simp [frameChainAct]

/-- Unconditional surjectivity of `frameAugment N R` for `1 ≤ N`
(`\label{thm:scs-ufa-reduced-acyclicity}`). -/
theorem surjective_frameAugment {N : ℕ} (hN : 1 ≤ N) (R : Type*) [CommRing R] :
    Function.Surjective (frameAugment N R) := fun c ↦
  ⟨Finsupp.single (stdFrame 1 N R hN) c, frameAugment_single _ c⟩

private theorem sum_single_self {N : ℕ} {R : Type*} [CommRing R] (m : Fin N) :
    (∑ x : Fin N, (Pi.single m (1 : R) : Fin N → R) x * (Pi.single m (1 : R) : Fin N → R) x) =
      1 := by
  rw [Finset.sum_eq_single m (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun h ↦ False.elim (h (Finset.mem_univ m)))]
  simp

private theorem transvection_stdOne_sub_mem_range {N : ℕ} {R : Type*} [CommRing R] (hN : 3 ≤ N)
    {i j : Fin N} (hij : i ≠ j) (c : R) :
    Finsupp.single (frameAct (TauCeti.transvectionUnit hij c)
        (stdFrame 1 N R (by omega))) (1 : ℤ) -
      Finsupp.single (stdFrame 1 N R (by omega)) (1 : ℤ) ∈
      LinearMap.range (frameBoundary 0 N R) := by
  let i₀ : Fin N := Fin.castLE (by omega) (0 : Fin 1)
  let e₀ : UnimodularFrame 1 N R := stdFrame 1 N R (by omega)
  by_cases hj0 : j = i₀
  · subst hj0
    have hcard : ({i₀, i} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card :=
      Finset.card_le_two.trans_lt (by simpa using (show 2 < N by omega))
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hm0 : m ≠ i₀ := fun h ↦ hm (by simp [h])
    have hmi : m ≠ i := fun h ↦ hm (by simp [h])
    let em : UnimodularFrame 1 N R :=
      ⟨fun _ ↦ Pi.single m 1, ⟨fun _ ↦ Pi.single m 1, fun a b ↦ by
        rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
        simp [sum_single_self]⟩⟩
    let edge₁ : UnimodularFrame 2 N R :=
      ⟨![Pi.single i₀ 1, Pi.single m 1], ⟨![Pi.single i₀ 1, Pi.single m 1],
        Fin.forall_fin_two.mpr
          ⟨Fin.forall_fin_two.mpr ⟨by simp [sum_single_self], by
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte]
              rw [Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
                (fun h ↦ False.elim (h (Finset.mem_univ _)))]
              simp [hm0.symm]⟩,
           Fin.forall_fin_two.mpr ⟨by
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
              rw [Finset.sum_eq_single m (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
                (fun h ↦ False.elim (h (Finset.mem_univ _)))]
              simp [hm0], by simp [sum_single_self]⟩⟩⟩⟩
    let vAct : Fin N → R :=
      (TauCeti.transvectionUnit hij c : Matrix (Fin N) (Fin N) R) *ᵥ Pi.single i₀ 1
    have hvAct_m : vAct m = 0 := by
      dsimp only [vAct]
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.single_eq_of_ne hm0, zero_add, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [Ne.symm hmi]
    have hvAct_0 : vAct i₀ = 1 := by
      dsimp only [vAct]
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [hij]
    let edge₂ : UnimodularFrame 2 N R :=
      ⟨![Pi.single m 1, vAct], ⟨![Pi.single m 1, Pi.single i₀ 1],
        Fin.forall_fin_two.mpr
          ⟨Fin.forall_fin_two.mpr ⟨by simp [sum_single_self], by
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte]
              rw [Finset.sum_eq_single m (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
                (fun h ↦ False.elim (h (Finset.mem_univ _)))]
              simp [hvAct_m]⟩,
           Fin.forall_fin_two.mpr ⟨by
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
              rw [Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
                (fun h ↦ False.elim (h (Finset.mem_univ _)))]
              simp [hm0.symm], by
              simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte]
              rw [Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
                (fun h ↦ False.elim (h (Finset.mem_univ _)))]
              simp [hvAct_0]⟩⟩⟩⟩
    refine ⟨Finsupp.single edge₁ 1 + Finsupp.single edge₂ 1, ?_⟩
    rw [map_add, frameBoundary_single, frameBoundary_single, Fin.sum_univ_two, Fin.sum_univ_two]
    have hf10 : frameFace 0 edge₁ = em :=
      Subtype.ext (funext fun a ↦ by rw [Subsingleton.elim a 0]; rfl)
    have hf11 : frameFace 1 edge₁ = e₀ :=
      Subtype.ext (funext fun a ↦ by rw [Subsingleton.elim a 0]; rfl)
    have hf20 : frameFace 0 edge₂ = frameAct (TauCeti.transvectionUnit hij c) e₀ :=
      Subtype.ext (funext fun a ↦ by rw [Subsingleton.elim a 0]; rfl)
    have hf21 : frameFace 1 edge₂ = em :=
      Subtype.ext (funext fun a ↦ by rw [Subsingleton.elim a 0]; rfl)
    rw [hf10, hf11, hf20, hf21]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    abel
  · have hfix : frameAct (TauCeti.transvectionUnit hij c) e₀ = e₀ := by
      refine Subtype.ext (funext fun a ↦ ?_)
      rw [Subsingleton.elim a 0]
      change (TauCeti.transvectionUnit hij c : Matrix (Fin N) (Fin N) R) *ᵥ Pi.single i₀ 1 =
        Pi.single i₀ 1
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec]
      ext m
      rw [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀
        (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [hj0]
    rw [hfix, sub_self]
    exact zero_mem _

private theorem elementary_orbit_sub_mem_range {N : ℕ} {R : Type*} [CommRing R] (hN : 3 ≤ N)
    {g : GL (Fin N) R} (hg : g ∈ TauCeti.elementarySubgroup (Fin N) R) :
    Finsupp.single (frameAct g (stdFrame 1 N R (by omega))) (1 : ℤ) -
      Finsupp.single (stdFrame 1 N R (by omega)) (1 : ℤ) ∈
      LinearMap.range (frameBoundary 0 N R) := by
  let e₀ := stdFrame 1 N R (by omega)
  let B := LinearMap.range (frameBoundary 0 N R)
  have hact_mem : ∀ (h : GL (Fin N) R) {w : UnimodularFrame 1 N R →₀ ℤ}, w ∈ B →
      frameChainAct 1 N h w ∈ B := fun h {w} ⟨y, hy⟩ ↦
    ⟨frameChainAct 2 N h y, (frameBoundary_frameChainAct 0 N h y).trans (congrArg _ hy)⟩
  let S : Subgroup (GL (Fin N) R) :=
    { carrier := {x | Finsupp.single (frameAct x e₀) (1 : ℤ) - Finsupp.single e₀ (1 : ℤ) ∈ B}
      one_mem' := by
        change Finsupp.single (frameAct 1 e₀) (1 : ℤ) - Finsupp.single e₀ (1 : ℤ) ∈ B
        rw [frameAct_one, sub_self]
        exact B.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by
        change Finsupp.single (frameAct (a * b) e₀) (1 : ℤ) - Finsupp.single e₀ (1 : ℤ) ∈ B
        have hsplit : Finsupp.single (frameAct (a * b) e₀) (1 : ℤ) - Finsupp.single e₀ (1 : ℤ) =
          frameChainAct 1 N a
              (Finsupp.single (frameAct b e₀) (1 : ℤ) - Finsupp.single e₀ (1 : ℤ)) +
            (Finsupp.single (frameAct a e₀) (1 : ℤ) - Finsupp.single e₀ (1 : ℤ)) := by
          simp only [map_sub, frameChainAct, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
            frameAct_mul]
          abel
        rw [hsplit]
        exact B.add_mem (hact_mem a hb) ha
      inv_mem' := fun {a} ha ↦ by
        change Finsupp.single (frameAct a⁻¹ e₀) (1 : ℤ) - Finsupp.single e₀ (1 : ℤ) ∈ B
        have himg := hact_mem a⁻¹ ha
        simp only [map_sub, frameChainAct, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          ← frameAct_mul, inv_mul_cancel, frameAct_one] at himg
        have hneg : Finsupp.single (frameAct a⁻¹ e₀) (1 : ℤ) - Finsupp.single e₀ (1 : ℤ) =
            -(Finsupp.single e₀ (1 : ℤ) - Finsupp.single (frameAct a⁻¹ e₀) (1 : ℤ)) := by
          abel
        rw [hneg]
        exact B.neg_mem himg }
  have hle : TauCeti.elementarySubgroup (Fin N) R ≤ S :=
    TauCeti.elementarySubgroup_le_iff.mpr fun i j hij c ↦
      transvection_stdOne_sub_mem_range hN hij c
  exact hle hg

/-- **Reduced Degree-$0$ Acyclicity of Split Unimodular Frames (`N ≥ 3`, `HasStableRange 2 R`)**
(`\label{thm:scs-ufa-reduced-acyclicity}`): for every commutative ring `R` with
`Ring.HasStableRange 2 R` and every `N ≥ 3`, `ker(ε) = range(∂₀)` on `ℤ[U₁(R^N)]`. -/
theorem ker_augmentation_eq_range_boundary {N : ℕ} (hN : 3 ≤ N) (R : Type*) [CommRing R]
    [Ring.HasStableRange 2 R] :
    LinearMap.ker (frameAugment N R) = LinearMap.range (frameBoundary 0 N R) := by
  refine le_antisymm (fun z hz ↦ ?_) fun z ⟨y, hy⟩ ↦ ?_
  · let e₀ := stdFrame 1 N R (by omega)
    let B := LinearMap.range (frameBoundary 0 N R)
    have hdiff : ∀ u : UnimodularFrame 1 N R, ∀ c : ℤ,
        Finsupp.single u c - Finsupp.single e₀ c ∈ B := fun u c ↦ by
      obtain ⟨g, hg, hgu⟩ := exists_elementary_frame_orbit (by omega : 1 + 2 ≤ N) e₀ u
      have h1 := B.smul_mem c (elementary_orbit_sub_mem_range hN hg)
      rwa [hgu, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.smul_single,
        smul_eq_mul, mul_one] at h1
    have hdecomp : z - Finsupp.single e₀ (frameAugment N R z) ∈ B := by
      refine Finsupp.induction_linear z (by simp) (fun a b ha hb ↦ ?_) fun u c ↦ ?_
      · have hrew : (a + b) - Finsupp.single e₀ (frameAugment N R (a + b)) =
            (a - Finsupp.single e₀ (frameAugment N R a)) +
              (b - Finsupp.single e₀ (frameAugment N R b)) := by
          rw [map_add, Finsupp.single_add]
          abel
        rw [hrew]
        exact B.add_mem ha hb
      · rw [frameAugment_single]
        exact hdiff u c
    rw [LinearMap.mem_ker.mp hz, Finsupp.single_zero, sub_zero] at hdecomp
    exact hdecomp
  · rw [LinearMap.mem_ker, ← hy, ← LinearMap.comp_apply, frameAugment_comp_boundary,
      LinearMap.zero_apply]

/-- Number-field specialization of reduced degree-$0$ frame acyclicity over both `𝓞 F` and
`(primesAboveSet F ℓ).integer F` (`\label{thm:scs-ufa-reduced-acyclicity}`). -/
theorem ker_augmentation_numberField (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    {N : ℕ} (hN : 3 ≤ N) :
    LinearMap.ker (frameAugment N (𝓞 F)) = LinearMap.range (frameBoundary 0 N (𝓞 F)) ∧
      LinearMap.ker (frameAugment N ((primesAboveSet F ℓ).integer F)) =
        LinearMap.range (frameBoundary 0 N ((primesAboveSet F ℓ).integer F)) := by
  have _ : Ring.HasStableRange 2 (𝓞 F) := hasStableRange_two_of_isDedekindDomain (𝓞 F)
  have _ : Ring.HasStableRange 2 ((primesAboveSet F ℓ).integer F) :=
    (isDedekindDomain_and_stableRange_sInteger F hℓ).2.1
  exact ⟨ker_augmentation_eq_range_boundary hN (𝓞 F),
    ker_augmentation_eq_range_boundary hN ((primesAboveSet F ℓ).integer F)⟩

/-- **All-Degree Stabilization Cycle Annihilation** (`\label{thm:scs-ufa-reduced-acyclicity}`):
every `(q + 2)`-frame cycle `z ∈ ker(∂_q)` in `R^N` becomes a boundary upon stabilizing once to
`R^{N+1}`. -/
theorem stabilize_mem_range_of_mem_ker (q N : ℕ) (R : Type*) [CommRing R]
    {z : UnimodularFrame (q + 2) N R →₀ ℤ}
    (hz : z ∈ LinearMap.ker (unimodularFrameBoundary q N R)) :
    unimodularChainStabilize (q + 2) N R z ∈
      LinearMap.range (unimodularFrameBoundary (q + 1) (N + 1) R) := by
  refine ⟨unimodularConeHomotopy (q + 1) N R z, ?_⟩
  have hcon := LinearMap.congr_fun (unimodularConeHomotopy_contract q N R) z
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hz,
    map_zero, add_zero] at hcon
  exact hcon

/-- **Rank-$1$ Sharpness Counterexample over `ℤ`** (`\label{prop:scs-ufa-sharpness}`): at `N = 1`,
`UnimodularFrame 2 1 ℤ` is empty and `ker(ε) ≠ range(∂₀)`. -/
theorem ker_augmentation_ne_range_int_one :
    IsEmpty (UnimodularFrame 2 1 ℤ) ∧
      LinearMap.ker (frameAugment 1 ℤ) ≠ LinearMap.range (frameBoundary 0 1 ℤ) := by
  have hemp : IsEmpty (UnimodularFrame 2 1 ℤ) := ⟨fun ⟨v, w, hw⟩ ↦ by
    have h00 := hw 0 0
    have h01 := hw 0 1
    have h10 := hw 1 0
    have h11 := hw 1 1
    simp only [Fin.sum_univ_one, ↓reduceIte, Fin.zero_eq_one_iff,
      Nat.succ_ne_self] at h00 h01 h10 h11
    have hmul : (w 0 0 * v 1 0) * (w 1 0 * v 0 0) = (w 0 0 * v 0 0) * (w 1 0 * v 1 0) := by ring
    rw [h01, h10, h00, h11] at hmul
    exact zero_ne_one hmul⟩
  refine ⟨hemp, fun hEq ↦ ?_⟩
  let uPos : UnimodularFrame 1 1 ℤ := stdFrame 1 1 ℤ (le_refl 1)
  let uNeg : UnimodularFrame 1 1 ℤ :=
    ⟨fun _ _ ↦ -1, ⟨fun _ _ ↦ -1, fun a b ↦ by
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simp⟩⟩
  have hne : uPos ≠ uNeg := fun h ↦ by
    have hv := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    exact (by decide : (1 : ℤ) ≠ -1) hv
  let z : UnimodularFrame 1 1 ℤ →₀ ℤ := Finsupp.single uPos 1 - Finsupp.single uNeg 1
  have hz_ker : z ∈ LinearMap.ker (frameAugment 1 ℤ) := by
    rw [LinearMap.mem_ker, map_sub, frameAugment_single, frameAugment_single, sub_self]
  rw [hEq] at hz_ker
  obtain ⟨y, hy⟩ := hz_ker
  have hy0 : y = 0 := Subsingleton.elim y 0
  rw [hy0, map_zero] at hy
  have hval := Finsupp.ext_iff.mp hy.symm uPos
  dsimp only [z] at hval
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero,
    Finsupp.zero_apply] at hval
  exact one_ne_zero hval

end SimplicialFrameAcyclicity

/-! ### 4. Van der Kallen $2k + 2$ Bound, Soulé Rank $4i + 2$, and Polynomial Voronoï Absorption -/

section SouleStabilityBound

/-- Van der Kallen isomorphism stability rank `2 * k + 2` in homological degree `k` over rings of
Bass stable rank `≤ 2` (`\label{def:scs-ufa-soule-rank}`). -/
@[expose]
def vdkIsoBound (k : ℕ) : ℕ := 2 * k + 2

/-- Soulé linear stability rank `N(i) = 4 * i + 2` for weight `i` étale Chern comparison
(`\label{def:scs-ufa-soule-rank}`). -/
@[expose]
def souleRank (i : ℕ) : ℕ := 4 * i + 2

/-- Exact relation `vdkIsoBound k = dedekindStabilityBound k + 1`
(`\label{def:scs-ufa-soule-rank}`). -/
@[scoped simp]
theorem vdkIsoBound_eq_succ_dedekind (k : ℕ) :
    vdkIsoBound k = dedekindStabilityBound k + 1 := rfl

/-- Exact evaluation `vdkIsoBound (2 * i) = souleRank i` (`\label{def:scs-ufa-soule-rank}`). -/
@[scoped simp]
theorem vdkIsoBound_double_eq_souleRank (i : ℕ) :
    vdkIsoBound (2 * i) = souleRank i := by
  dsimp only [vdkIsoBound, souleRank]
  ring

/-- For `k ≤ 2 * i`, `vdkIsoBound k ≤ souleRank i` (`\label{thm:scs-ufa-polynomial-voronoi}`). -/
theorem vdkIsoBound_le_souleRank {k i : ℕ} (hk : k ≤ 2 * i) :
    vdkIsoBound k ≤ souleRank i := by
  dsimp only [vdkIsoBound, souleRank]
  omega

/-- Finite-rank homology stabilization isomorphism from `vdkIsoBound k` to `souleRank i` (`k ≤ 2i`)
whenever step stabilization is an isomorphism above `vdkIsoBound k`
(`\label{thm:scs-ufa-polynomial-voronoi}`). -/
theorem isIso_stabilize_vdk_to_souleRank {R₀ : Type u} [CommRing R₀] {R : Type u} [Ring R]
    {A : Type u} [AddCommGroup A] [Module R₀ A] {k i : ℕ} (hk : k ≤ 2 * i)
    (hIso : ∀ n : ℕ, vdkIsoBound k ≤ n → IsIso (glHomologyStabilize R₀ n R A k)) :
    IsIso (glHomologyStabilizeLe R₀ (vdkIsoBound_le_souleRank hk) R A k) :=
  isIso_glHomologyStabilizeLe_of_step_isIso hIso (vdkIsoBound_le_souleRank hk)

/-- Reduction of compatible homology receivers `StableHomologyHom` to finite rank `souleRank i`
(`\label{thm:scs-ufa-polynomial-voronoi}`). -/
def souleRankReceiverEquiv {R₀ : Type u} [CommRing R₀] {R : Type u} [Ring R]
    {A : Type u} [AddCommGroup A] [Module R₀ A] {k : ℕ} (i : ℕ) (hk : k ≤ 2 * i)
    (C : ModuleCat.{u} R₀)
    (hIso : ∀ n : ℕ, vdkIsoBound k ≤ n → IsIso (glHomologyStabilize R₀ n R A k)) :
    StableHomologyHom R₀ R A k C ≃ₗ[R₀]
      (groupHomology (trivialGLRep R₀ (souleRank i) R A) k ⟶ C) :=
  StableHomologyHom.equivThresholdHom (souleRank i) C fun n hn ↦
    hIso n ((vdkIsoBound_le_souleRank hk).trans hn)

/-- For every weight `i ≥ 2`, `souleRank i = 4 * i + 2 ≤ 5 * i`
(`\label{thm:scs-ufa-polynomial-voronoi}`). -/
theorem souleRank_le_five_mul {i : ℕ} (hi : 2 ≤ i) :
    souleRank i ≤ 5 * i := by
  dsimp only [souleRank]
  omega

/-- **Explicit Polynomial Voronoï–Soulé Rank Absorption**
(`\label{thm:scs-ufa-polynomial-voronoi}`): for every degree `d : ℕ`, weight `i ≥ 2`, exponent
`B : ℕ`, and nonnegative real factors `C, L ≥ 0`, substituting `N = souleRank i = 4 * i + 2` into
`Real.exp (C * (d * N)^B * L)` is bounded above by `Real.exp ((C * 5^B) * (d * i)^B * L)`. -/
theorem exp_voronoi_souleRank_le {d i B : ℕ} (hi : 2 ≤ i) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ((d * souleRank i : ℕ) : ℝ) ^ B ≤ (5 : ℝ) ^ B * ((d * i : ℕ) : ℝ) ^ B ∧
      Real.exp (C * ((d * souleRank i : ℕ) : ℝ) ^ B * L) ≤
        Real.exp ((C * (5 : ℝ) ^ B) * ((d * i : ℕ) : ℝ) ^ B * L) := by
  have hnat : d * souleRank i ≤ 5 * (d * i) :=
    calc
      d * souleRank i ≤ d * (5 * i) := Nat.mul_le_mul_left d (souleRank_le_five_mul hi)
      _ = 5 * (d * i) := by ring
  have hcast : ((d * souleRank i : ℕ) : ℝ) ≤ (5 : ℝ) * ((d * i : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpow : ((d * souleRank i : ℕ) : ℝ) ^ B ≤ (5 : ℝ) ^ B * ((d * i : ℕ) : ℝ) ^ B := by
    calc
      ((d * souleRank i : ℕ) : ℝ) ^ B
        ≤ ((5 : ℝ) * ((d * i : ℕ) : ℝ)) ^ B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcast B
      _ = (5 : ℝ) ^ B * ((d * i : ℕ) : ℝ) ^ B := mul_pow _ _ B
  refine ⟨hpow, Real.exp_le_exp.mpr ?_⟩
  have hmul : C * ((d * souleRank i : ℕ) : ℝ) ^ B ≤
      (C * (5 : ℝ) ^ B) * ((d * i : ℕ) : ℝ) ^ B := by
    calc
      C * ((d * souleRank i : ℕ) : ℝ) ^ B
        ≤ C * ((5 : ℝ) ^ B * ((d * i : ℕ) : ℝ) ^ B) := mul_le_mul_of_nonneg_left hpow hC
      _ = (C * (5 : ℝ) ^ B) * ((d * i : ℕ) : ℝ) ^ B := by ring
  exact mul_le_mul_of_nonneg_right hmul hL

/-! ### 5. Concrete Arithmetic Producers -/

/-- Concrete non-diagonal split `2`-frame in `ℤ⁴` (`\label{prop:scs-ufa-producers}`). -/
def intThreeFrame : UnimodularFrame 2 4 ℤ :=
  ⟨![![1, 2, 0, 0], ![0, 1, 3, 0]], ⟨![![1, 0, 0, 0], ![-2, 1, 0, 0]],
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
       Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩⟩⟩

/-- Concrete split `1`-frame over `Localization.Away (3 : ℤ)` (`\label{prop:scs-ufa-producers}`). -/
def triadLocalizationFrame : UnimodularFrame 1 3 (Localization.Away (3 : ℤ)) :=
  stdFrame 1 3 (Localization.Away (3 : ℤ)) (by decide)

/-- Concrete determinant homology receiver at Soulé rank `souleRank 1 = 6` over `ℤ`
(`\label{prop:scs-ufa-producers}`). -/
def souleDetReceiver : groupHomology (trivialGLRep ℤ (souleRank 1) ℤ ℤ) 1 ⟶
    ModuleCat.of ℤ (Additive ℤˣ) :=
  PaperLib.Algebra.KTheory.HomologyStability.intDetHomologyHom.component (souleRank 1)

/-- Joint non-vacuity and concrete producer verification across `intThreeFrame`,
`triadLocalizationFrame`, `frameLastStab`, `souleRankReceiverEquiv`, and `souleDetReceiver`
(`\label{prop:scs-ufa-producers}`). -/
theorem concrete_frame_and_soule_producers :
    (∃ e ∈ TauCeti.elementarySubgroup (Fin 4) ℤ,
        frameAct e intThreeFrame = stdFrame 2 4 ℤ (by decide)) ∧
      (lowerRowShear (![1, 0] : Fin 2 → ℤ) ∈ frameLastStab 0 3 ℤ (Nat.zero_le 3)) ∧
      frameAugment 3 (Localization.Away (3 : ℤ))
          (Finsupp.single triadLocalizationFrame 1) = 1 ∧
      (souleRankReceiverEquiv 1 (by decide : 1 ≤ 2 * 1) (ModuleCat.of ℤ (Additive ℤˣ))
          (fun _ hn ↦ Algebra.KTheory.HomologyStability.isIso_glHomologyStabilize_one_of_three_le ℤ
            (by dsimp only [vdkIsoBound] at hn; omega) ℤ)).symm
          (souleRankReceiverEquiv 1 (by decide : 1 ≤ 2 * 1) (ModuleCat.of ℤ (Additive ℤˣ))
            (fun _ hn ↦ Algebra.KTheory.HomologyStability.isIso_glHomologyStabilize_one_of_three_le
              ℤ (by dsimp only [vdkIsoBound] at hn; omega) ℤ)
            PaperLib.Algebra.KTheory.HomologyStability.intDetHomologyHom) =
        PaperLib.Algebra.KTheory.HomologyStability.intDetHomologyHom ∧
      souleDetReceiver ≠ 0 := by
  refine ⟨exists_elementary_act_eq_stdFrame (by decide : 2 + 2 ≤ 4) intThreeFrame,
    mem_frameLastStab_iff.mpr (Subtype.ext (funext fun a ↦ Fin.elim0 a)),
    frameAugment_single _ 1,
    (souleRankReceiverEquiv 1 (by decide : 1 ≤ 2 * 1) (ModuleCat.of ℤ (Additive ℤˣ))
      (fun _ hn ↦ Algebra.KTheory.HomologyStability.isIso_glHomologyStabilize_one_of_three_le ℤ
        (by dsimp only [vdkIsoBound] at hn; omega) ℤ)).symm_apply_apply _,
    fun h0 ↦ ?_⟩
  have hstab := PaperLib.Algebra.KTheory.HomologyStability.intDetHomologyHom.stabilizeLe_comp
    (by decide : 3 ≤ souleRank 1)
  have h3_zero : PaperLib.Algebra.KTheory.HomologyStability.intDetHomologyHom.component 3 = 0 := by
    rw [← hstab]
    change _ ≫ souleDetReceiver = 0
    rw [h0, Limits.comp_zero]
  exact PaperLib.Algebra.KTheory.HomologyStability.intDetHomologyHom_nontrivial.1 h3_zero

end SouleStabilityBound

end PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic
