module

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Cyclic Discrete Fourier Transform, Plancherel Unitarity, and Donoho–Stark Uncertainty on `ZMod L`

On the cyclic group $\mathbb{Z}/L\mathbb{Z}$ (`ZMod L`, with `[NeZero L]`), Mathlib provides the
discrete Fourier transform `ZMod.dft` (`𝓕`) and its inverse `ZMod.dft.symm` (`𝓕⁻`) with respect to
the standard additive character `ZMod.stdAddChar` ($j \mapsto e^{2\pi i j / L}$). This module
bridges `ZMod.dft` with the general finite abelian Fourier theory in
`PaperLib.Analysis.Fourier.FiniteAbelian` (`AddChar.dft`, `AddChar.dftInv`,
`AddChar.discreteConv`) via canonical Pontryagin self-duality on `ZMod L`, developing:

1. **Pontryagin self-duality on `ZMod L`**:
   the frequency-indexed additive character `ZMod.stdAddCharHom` ($j \mapsto e^{2\pi i j k / L}$),
   the canonical additive isomorphism `ZMod.stdAddCharEquiv : ZMod L ≃+ AddChar (ZMod L) ℂ`, and
   exact pointwise and support-cardinality identifications between `ZMod.dft`/`ZMod.dft.symm` and
   `AddChar.dft`/`AddChar.dftInv`.
2. **Parseval–Plancherel identities and the unitary DFT on `EuclideanSpace ℂ (ZMod L)`**:
   sesquilinear and norm-square Parseval–Plancherel identities for both `𝓕` and `𝓕⁻` on any
   complex inner product space, together with the normalized linear isometry equivalence
   `ZMod.unitaryDFT : EuclideanSpace ℂ (ZMod L) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod L)`.
3. **Cyclic translation, frequency modulation, cyclic convolution, and pointwise estimates**:
   `ZMod.cyclicTranslate`, `ZMod.freqModulate`, `ZMod.cyclicConv`, their support-invariance and
   Fourier intertwining laws (`ZMod.dft_cyclicTranslate`, `ZMod.dft_freqModulate`,
   `ZMod.dft_cyclicConv`), the $L^\infty$–$L^1$ estimate `ZMod.norm_dft_le_sum_norm`, the impulse
   transform `ZMod.dft_delta`, and the half-period evaluation `ZMod.stdAddChar_half_period`.
4. **Cyclic Donoho–Stark support uncertainty and concrete witnesses**:
   multiplicative ($L \le |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F} f)|$) and additive
   ($2\sqrt{L} \le |\mathrm{supp}(f)| + |\mathrm{supp}(\mathcal{F} f)|$) support uncertainty bounds
   for `ZMod.dft`, accompanied by an exact saturation witness `ZMod.zmodFourEvenIndicator` on
   $\mathbb{Z}/4\mathbb{Z}$ ($2 \cdot 2 = 4$) and the strict non-saturation witness
   `AddChar.zmodThreeTwoPoint` on $\mathbb{Z}/3\mathbb{Z}$ ($3 < 2 \cdot 3 = 6$).

## Main declarations

* `ZMod.stdAddCharHom`, `ZMod.stdAddCharEquiv`: Pontryagin self-duality on `ZMod L`.
* `ZMod.dft_eq_addCharDft`, `ZMod.invDFT_eq_addCharDftInv`,
  `ZMod.ncard_support_dft_eq_addCharDft`: exact bridge between `ZMod.dft` and `AddChar.dft`.
* `ZMod.sum_inner_dft_eq`, `ZMod.sum_norm_dft_sq_eq`, `ZMod.sum_inner_invDFT_eq`,
  `ZMod.sum_norm_invDFT_sq_eq`, `ZMod.unitaryDFT`: Parseval–Plancherel identities and the unitary
  DFT on `EuclideanSpace ℂ (ZMod L)`.
* `ZMod.cyclicTranslate`, `ZMod.freqModulate`, `ZMod.cyclicConv`, `ZMod.dft_cyclicTranslate`,
  `ZMod.dft_freqModulate`, `ZMod.dft_cyclicConv`, `ZMod.norm_dft_le_sum_norm`, `ZMod.dft_delta`,
  `ZMod.stdAddChar_half_period`: cyclic harmonic operators, convolution theorem, and character
  identities.
* `ZMod.donoho_stark_uncertainty`, `ZMod.two_mul_sqrt_le_ncard_support_add_ncard_support_dft`,
  `ZMod.zmodFourEvenIndicator`: cyclic Donoho–Stark uncertainty principle and saturation /
  non-saturation witnesses.
-/

public section

open scoped BigOperators InnerProductSpace ZMod

namespace ZMod

/-! ### Pontryagin Self-Duality on `ZMod L` and Bridge to `AddChar.dft` -/

section PontryaginDuality

variable {L : ℕ} [NeZero L]

/-- The frequency-indexed additive character on `ZMod L` sending `j ↦ ZMod.stdAddChar (j * k)`. -/
noncomputable def stdAddCharHom (k : ZMod L) : AddChar (ZMod L) ℂ where
  toFun j := stdAddChar (j * k)
  map_zero_eq_one' := by rw [zero_mul, AddChar.map_zero_eq_one]
  map_add_eq_mul' j₁ j₂ := by rw [add_mul, AddChar.map_add_eq_mul]

/-- Function-level definitional formula for `ZMod.stdAddCharHom`. -/
theorem stdAddCharHom_def (k : ZMod L) :
    (stdAddCharHom k : ZMod L → ℂ) = fun j ↦ stdAddChar (j * k) := by rfl

/-- Pointwise evaluation formula for `ZMod.stdAddCharHom`. -/
@[simp, grind =]
theorem stdAddCharHom_apply (k j : ZMod L) :
    stdAddCharHom k j = stdAddChar (j * k) := by rfl

/-- The zero frequency induces the trivial additive character on `ZMod L`. -/
@[simp]
theorem stdAddCharHom_zero : stdAddCharHom (0 : ZMod L) = 0 := by
  ext j
  simp

/-- Additivity of `ZMod.stdAddCharHom` in the frequency argument. -/
theorem stdAddCharHom_add (k₁ k₂ : ZMod L) :
    stdAddCharHom (k₁ + k₂) = stdAddCharHom k₁ + stdAddCharHom k₂ := by
  ext j
  rw [AddChar.add_apply, stdAddCharHom_apply, stdAddCharHom_apply, stdAddCharHom_apply,
    mul_add, AddChar.map_add_eq_mul]

/-- Negation equivariance of `ZMod.stdAddCharHom` in the frequency argument. -/
theorem stdAddCharHom_neg (k : ZMod L) :
    stdAddCharHom (-k) = -stdAddCharHom k := by
  ext j
  rw [AddChar.neg_apply, stdAddCharHom_apply, stdAddCharHom_apply, mul_neg, neg_mul]

/-- Injectivity of the frequency-to-character map `ZMod.stdAddCharHom`. -/
theorem stdAddCharHom_injective : Function.Injective (stdAddCharHom (L := L)) := by
  intro k₁ k₂ h
  have h1 := DFunLike.congr_fun h 1
  simp only [stdAddCharHom_apply, one_mul] at h1
  exact injective_stdAddChar h1

end PontryaginDuality

section PontryaginDualityEquiv

private noncomputable def stdAddCharAddMonoidHom (L : ℕ) [NeZero L] :
    ZMod L →+ AddChar (ZMod L) ℂ where
  toFun := stdAddCharHom
  map_zero' := stdAddCharHom_zero
  map_add' := stdAddCharHom_add

private lemma stdAddCharAddMonoidHom_bijective (L : ℕ) [NeZero L] :
    Function.Bijective (stdAddCharAddMonoidHom L) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨stdAddCharHom_injective, AddChar.card_eq.symm⟩

/-- Canonical Pontryagin self-duality isomorphism `ZMod L ≃+ AddChar (ZMod L) ℂ` identifying
frequencies `k : ZMod L` with additive characters `j ↦ ZMod.stdAddChar (j * k)`. -/
noncomputable def stdAddCharEquiv (L : ℕ) [NeZero L] : ZMod L ≃+ AddChar (ZMod L) ℂ :=
  AddEquiv.ofBijective (stdAddCharAddMonoidHom L) (stdAddCharAddMonoidHom_bijective L)

/-- Function-level definitional formula for `ZMod.stdAddCharEquiv`. -/
theorem stdAddCharEquiv_def (L : ℕ) [NeZero L] :
    (stdAddCharEquiv L : ZMod L → AddChar (ZMod L) ℂ) = stdAddCharHom := by rfl

/-- Evaluation of `ZMod.stdAddCharEquiv` agrees with `ZMod.stdAddCharHom`. -/
@[simp, grind =]
theorem stdAddCharEquiv_apply (L : ℕ) [NeZero L] (k : ZMod L) :
    stdAddCharEquiv L k = stdAddCharHom k := by rfl

/-- Bijectivity of `ZMod.stdAddCharEquiv`. -/
theorem stdAddCharEquiv_bijective (L : ℕ) [NeZero L] :
    Function.Bijective (stdAddCharEquiv L) :=
  (stdAddCharEquiv L).bijective

end PontryaginDualityEquiv

section Bridge

variable {L : ℕ} [NeZero L]

/-- Left cancellation of `(ZMod.stdAddCharEquiv L).symm` on `ZMod.stdAddCharHom`. -/
@[simp]
theorem stdAddCharEquiv_symm_stdAddCharHom (k : ZMod L) :
    (stdAddCharEquiv L).symm (stdAddCharHom k) = k :=
  (stdAddCharEquiv L).symm_apply_apply k

/-- Right cancellation of `ZMod.stdAddCharHom` on `(ZMod.stdAddCharEquiv L).symm`. -/
@[simp]
theorem stdAddCharHom_stdAddCharEquiv_symm (χ : AddChar (ZMod L) ℂ) :
    stdAddCharHom ((stdAddCharEquiv L).symm χ) = χ :=
  (stdAddCharEquiv L).apply_symm_apply χ

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Pointwise identification of Mathlib's `ZMod.dft` with `AddChar.dft` along the Pontryagin
self-duality isomorphism `ZMod.stdAddCharEquiv L`. -/
theorem dft_eq_addCharDft (f : ZMod L → E) (k : ZMod L) :
    𝓕 f k = AddChar.dft f (stdAddCharEquiv L k) := by
  rw [dft_apply, AddChar.dft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stdAddCharEquiv_apply, stdAddCharHom_apply, neg_mul]

/-- Pointwise identification of Mathlib's inverse DFT `ZMod.dft.symm` (`𝓕⁻`) with `AddChar.dftInv`
along the Pontryagin self-duality isomorphism `ZMod.stdAddCharEquiv L`. -/
theorem invDFT_eq_addCharDftInv (F : ZMod L → E) (j : ZMod L) :
    𝓕⁻ F j = AddChar.dftInv (F ∘ (stdAddCharEquiv L).symm) j := by
  rw [invDFT_apply, AddChar.dftInv_apply, ZMod.card]
  congr 1
  refine Fintype.sum_equiv (stdAddCharEquiv L).toEquiv _ _ fun k ↦ ?_
  change stdAddChar (k * j) • F k =
    (stdAddCharEquiv L k) j • F ((stdAddCharEquiv L).symm (stdAddCharEquiv L k))
  rw [stdAddCharEquiv_apply, stdAddCharHom_apply, stdAddCharEquiv_symm_stdAddCharHom, mul_comm]

/-- Equality of frequency support cardinalities for `ZMod.dft` and `AddChar.dft`. -/
theorem ncard_support_dft_eq_addCharDft (f : ZMod L → E) :
    (Function.support (𝓕 f)).ncard = (Function.support (AddChar.dft f)).ncard := by
  have himg : (stdAddCharEquiv L) '' Function.support (𝓕 f) = Function.support (AddChar.dft f) := by
    ext χ
    constructor
    · rintro ⟨k, hk, rfl⟩
      rwa [Function.mem_support, ← dft_eq_addCharDft]
    · intro hχ
      refine ⟨(stdAddCharEquiv L).symm χ, ?_, (stdAddCharEquiv L).apply_symm_apply χ⟩
      rw [Function.mem_support, dft_eq_addCharDft, (stdAddCharEquiv L).apply_symm_apply]
      exact hχ
  rw [← himg, Set.ncard_image_of_injective _ (stdAddCharEquiv L).injective]

end Bridge

/-! ### Parseval–Plancherel Identities and Unitary DFT on `EuclideanSpace ℂ (ZMod L)` -/

section ParsevalPlancherel

variable {L : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Sesquilinear Parseval–Plancherel identity for `ZMod.dft` on a complex inner product space $E$:
$\sum_{k \in \mathbb{Z}/L\mathbb{Z}} \langle (\mathcal{F} f)(k), (\mathcal{F} g)(k) \rangle =
L \sum_{j \in \mathbb{Z}/L\mathbb{Z}} \langle f(j), g(j) \rangle$. -/
theorem sum_inner_dft_eq (f g : ZMod L → E) :
    ∑ k : ZMod L, ⟪𝓕 f k, 𝓕 g k⟫_ℂ = (L : ℂ) * ∑ j : ZMod L, ⟪f j, g j⟫_ℂ := by
  have hsum : ∑ k : ZMod L, ⟪𝓕 f k, 𝓕 g k⟫_ℂ =
      ∑ χ : AddChar (ZMod L) ℂ, ⟪AddChar.dft f χ, AddChar.dft g χ⟫_ℂ :=
    Fintype.sum_equiv (stdAddCharEquiv L).toEquiv _ _ fun k ↦ by
      rw [dft_eq_addCharDft, dft_eq_addCharDft]
      rfl
  rw [hsum, AddChar.sum_inner_dft_eq, ZMod.card]

/-- Norm-square Parseval–Plancherel identity for `ZMod.dft` on a complex inner product space $E$:
$\sum_{k \in \mathbb{Z}/L\mathbb{Z}} \|(\mathcal{F} f)(k)\|^2 =
L \sum_{j \in \mathbb{Z}/L\mathbb{Z}} \|f(j)\|^2$. -/
theorem sum_norm_dft_sq_eq (f : ZMod L → E) :
    ∑ k : ZMod L, ‖𝓕 f k‖ ^ 2 = (L : ℝ) * ∑ j : ZMod L, ‖f j‖ ^ 2 := by
  have hsum : ∑ k : ZMod L, ‖𝓕 f k‖ ^ 2 =
      ∑ χ : AddChar (ZMod L) ℂ, ‖AddChar.dft f χ‖ ^ 2 :=
    Fintype.sum_equiv (stdAddCharEquiv L).toEquiv _ _ fun k ↦ by
      rw [dft_eq_addCharDft]
      rfl
  rw [hsum, AddChar.sum_norm_dft_sq_eq, ZMod.card]

/-- Sesquilinear Parseval–Plancherel identity for the inverse DFT `ZMod.dft.symm` (`𝓕⁻`):
$\sum_{j \in \mathbb{Z}/L\mathbb{Z}} \langle (\mathcal{F}^{-1} F)(j), (\mathcal{F}^{-1} G)(j)
\rangle = L^{-1} \sum_{k \in \mathbb{Z}/L\mathbb{Z}} \langle F(k), G(k) \rangle$. -/
theorem sum_inner_invDFT_eq (F G : ZMod L → E) :
    ∑ j : ZMod L, ⟪𝓕⁻ F j, 𝓕⁻ G j⟫_ℂ = (L : ℂ)⁻¹ * ∑ k : ZMod L, ⟪F k, G k⟫_ℂ := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h := sum_inner_dft_eq (𝓕⁻ F) (𝓕⁻ G)
  rw [dft.apply_symm_apply, dft.apply_symm_apply] at h
  rw [h, inv_mul_cancel_left₀ hL]

/-- Norm-square Parseval–Plancherel identity for the inverse DFT `ZMod.dft.symm` (`𝓕⁻`):
$\sum_{j \in \mathbb{Z}/L\mathbb{Z}} \|(\mathcal{F}^{-1} F)(j)\|^2 =
L^{-1} \sum_{k \in \mathbb{Z}/L\mathbb{Z}} \|F(k)\|^2$. -/
theorem sum_norm_invDFT_sq_eq (F : ZMod L → E) :
    ∑ j : ZMod L, ‖𝓕⁻ F j‖ ^ 2 = (L : ℝ)⁻¹ * ∑ k : ZMod L, ‖F k‖ ^ 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h := sum_norm_dft_sq_eq (𝓕⁻ F)
  rw [dft.apply_symm_apply] at h
  rw [h, inv_mul_cancel_left₀ hL]

end ParsevalPlancherel

section UnitaryDFT

/-- The unitary discrete Fourier transform on `EuclideanSpace ℂ (ZMod L)`, sending
$f \mapsto L^{-1/2} \mathcal{F} f$ with explicit inverse $F \mapsto L^{1/2} \mathcal{F}^{-1} F$. -/
noncomputable def unitaryDFT (L : ℕ) [NeZero L] :
    EuclideanSpace ℂ (ZMod L) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod L) where
  toFun f := WithLp.toLp 2 fun k ↦ (Real.sqrt L : ℂ)⁻¹ * 𝓕 (WithLp.ofLp f) k
  invFun F := WithLp.toLp 2 fun j ↦ (Real.sqrt L : ℂ) * 𝓕⁻ (WithLp.ofLp F) j
  map_add' f g := by
    ext k
    rw [PiLp.toLp_apply, PiLp.add_apply, PiLp.toLp_apply, PiLp.toLp_apply, WithLp.ofLp_add,
      dft.map_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext k
    rw [PiLp.toLp_apply, PiLp.smul_apply, PiLp.toLp_apply, WithLp.ofLp_smul, dft.map_smul,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv f := by
    have hsqrt : (Real.sqrt L : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))).ne'
    ext j
    have hsmul : (fun k ↦ (Real.sqrt L : ℂ)⁻¹ * 𝓕 (WithLp.ofLp f) k) =
        (Real.sqrt L : ℂ)⁻¹ • 𝓕 (WithLp.ofLp f) := rfl
    rw [PiLp.toLp_apply, WithLp.ofLp_toLp, hsmul, dft.symm.map_smul, Pi.smul_apply, smul_eq_mul,
      dft.symm_apply_apply, mul_inv_cancel_left₀ hsqrt]
  right_inv F := by
    have hsqrt : (Real.sqrt L : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))).ne'
    ext k
    have hsmul : (fun j ↦ (Real.sqrt L : ℂ) * 𝓕⁻ (WithLp.ofLp F) j) =
        (Real.sqrt L : ℂ) • 𝓕⁻ (WithLp.ofLp F) := rfl
    rw [PiLp.toLp_apply, WithLp.ofLp_toLp, hsmul, dft.map_smul, Pi.smul_apply, smul_eq_mul,
      dft.apply_symm_apply, inv_mul_cancel_left₀ hsqrt]
  norm_map' f := by
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hsum :
        ∑ k : ZMod L, ‖(WithLp.toLp 2 fun k' ↦ (Real.sqrt L : ℂ)⁻¹ * 𝓕 (WithLp.ofLp f) k') k‖ ^ 2 =
          ∑ k : ZMod L, (L : ℝ)⁻¹ * ‖𝓕 (WithLp.ofLp f) k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.toLp_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg L), inv_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
    refine hsum.trans ?_
    rw [← Finset.mul_sum, sum_norm_dft_sq_eq (WithLp.ofLp f), inv_mul_cancel_left₀ hL]

/-- Function-level definitional formula for `ZMod.unitaryDFT`. -/
theorem unitaryDFT_def (L : ℕ) [NeZero L] (f : EuclideanSpace ℂ (ZMod L)) :
    unitaryDFT L f =
      WithLp.toLp 2 (fun k ↦ (Real.sqrt L : ℂ)⁻¹ * 𝓕 (WithLp.ofLp f) k) := by rfl

/-- Pointwise evaluation formula for `ZMod.unitaryDFT`. -/
@[simp, grind =]
theorem unitaryDFT_apply (L : ℕ) [NeZero L] (f : EuclideanSpace ℂ (ZMod L)) (k : ZMod L) :
    unitaryDFT L f k = (Real.sqrt L : ℂ)⁻¹ * 𝓕 (WithLp.ofLp f) k := by rfl

/-- Pointwise inverse evaluation formula for `ZMod.unitaryDFT`. -/
@[simp, grind =]
theorem unitaryDFT_symm_apply (L : ℕ) [NeZero L] (F : EuclideanSpace ℂ (ZMod L)) (j : ZMod L) :
    (unitaryDFT L).symm F j = (Real.sqrt L : ℂ) * 𝓕⁻ (WithLp.ofLp F) j := by rfl

end UnitaryDFT

/-! ### Cyclic Translation, Frequency Modulation, and Cyclic Convolution -/

section CyclicTranslate

variable {L : ℕ} {E : Type*}

/-- Cyclic translation of a function `f : ZMod L → E` by shift `m : ZMod L`, defined by
`(cyclicTranslate m f) j = f (j - m)`. -/
def cyclicTranslate (m : ZMod L) (f : ZMod L → E) : ZMod L → E :=
  fun j ↦ f (j - m)

/-- Function-level definitional formula for `ZMod.cyclicTranslate`. -/
theorem cyclicTranslate_def (m : ZMod L) (f : ZMod L → E) :
    cyclicTranslate m f = fun j ↦ f (j - m) := by rfl

/-- Pointwise evaluation formula for `ZMod.cyclicTranslate`. -/
@[simp, grind =]
theorem cyclicTranslate_apply (m : ZMod L) (f : ZMod L → E) (j : ZMod L) :
    cyclicTranslate m f j = f (j - m) := by rfl

/-- Translating by `0` leaves `f` unchanged. -/
@[simp]
theorem cyclicTranslate_zero (f : ZMod L → E) :
    cyclicTranslate 0 f = f := by
  ext j
  simp

/-- Translating by a sum `m₁ + m₂` equals iterated translation. -/
theorem cyclicTranslate_add (m₁ m₂ : ZMod L) (f : ZMod L → E) :
    cyclicTranslate (m₁ + m₂) f = cyclicTranslate m₁ (cyclicTranslate m₂ f) := by
  ext j
  simp only [cyclicTranslate_apply, sub_sub]

/-- Function composition of cyclic translations adds their shift parameters. -/
theorem cyclicTranslate_comp (m₁ m₂ : ZMod L) :
    cyclicTranslate (E := E) m₁ ∘ cyclicTranslate m₂ = cyclicTranslate (m₁ + m₂) := by
  ext f j
  simp only [Function.comp_apply, cyclicTranslate_apply, sub_sub]

/-- Cyclic translation preserves the cardinality of the support. -/
theorem ncard_support_cyclicTranslate [Zero E] (m : ZMod L) (f : ZMod L → E) :
    (Function.support (cyclicTranslate m f)).ncard = (Function.support f).ncard := by
  have himg : (fun j : ZMod L ↦ j + m) '' Function.support f =
      Function.support (cyclicTranslate m f) := by
    ext j
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa [Function.mem_support] using ht
    · intro hj
      exact ⟨j - m, hj, sub_add_cancel j m⟩
  rw [← himg, Set.ncard_image_of_injective _ (add_left_injective m)]

end CyclicTranslate

section FreqModulateAndConv

variable {L : ℕ} [NeZero L]

section VectorOperators

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Frequency modulation of a function `f : ZMod L → E` by frequency `m : ZMod L`, defined by
`(freqModulate m f) j = ZMod.stdAddChar (m * j) • f j`. -/
noncomputable def freqModulate (m : ZMod L) (f : ZMod L → E) : ZMod L → E :=
  fun j ↦ stdAddChar (m * j) • f j

/-- Function-level definitional formula for `ZMod.freqModulate`. -/
theorem freqModulate_def (m : ZMod L) (f : ZMod L → E) :
    freqModulate m f = fun j ↦ stdAddChar (m * j) • f j := by rfl

/-- Pointwise evaluation formula for `ZMod.freqModulate`. -/
@[simp, grind =]
theorem freqModulate_apply (m : ZMod L) (f : ZMod L → E) (j : ZMod L) :
    freqModulate m f j = stdAddChar (m * j) • f j := by rfl

/-- Modulating by frequency `0` leaves `f` unchanged. -/
@[simp]
theorem freqModulate_zero (f : ZMod L → E) :
    freqModulate 0 f = f := by
  ext j
  simp

/-- Modulating by a sum of frequencies equals iterated modulation. -/
theorem freqModulate_add (m₁ m₂ : ZMod L) (f : ZMod L → E) :
    freqModulate (m₁ + m₂) f = freqModulate m₁ (freqModulate m₂ f) := by
  ext j
  simp only [freqModulate_apply, add_mul, AddChar.map_add_eq_mul, mul_smul]

/-- Frequency modulation preserves the cardinality of the support. -/
theorem ncard_support_freqModulate (m : ZMod L) (f : ZMod L → E) :
    (Function.support (freqModulate m f)).ncard = (Function.support f).ncard := by
  congr 1
  ext j
  have hchar : stdAddChar (m * j) ≠ 0 := by
    intro h0
    have hnorm := (stdAddChar (N := L)).norm_apply (m * j)
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  simp only [Function.mem_support, freqModulate_apply, ne_eq, smul_eq_zero, hchar, false_or]

/-- Translating `f` by `m` modulates its discrete Fourier transform by `stdAddChar (-(m * k))`. -/
theorem dft_cyclicTranslate (m : ZMod L) (f : ZMod L → E) (k : ZMod L) :
    𝓕 (cyclicTranslate m f) k = stdAddChar (-(m * k)) • 𝓕 f k := by
  rw [dft_eq_addCharDft, cyclicTranslate_def, AddChar.dft_translate, ← dft_eq_addCharDft,
    stdAddCharEquiv_apply, stdAddCharHom_apply, neg_mul]

/-- Function-level intertwining of `ZMod.dft` with cyclic translation and frequency modulation:
`𝓕 (cyclicTranslate m f) = freqModulate (-m) (𝓕 f)`. -/
theorem dft_cyclicTranslate_eq_freqModulate (m : ZMod L) (f : ZMod L → E) :
    𝓕 (cyclicTranslate m f) = freqModulate (-m) (𝓕 f) := by
  ext k
  rw [dft_cyclicTranslate, freqModulate_apply, neg_mul]

/-- Modulating `f` by frequency `m` translates its discrete Fourier transform by `m`. -/
theorem dft_freqModulate (m : ZMod L) (f : ZMod L → E) (k : ZMod L) :
    𝓕 (freqModulate m f) k = cyclicTranslate m (𝓕 f) k := by
  have hmod : freqModulate m f = fun j ↦ stdAddCharHom m j • f j := by
    ext j
    rw [freqModulate_apply, stdAddCharHom_apply, mul_comm]
  rw [dft_eq_addCharDft, hmod, AddChar.dft_char_smul, ← stdAddCharEquiv_apply L m,
    ← map_sub, ← dft_eq_addCharDft, cyclicTranslate_apply]

end VectorOperators

/-- Cyclic convolution $(f * g)(j) = \sum_{t \in \mathbb{Z}/L\mathbb{Z}} f(t)\,g(j - t)$ of
complex-valued functions on `ZMod L`. -/
def cyclicConv (f g : ZMod L → ℂ) (j : ZMod L) : ℂ :=
  ∑ t : ZMod L, f t * g (j - t)

/-- Function-level definitional formula for `ZMod.cyclicConv`. -/
theorem cyclicConv_def (f g : ZMod L → ℂ) :
    cyclicConv f g = fun j ↦ ∑ t : ZMod L, f t * g (j - t) := by rfl

/-- Pointwise evaluation formula for `ZMod.cyclicConv`. -/
@[simp, grind =]
theorem cyclicConv_apply (f g : ZMod L → ℂ) (j : ZMod L) :
    cyclicConv f g j = ∑ t : ZMod L, f t * g (j - t) := by rfl

/-- Identification of `ZMod.cyclicConv` with `AddChar.discreteConv` on `ZMod L`. -/
theorem cyclicConv_eq_discreteConv (f g : ZMod L → ℂ) :
    cyclicConv f g = AddChar.discreteConv f g := by
  ext j
  rw [cyclicConv_apply, AddChar.discreteConv_apply]

/-- Commutativity of cyclic convolution on `ZMod L`. -/
theorem cyclicConv_comm (f g : ZMod L → ℂ) :
    cyclicConv f g = cyclicConv g f := by
  rw [cyclicConv_eq_discreteConv, cyclicConv_eq_discreteConv, AddChar.discreteConv_comm]

/-- Pointwise convolution theorem for `ZMod.dft`:
$(\mathcal{F}(f * g))(k) = (\mathcal{F} f)(k)\,(\mathcal{F} g)(k)$. -/
theorem dft_cyclicConv_apply (f g : ZMod L → ℂ) (k : ZMod L) :
    𝓕 (cyclicConv f g) k = 𝓕 f k * 𝓕 g k := by
  rw [dft_eq_addCharDft, cyclicConv_eq_discreteConv, AddChar.dft_discreteConv_apply,
    ← dft_eq_addCharDft, ← dft_eq_addCharDft]

/-- Function-level convolution theorem for `ZMod.dft`:
$\mathcal{F}(f * g) = (\mathcal{F} f) \cdot (\mathcal{F} g)$. -/
@[simp]
theorem dft_cyclicConv (f g : ZMod L → ℂ) :
    𝓕 (cyclicConv f g) = 𝓕 f * 𝓕 g :=
  funext (dft_cyclicConv_apply f g)

/-- Cyclic convolution with `0` on the left vanishes identically. -/
@[simp]
theorem cyclicConv_zero_left (g : ZMod L → ℂ) : cyclicConv 0 g = 0 := by
  ext j
  simp

/-- Cyclic convolution with `0` on the right vanishes identically. -/
@[simp]
theorem cyclicConv_zero_right (f : ZMod L → ℂ) : cyclicConv f 0 = 0 := by
  ext j
  simp

/-- Pointwise $L^\infty$–$L^1$ bound for `ZMod.dft`:
$\|(\mathcal{F} f)(k)\| \le \sum_{j \in \mathbb{Z}/L\mathbb{Z}} \|f(j)\|$. -/
theorem norm_dft_le_sum_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ZMod L → E) (k : ZMod L) :
    ‖𝓕 f k‖ ≤ ∑ j : ZMod L, ‖f j‖ := by
  rw [dft_eq_addCharDft]
  exact AddChar.norm_dft_le_sum_norm f (stdAddCharEquiv L k)

/-- The discrete Fourier transform of the unit point mass $\delta_{j_0}$ at $j_0 \in
\mathbb{Z}/L\mathbb{Z}$ is $k \mapsto e^{-2\pi i j_0 k / L}$. -/
theorem dft_delta (j₀ k : ZMod L) :
    𝓕 (Pi.single j₀ (1 : ℂ)) k = stdAddChar (-(j₀ * k)) := by
  rw [dft_apply, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

/-- Half-period evaluation of `ZMod.stdAddChar`: whenever $2h = L$ (with $L \neq 0$),
`stdAddChar (h : ZMod L) = -1`. -/
theorem stdAddChar_half_period {h : ℕ} (hh : 2 * h = L) :
    stdAddChar (h : ZMod L) = -1 := by
  have hcast : (h : ZMod L) = ((h : ℤ) : ZMod L) := by simp
  have hL : (L : ℂ) = 2 * (h : ℂ) := by exact_mod_cast hh.symm
  have hh0 : (h : ℂ) ≠ 0 := by
    intro h0
    have hnat : h = 0 := Nat.cast_eq_zero.mp h0
    have hL0 : L = 0 := by omega
    exact NeZero.ne L hL0
  rw [hcast, stdAddChar_coe, Int.cast_natCast, hL]
  have hexp : 2 * ↑Real.pi * Complex.I * (h : ℂ) / (2 * (h : ℂ)) = ↑Real.pi * Complex.I := by
    field_simp
  rw [hexp, Complex.exp_pi_mul_I]

end FreqModulateAndConv

/-! ### Cyclic Donoho–Stark Uncertainty Principle and Concrete Witnesses -/

section DonohoStark

variable {L : ℕ} [NeZero L]

/-- Multiplicative Donoho–Stark support uncertainty inequality for `ZMod.dft`: for every non-zero
$f \colon \mathbb{Z}/L\mathbb{Z} \to \mathbb{C}$,
$L \le |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F} f)|$. -/
theorem donoho_stark_uncertainty {f : ZMod L → ℂ} (hf : f ≠ 0) :
    L ≤ (Function.support f).ncard * (Function.support (𝓕 f)).ncard := by
  have h := AddChar.card_le_ncard_support_mul_ncard_support_dft hf
  rw [ZMod.card, ← ncard_support_dft_eq_addCharDft] at h
  exact h

/-- Additive Donoho–Stark support uncertainty inequality for `ZMod.dft`: for every non-zero
$f \colon \mathbb{Z}/L\mathbb{Z} \to \mathbb{C}$,
$2\sqrt{L} \le |\mathrm{supp}(f)| + |\mathrm{supp}(\mathcal{F} f)|$. -/
theorem two_mul_sqrt_le_ncard_support_add_ncard_support_dft {f : ZMod L → ℂ} (hf : f ≠ 0) :
    2 * Real.sqrt L ≤ ((Function.support f).ncard : ℝ) + ((Function.support (𝓕 f)).ncard : ℝ) := by
  have h := AddChar.two_mul_sqrt_card_le_ncard_support_add_ncard_support_dft hf
  rw [ZMod.card, ← ncard_support_dft_eq_addCharDft] at h
  exact h

end DonohoStark

section Witnesses

/-- The even-index indicator on `ZMod 4`, equal to `1` at `0` and `2` and `0` at `1` and `3`,
witnessing exact Donoho–Stark saturation $2 \cdot 2 = 4$. -/
def zmodFourEvenIndicator (j : ZMod 4) : ℂ :=
  if j = 0 ∨ j = 2 then 1 else 0

/-- Function-level definitional formula for `ZMod.zmodFourEvenIndicator`. -/
theorem zmodFourEvenIndicator_def :
    zmodFourEvenIndicator = fun j : ZMod 4 ↦ if j = 0 ∨ j = 2 then (1 : ℂ) else 0 := by rfl

/-- Pointwise evaluation formula for `ZMod.zmodFourEvenIndicator`. -/
@[simp, grind =]
theorem zmodFourEvenIndicator_apply (j : ZMod 4) :
    zmodFourEvenIndicator j = if j = 0 ∨ j = 2 then 1 else 0 := by rfl

/-- `ZMod.zmodFourEvenIndicator` is non-zero. -/
theorem zmodFourEvenIndicator_ne_zero : zmodFourEvenIndicator ≠ 0 := by
  intro h0
  have h := congrFun h0 0
  simp at h

/-- Spatial support cardinality of `ZMod.zmodFourEvenIndicator` is $2$. -/
theorem ncard_support_zmodFourEvenIndicator :
    (Function.support zmodFourEvenIndicator).ncard = 2 := by
  have hsupp : Function.support zmodFourEvenIndicator = ({0, 2} : Set (ZMod 4)) := by
    ext j
    by_cases h : j = 0 ∨ j = 2 <;> simp [h]
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  rw [hsupp, Set.ncard_pair h02]

/-- Frequency support cardinality of `ZMod.zmodFourEvenIndicator` under `ZMod.dft` is $2$. -/
theorem ncard_support_dft_zmodFourEvenIndicator :
    (Function.support (𝓕 zmodFourEvenIndicator)).ncard = 2 := by
  have hval (k : ZMod 4) : 𝓕 zmodFourEvenIndicator k = 1 + stdAddChar (-(2 * k)) := by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have h01 : (0 : ZMod 4) ≠ 1 := by decide
    have h02 : (0 : ZMod 4) ≠ 2 := by decide
    have h03 : (0 : ZMod 4) ≠ 3 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    have h13 : (1 : ZMod 4) ≠ 3 := by decide
    have h23 : (2 : ZMod 4) ≠ 3 := by decide
    rw [dft_apply, huniv, Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp [h01.symm, h12, h03.symm, h23.symm]
  have hhalf : stdAddChar (2 : ZMod 4) = -1 := stdAddChar_half_period (h := 2) rfl
  have hsupp : Function.support (𝓕 zmodFourEvenIndicator) = ({0, 2} : Set (ZMod 4)) := by
    ext k
    rw [Function.mem_support, hval]
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    fin_cases k
    · change ¬(1 + stdAddChar (-(2 * (0 : ZMod 4))) = 0) ↔ (0 : ZMod 4) ∈ ({0, 2} : Set (ZMod 4))
      have h0 : -(2 * (0 : ZMod 4)) = 0 := by decide
      rw [h0, AddChar.map_zero_eq_one]
      norm_num
    · change ¬(1 + stdAddChar (-(2 * (1 : ZMod 4))) = 0) ↔ (1 : ZMod 4) ∈ ({0, 2} : Set (ZMod 4))
      have h2 : -(2 * (1 : ZMod 4)) = 2 := by decide
      rw [h2, hhalf]
      simp [h10, h12]
    · change ¬(1 + stdAddChar (-(2 * (2 : ZMod 4))) = 0) ↔ (2 : ZMod 4) ∈ ({0, 2} : Set (ZMod 4))
      have h0 : -(2 * (2 : ZMod 4)) = 0 := by decide
      rw [h0, AddChar.map_zero_eq_one]
      norm_num
    · change ¬(1 + stdAddChar (-(2 * (3 : ZMod 4))) = 0) ↔ (3 : ZMod 4) ∈ ({0, 2} : Set (ZMod 4))
      have h2 : -(2 * (3 : ZMod 4)) = 2 := by decide
      rw [h2, hhalf]
      simp [h30, h32]
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  rw [hsupp, Set.ncard_pair h02]

/-- Exact saturation of the cyclic Donoho–Stark bound on `ZMod 4`:
$|\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F} f)| = 4$. -/
theorem ncard_support_mul_ncard_support_dft_zmodFourEvenIndicator :
    (Function.support zmodFourEvenIndicator).ncard *
        (Function.support (𝓕 zmodFourEvenIndicator)).ncard = 4 := by
  rw [ncard_support_zmodFourEvenIndicator, ncard_support_dft_zmodFourEvenIndicator]

/-- Frequency support cardinality of `AddChar.zmodThreeTwoPoint` under `ZMod.dft` is $3$. -/
theorem ncard_support_dft_zmodThreeTwoPoint :
    (Function.support (𝓕 AddChar.zmodThreeTwoPoint)).ncard = 3 := by
  rw [ncard_support_dft_eq_addCharDft]
  exact AddChar.ncard_support_dft_zmodThreeTwoPoint

/-- Exact support product of `AddChar.zmodThreeTwoPoint` under `ZMod.dft`:
$|\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F} f)| = 6$. -/
theorem ncard_support_mul_ncard_support_dft_zmodThreeTwoPoint :
    (Function.support AddChar.zmodThreeTwoPoint).ncard *
        (Function.support (𝓕 AddChar.zmodThreeTwoPoint)).ncard = 6 := by
  rw [AddChar.ncard_support_zmodThreeTwoPoint, ncard_support_dft_zmodThreeTwoPoint]

/-- Strict non-saturation of the cyclic Donoho–Stark uncertainty bound on `ZMod 3`:
$3 < 6 = |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F} f)|$. -/
theorem lt_ncard_support_mul_ncard_support_dft_zmodThreeTwoPoint :
    3 < (Function.support AddChar.zmodThreeTwoPoint).ncard *
        (Function.support (𝓕 AddChar.zmodThreeTwoPoint)).ncard := by
  rw [ncard_support_mul_ncard_support_dft_zmodThreeTwoPoint]
  omega

end Witnesses

end ZMod
