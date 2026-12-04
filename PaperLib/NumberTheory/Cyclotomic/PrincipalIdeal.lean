module

public import PaperLib.NumberTheory.Cyclotomic.Trace
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.RingTheory.Cyclotomic.RingOfIntegers

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.Tactic.NormNum.Prime

/-!
# Conjugate-Paired Norms, Kummer's Unit Ratio, and Small-Conductor Principal Cyclotomic Rings

For conductors $e > 2$, the cyclotomic field $\mathbb{Q}(\zeta_e)$ is totally complex: complex
conjugation corresponds to the fixed-point-free involution $u \mapsto -u$ on
$(\mathbb{Z}/e\mathbb{Z})^\times$, pairing the Galois factors of `Algebra.norm ℤ` on
`TauCeti.Cyclotomic e` into positive squared complex moduli. Combining this norm positivity with
Kronecker's theorem (`PaperLib.NumberTheory.Cyclotomic.Trace`), reduction modulo $1 - \zeta_p$,
and Galois Minkowski class-group bounds yields:

1. **Star action, computable norm formula, conjugate-paired norm positivity, and unit norm $+1$**:
   for $e \ne 0$, `unitRingEquiv (-1)` is `star`, `Algebra.norm ℤ x` equals the constant coordinate
   of the coprime Horner product (`norm_eq_coeff_zero_prod_evalCoeffs`), `IsUnit x` holds iff
   `IsUnit (Algebra.norm ℤ x)` (`isUnit_iff_isUnit_norm`), and
   `IsPrimitiveRoot.cyclotomicEquivRingOfIntegers` intertwines `unitRingEquiv` and `star` with
   `IsCyclotomicExtension.Rat.galEquivZMod`. For $e > 2$, every nonzero $x$ satisfies
   `0 < Algebra.norm ℤ x` (`norm_pos_of_two_lt`,
   `PaperLib.IsCyclotomicExtension.Rat.norm_int_pos_of_two_lt`) and every unit has norm $1$
   (`norm_units_eq_one_of_two_lt`,
   `PaperLib.IsCyclotomicExtension.Rat.norm_units_eq_one_of_two_lt`), whereas at $e = 2$ one has
   `Algebra.norm ℤ (-1 : Cyclotomic 2) = -1` (`norm_neg_one_two`).
2. **Kummer's unit-conjugate ratio lemma**: across all conductors $e \in \mathbb{N}$,
   $1 - \zeta_e$ divides $x - \overline{x}$ (`one_sub_zeta_dvd_sub_star`). At every odd prime $p$
   (and at $p = 2$, hence all primes $p$), every unit $u \in (\mathrm{Cyclotomic}\; p)^\times$
   satisfies $u = \zeta_p^k \, \overline{u}$ for a unique $k < p$
   (`existsUnique_eq_zeta_pow_mul_star_of_odd_prime`,
   `existsUnique_eq_zeta_pow_mul_star_of_prime`, and the $\mathcal{O}_K$ counterparts
   `PaperLib.IsCyclotomicExtension.Rat.existsUnique_unit_eq_zeta_pow_mul_conj_of_odd_prime` and
   `PaperLib.IsCyclotomicExtension.Rat.existsUnique_unit_eq_zeta_pow_mul_conj_of_prime`),
   contrasted with unit/non-unit benchmarks in `Cyclotomic 7` and composite failure at conductor
   $15$.
3. **Principal ideal domain structure and class number one at $p = 7$ and $p = 11$**: using Galois
   Minkowski bounds ($M_K < 5$ at $p = 7$; $M_K < 59$ at $p = 11$) together with residual orders
   and the explicit norm-$23$ prime generator $1 + \zeta_{11} + \zeta_{11}^3 \in
   \mathrm{Cyclotomic}\; 11$ (`norm_one_add_zeta_add_zeta_cube_eleven`), we establish
   `PaperLib.IsCyclotomicExtension.Rat.seven_pid`,
   `PaperLib.IsCyclotomicExtension.Rat.classNumber_seven_eq_one`,
   `PaperLib.IsCyclotomicExtension.Rat.eleven_pid`,
   `PaperLib.IsCyclotomicExtension.Rat.classNumber_eleven_eq_one`, and `IsPrincipalIdealRing`
   instances on `Cyclotomic 3`, `Cyclotomic 5`, `Cyclotomic 7`, and `Cyclotomic 11`.

## Main declarations

- `PaperLib.Cyclotomic.unitRingEquiv_neg_one`, `PaperLib.Cyclotomic.unitRingEquiv_neg`,
  `PaperLib.Cyclotomic.unitRingEquiv_star`,
  `PaperLib.Cyclotomic.norm_eq_coeff_zero_prod_evalCoeffs`,
  `PaperLib.Cyclotomic.isUnit_iff_isUnit_norm`,
  `PaperLib.IsPrimitiveRoot.cyclotomicEquivRingOfIntegers_unitRingEquiv`,
  `PaperLib.IsPrimitiveRoot.cyclotomicEquivRingOfIntegers_star`: Galois conjugation compatibility,
  computable $\mathbb{Z}$-norm product, unit norm characterization, and $\mathcal{O}_K$
  equivariance.
- `PaperLib.Cyclotomic.intCast_norm_real_of_two_lt`, `PaperLib.Cyclotomic.norm_pos_of_two_lt`,
  `PaperLib.Cyclotomic.norm_nonneg_of_two_lt`,
  `PaperLib.Cyclotomic.isUnit_iff_norm_eq_one_of_two_lt`,
  `PaperLib.Cyclotomic.norm_units_eq_one_of_two_lt`,
  `PaperLib.IsCyclotomicExtension.Rat.norm_int_pos_of_two_lt`,
  `PaperLib.IsCyclotomicExtension.Rat.norm_int_nonneg_of_two_lt`,
  `PaperLib.IsCyclotomicExtension.Rat.norm_units_eq_one_of_two_lt`,
  `PaperLib.Cyclotomic.norm_neg_one_two`: conjugate-paired $\mathbb{Z}$-norm positivity, unit norm
  $+1$ for $e > 2$, and conductor-$2$ sharpness witness.
- `PaperLib.Cyclotomic.one_sub_zeta_dvd_sub_star`,
  `PaperLib.IsPrimitiveRoot.one_sub_toInteger_dvd_sub_conj`,
  `PaperLib.IsCyclotomicExtension.Rat.one_sub_zeta_dvd_sub_conj`,
  `PaperLib.Cyclotomic.norm_one_sub_zeta_of_odd_prime`,
  `PaperLib.Cyclotomic.norm_one_sub_zeta_of_prime`,
  `PaperLib.Cyclotomic.one_sub_zeta_not_dvd_two_of_odd_prime`,
  `PaperLib.Cyclotomic.existsUnique_eq_zeta_pow_mul_star_of_odd_prime`,
  `PaperLib.Cyclotomic.existsUnique_eq_zeta_pow_mul_star_of_prime`,
  `PaperLib.IsPrimitiveRoot.existsUnique_unit_eq_toInteger_pow_mul_conj_of_odd_prime`,
  `PaperLib.IsPrimitiveRoot.existsUnique_unit_eq_toInteger_pow_mul_conj_of_prime`,
  `PaperLib.IsCyclotomicExtension.Rat.existsUnique_unit_eq_zeta_pow_mul_conj_of_odd_prime`,
  `PaperLib.IsCyclotomicExtension.Rat.existsUnique_unit_eq_zeta_pow_mul_conj_of_prime`: congruence
  with `star` modulo $1 - \zeta_e$ and Kummer's unit-conjugate ratio theorem.
- `PaperLib.Cyclotomic.isUnit_one_add_zeta_seven`, `PaperLib.Cyclotomic.norm_one_add_zeta_seven`,
  `PaperLib.Cyclotomic.one_add_zeta_seven_eq_zeta_mul_star`,
  `PaperLib.Cyclotomic.one_add_two_zeta_seven_ne_zero`,
  `PaperLib.Cyclotomic.norm_one_add_two_zeta_seven`,
  `PaperLib.Cyclotomic.not_isUnit_one_add_two_zeta_seven`,
  `PaperLib.Cyclotomic.one_add_two_zeta_seven_ne_zeta_pow_mul_star`,
  `PaperLib.Cyclotomic.norm_one_sub_zeta_fifteen`,
  `PaperLib.Cyclotomic.isUnit_one_sub_zeta_fifteen`,
  `PaperLib.Cyclotomic.one_sub_zeta_fifteen_eq_neg_zeta_mul_star`,
  `PaperLib.Cyclotomic.one_sub_zeta_fifteen_ne_zeta_pow_mul_star`: positive and negative Kummer
  ratio benchmarks at $p = 7$ and $e = 15$.
- `PaperLib.Cyclotomic.isPrincipalIdealRing_iff_ringOfIntegers`,
  `PaperLib.Cyclotomic.isPrincipalIdealRing_iff_classNumber_eq_one`,
  `PaperLib.Cyclotomic.instIsPrincipalIdealRingThree`,
  `PaperLib.Cyclotomic.instIsPrincipalIdealRingFive`,
  `PaperLib.IsCyclotomicExtension.Rat.seven_pid`,
  `PaperLib.IsCyclotomicExtension.Rat.classNumber_seven_eq_one`,
  `PaperLib.Cyclotomic.instIsPrincipalIdealRingSeven`,
  `PaperLib.Cyclotomic.norm_one_add_zeta_add_zeta_cube_eleven`,
  `PaperLib.IsCyclotomicExtension.Rat.eleven_pid`,
  `PaperLib.IsCyclotomicExtension.Rat.classNumber_eleven_eq_one`,
  `PaperLib.Cyclotomic.instIsPrincipalIdealRingEleven`: PID and class-number-one theorems at small
  prime conductors.

## References

- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, 1997, `doi:10.1007/978-1-4612-1934-7`.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer, 1999, `doi:10.1007/978-3-662-03983-0`.
- W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer
  Monographs in Mathematics, Springer, 2004, `doi:10.1007/978-3-662-07001-7`.
-/

public section

open NumberField Polynomial
open scoped NumberField PaperLib.Cyclotomic
open TauCeti (Cyclotomic)
open TauCeti.Cyclotomic

/-! ## 1. Galois conjugation, computable norm product, and conjugate-paired norm positivity -/

namespace PaperLib.Cyclotomic

private lemma zeta_pow_eq_of_modEq_aux {e m n : ℕ} (hmn : m ≡ n [MOD e]) :
    zeta e ^ m = zeta e ^ n := by
  have hmod (k : ℕ) : zeta e ^ k = zeta e ^ (k % e) := by
    conv_lhs => rw [← Nat.div_add_mod k e]
    rw [pow_add, pow_mul, zeta_pow_self, one_pow, one_mul]
  rw [hmod m, hmod n, hmn]

private lemma sum_range_zeta_pow_eq_zero_of_prime {p : ℕ} (hp : p.Prime) :
    ∑ i ∈ Finset.range p, zeta p ^ i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := eval₂_cyclotomic_zeta p
  rw [Polynomial.cyclotomic_prime, ← Polynomial.coe_eval₂RingHom, map_sum] at h
  simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow] using h

section GaloisNormGeneral

variable {e : ℕ} [NeZero e]

/-- For `e ≠ 0`, the unit `-1 : (ZMod e)ˣ` acts on `Cyclotomic e` as `star`. -/
@[simp, grind =]
theorem unitRingEquiv_neg_one (x : Cyclotomic e) :
    unitRingEquiv (-1 : (ZMod e)ˣ) x = star x := by
  have hmod : ((-1 : (ZMod e)ˣ) : ZMod e).val ≡ e - 1 [MOD e] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Units.val_neg, Units.val_one,
      Nat.cast_sub (NeZero.pos e), ZMod.natCast_self, zero_sub, Nat.cast_one]
  refine DFunLike.congr_fun
    (ringHom_ext (g₁ := (unitRingEquiv (-1 : (ZMod e)ˣ)).toRingHom)
      (g₂ := starRingEnd (Cyclotomic e)) ?_) x
  change unitRingEquiv (-1 : (ZMod e)ˣ) (zeta e) = star (zeta e)
  rw [unitRingEquiv_zeta, star_zeta]
  exact zeta_pow_eq_of_modEq_aux hmod

/-- For `e ≠ 0`, negating `u : (ZMod e)ˣ` composes `unitRingEquiv u` with `star`. -/
theorem unitRingEquiv_neg (u : (ZMod e)ˣ) (x : Cyclotomic e) :
    unitRingEquiv (-u) x = star (unitRingEquiv u x) := by
  rw [(neg_one_mul u).symm, unitRingEquiv_mul, RingAut.mul_apply, unitRingEquiv_neg_one]

/-- For `e ≠ 0`, `unitRingEquiv u` commutes with `star`. -/
theorem unitRingEquiv_star (u : (ZMod e)ˣ) (x : Cyclotomic e) :
    unitRingEquiv u (star x) = star (unitRingEquiv u x) := by
  rw [← unitRingEquiv_neg_one x, ← RingAut.mul_apply, ← unitRingEquiv_mul, mul_comm u (-1),
    neg_one_mul u, unitRingEquiv_neg]

private lemma prod_filter_coprime_evalCoeffs_eq_norm (x : Cyclotomic e) :
    ∏ k ∈ (Finset.range e).filter e.Coprime,
      evalCoeffs (Int.castRingHom (Cyclotomic e)) (zeta e ^ k) x =
      (Algebra.norm ℤ x : Cyclotomic e) := by
  have himg :
      (Finset.univ : Finset (ZMod e)ˣ).image (fun u : (ZMod e)ˣ ↦ (u : ZMod e).val) =
        (Finset.range e).filter e.Coprime := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨ZMod.val_lt (u : ZMod e), (ZMod.val_coe_unit_coprime u).symm⟩,
      fun ⟨hk_lt, hk_cop⟩ ↦ ⟨ZMod.unitOfCoprime k hk_cop.symm, ?_⟩⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
  have hinj : Set.InjOn (fun u : (ZMod e)ˣ ↦ (u : ZMod e).val) ↑(Finset.univ : Finset (ZMod e)ˣ) :=
    fun u _ v _ huv ↦ Units.ext (ZMod.val_injective e huv)
  rw [← himg, Finset.prod_image hinj, ← prod_unitRingEquiv_eq_norm]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [unitRingEquiv_apply, powRingHom_apply]

/-- Computable Galois product formula for `Algebra.norm ℤ` on `Cyclotomic e` (`e ≠ 0`): the `ℤ`-norm
equals the `0`-th coordinate of the product of Horner evaluations `evalCoeffs` at `zeta e ^ k` over
`0 ≤ k < e` coprime to `e`. -/
theorem norm_eq_coeff_zero_prod_evalCoeffs (x : Cyclotomic e) :
    Algebra.norm ℤ x =
      (∏ k ∈ (Finset.range e).filter e.Coprime,
        evalCoeffs (Int.castRingHom (Cyclotomic e)) (zeta e ^ k) x).coeff 0 := by
  rw [prod_filter_coprime_evalCoeffs_eq_norm, coeff_intCast, ite_eq_left rfl]

/-- For `e ≠ 0`, an element `x : Cyclotomic e` is a unit if and only if its `ℤ`-norm is a unit in
`ℤ` (`±1`). -/
theorem isUnit_iff_isUnit_norm {x : Cyclotomic e} :
    IsUnit x ↔ IsUnit (Algebra.norm ℤ x) := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ IsUnit.of_mul_eq_one (Algebra.norm ℤ (↑u⁻¹ : Cyclotomic e))
    (by rw [← map_mul, Units.mul_inv, map_one]), fun hnorm ↦ ?_⟩
  have hcast : IsUnit (Algebra.norm ℤ x : Cyclotomic e) :=
    hnorm.map (Int.castRingHom (Cyclotomic e))
  rw [← prod_unitRingEquiv_eq_norm] at hcast
  have hdvd : x ∣ ∏ u : (ZMod e)ˣ, unitRingEquiv u x := by
    simpa only [unitRingEquiv_one, RingAut.one_apply] using
      Finset.dvd_prod_of_mem (fun u : (ZMod e)ˣ ↦ unitRingEquiv u x)
        (Finset.mem_univ (1 : (ZMod e)ˣ))
  exact isUnit_of_dvd_unit hdvd hcast

end GaloisNormGeneral

end PaperLib.Cyclotomic

namespace PaperLib.IsPrimitiveRoot

/-- For an `e`-th cyclotomic number field `K` (`e ≠ 0`) and any primitive `e`-th root `ζ : K`,
`hζ.cyclotomicEquivRingOfIntegers` intertwines `PaperLib.Cyclotomic.unitRingEquiv u` with the
Galois automorphism `(IsCyclotomicExtension.Rat.galEquivZMod e K).symm u` acting on `𝓞 K`. -/
theorem cyclotomicEquivRingOfIntegers_unitRingEquiv
    {e : ℕ} [NeZero e] {K : Type*} [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {e} ℚ K] {ζ : K} (hζ : _root_.IsPrimitiveRoot ζ e)
    (u : (ZMod e)ˣ) (x : TauCeti.Cyclotomic e) :
    hζ.cyclotomicEquivRingOfIntegers (PaperLib.Cyclotomic.unitRingEquiv u x) =
      (IsCyclotomicExtension.Rat.galEquivZMod e K).symm u •
        hζ.cyclotomicEquivRingOfIntegers x := by
  let σ : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod e K).symm u
  let g₁ : TauCeti.Cyclotomic e →+* 𝓞 K :=
    hζ.cyclotomicEquivRingOfIntegers.toRingHom.comp
      (PaperLib.Cyclotomic.unitRingEquiv u).toRingHom
  let g₂ : TauCeti.Cyclotomic e →+* 𝓞 K :=
    (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ).comp
      hζ.cyclotomicEquivRingOfIntegers.toRingHom
  refine DFunLike.congr_fun (TauCeti.Cyclotomic.ringHom_ext (g₁ := g₁) (g₂ := g₂) ?_) x
  change hζ.cyclotomicEquivRingOfIntegers
      (PaperLib.Cyclotomic.unitRingEquiv u (TauCeti.Cyclotomic.zeta e)) =
    σ • hζ.cyclotomicEquivRingOfIntegers (TauCeti.Cyclotomic.zeta e)
  rw [PaperLib.Cyclotomic.unitRingEquiv_zeta, map_pow, hζ.cyclotomicEquivRingOfIntegers_zeta,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq e K σ
      hζ.toInteger_isPrimitiveRoot.pow_eq_one, MulEquiv.apply_symm_apply]

/-- For an `e`-th cyclotomic number field `K` (`e ≠ 0`) and any primitive `e`-th root `ζ : K`,
`hζ.cyclotomicEquivRingOfIntegers` intertwines `star` on `TauCeti.Cyclotomic e` with the complex
conjugation automorphism `(IsCyclotomicExtension.Rat.galEquivZMod e K).symm (-1)` on `𝓞 K`. -/
theorem cyclotomicEquivRingOfIntegers_star
    {e : ℕ} [NeZero e] {K : Type*} [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {e} ℚ K] {ζ : K} (hζ : _root_.IsPrimitiveRoot ζ e)
    (x : TauCeti.Cyclotomic e) :
    hζ.cyclotomicEquivRingOfIntegers (star x) =
      (IsCyclotomicExtension.Rat.galEquivZMod e K).symm (-1) •
        hζ.cyclotomicEquivRingOfIntegers x := by
  rw [← PaperLib.Cyclotomic.unitRingEquiv_neg_one,
    PaperLib.IsPrimitiveRoot.cyclotomicEquivRingOfIntegers_unitRingEquiv hζ (-1) x]

end PaperLib.IsPrimitiveRoot

namespace PaperLib.Cyclotomic

section NormPositivity

private lemma unit_ne_neg_of_two_lt {e : ℕ} (he : 2 < e) (u : (ZMod e)ˣ) : u ≠ -u := by
  intro h
  have h2u : ((2 : ℕ) : ZMod e) * (u : ZMod e) = 0 := by
    calc
      ((2 : ℕ) : ZMod e) * (u : ZMod e) = (u : ZMod e) + (u : ZMod e) := two_mul (u : ZMod e)
      _ = (u : ZMod e) + -(u : ZMod e) := by conv_rhs => rw [← Units.val_neg, ← h]
      _ = 0 := add_neg_cancel (u : ZMod e)
  have h2 : ((2 : ℕ) : ZMod e) = 0 := by
    calc
      ((2 : ℕ) : ZMod e) = ((2 : ℕ) : ZMod e) * ((u : ZMod e) * (u⁻¹ : (ZMod e)ˣ)) := by simp
      _ = (((2 : ℕ) : ZMod e) * (u : ZMod e)) * (u⁻¹ : (ZMod e)ˣ) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [h2u, zero_mul]
  have hle : e ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 e).mp h2)
  omega

/-- For `e > 2`, partitioning `(ZMod e)ˣ` into conjugate pairs expresses `Algebra.norm ℤ x` in `ℝ`
as the product of `‖complexEmbedding (unitRingEquiv u x)‖ ^ 2` over the half-system
`{u : (ZMod e)ˣ | (u : ZMod e).val < ((-u : (ZMod e)ˣ) : ZMod e).val}`. -/
theorem intCast_norm_real_of_two_lt {e : ℕ} [NeZero e] (he : 2 < e) (x : Cyclotomic e) :
    (Algebra.norm ℤ x : ℝ) =
      ∏ u ∈ Finset.univ.filter
          (fun u : (ZMod e)ˣ ↦ (u : ZMod e).val < ((-u : (ZMod e)ˣ) : ZMod e).val),
        ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2 := by
  set Splus : Finset (ZMod e)ˣ :=
    Finset.univ.filter fun u : (ZMod e)ˣ ↦ (u : ZMod e).val < ((-u : (ZMod e)ˣ) : ZMod e).val
  set Sminus : Finset (ZMod e)ˣ := Splus.image (-·)
  have hdisj : Disjoint Splus Sminus := by
    rw [Finset.disjoint_left]
    intro u hu_plus hu_minus
    obtain ⟨v, hv_plus, rfl⟩ := Finset.mem_image.mp hu_minus
    simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at hu_plus hv_plus
    exact lt_asymm hu_plus hv_plus
  have hunion : Splus ∪ Sminus = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hne : (u : ZMod e).val ≠ ((-u : (ZMod e)ˣ) : ZMod e).val := fun hval ↦
      unit_ne_neg_of_two_lt he u (Units.ext (ZMod.val_injective e hval))
    rcases lt_trichotomy (u : ZMod e).val ((-u : (ZMod e)ˣ) : ZMod e).val with hlt | heq | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
    · exact (hne heq).elim
    · refine Or.inr (Finset.mem_image.mpr ⟨-u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ (-u), by rwa [neg_neg]⟩, neg_neg u⟩)
  have hc : (Algebra.norm ℤ x : ℂ) =
      ((∏ u ∈ Splus, ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [intCast_norm_complex, ← hunion, Finset.prod_union hdisj,
      Finset.prod_image (fun u _ v _ huv ↦ neg_injective huv), ← Finset.prod_mul_distrib,
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [unitRingEquiv_neg, complexEmbedding_star, ← starRingEnd_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  simpa only [Complex.intCast_re, Complex.ofReal_re] using congrArg Complex.re hc

/-- **Strict positivity of the cyclotomic `ℤ`-norm for `e > 2`.** Every nonzero element of
`Cyclotomic e` (`2 < e`) has strictly positive `ℤ`-norm. -/
theorem norm_pos_of_two_lt {e : ℕ} (he : 2 < e) {x : Cyclotomic e} (hx : x ≠ 0) :
    0 < Algebra.norm ℤ x := by
  have : NeZero e := ⟨by omega⟩
  have hreal : (0 : ℝ) < (Algebra.norm ℤ x : ℝ) := by
    rw [intCast_norm_real_of_two_lt he x]
    refine Finset.prod_pos fun u _ ↦ ?_
    have hux : unitRingEquiv u x ≠ 0 :=
      (unitRingEquiv u).injective.ne hx |>.trans_eq (map_zero _)
    have hcx : complexEmbedding (unitRingEquiv u x) ≠ 0 :=
      complexEmbedding_injective.ne hux |>.trans_eq (map_zero _)
    exact sq_pos_of_pos (norm_pos_iff.mpr hcx)
  exact_mod_cast hreal

/-- Every element of `Cyclotomic e` (`2 < e`) has nonnegative `ℤ`-norm. -/
theorem norm_nonneg_of_two_lt {e : ℕ} (he : 2 < e) (x : Cyclotomic e) :
    0 ≤ Algebra.norm ℤ x := by
  have : NeZero e := ⟨by omega⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_eq_zero_iff.mpr rfl]
  · exact (norm_pos_of_two_lt he hx).le

/-- For `2 < e`, an element `x : Cyclotomic e` is a unit if and only if `Algebra.norm ℤ x = 1`. -/
theorem isUnit_iff_norm_eq_one_of_two_lt {e : ℕ} (he : 2 < e) {x : Cyclotomic e} :
    IsUnit x ↔ Algebra.norm ℤ x = 1 := by
  have : NeZero e := ⟨by omega⟩
  rw [isUnit_iff_isUnit_norm, Int.isUnit_iff]
  refine ⟨?_, Or.inl⟩
  rintro (h1 | hneg1)
  · exact h1
  · linarith [norm_nonneg_of_two_lt he x]

/-- Every unit `u : (Cyclotomic e)ˣ` (`2 < e`) has `ℤ`-norm equal to `1`. -/
theorem norm_units_eq_one_of_two_lt {e : ℕ} (he : 2 < e) (u : (Cyclotomic e)ˣ) :
    Algebra.norm ℤ (u : Cyclotomic e) = 1 :=
  (isUnit_iff_norm_eq_one_of_two_lt he).mp u.isUnit

/-- Sharpness witness at conductor `2`: `-1 : Cyclotomic 2` is a nonzero unit with `ℤ`-norm `-1`,
showing that `2 < e` is sharp in `norm_pos_of_two_lt` and `norm_units_eq_one_of_two_lt`. -/
theorem norm_neg_one_two : Algebra.norm ℤ (-1 : Cyclotomic 2) = -1 := by
  rw [show (-1 : Cyclotomic 2) = algebraMap ℤ (Cyclotomic 2) (-1) by simp,
    Algebra.norm_algebraMap, finrank_int]
  decide

end NormPositivity

end PaperLib.Cyclotomic

namespace PaperLib.IsCyclotomicExtension.Rat

section NormPositivity

variable {e : ℕ} {K : Type*} [Field K] [NumberField K] [_root_.IsCyclotomicExtension {e} ℚ K]

/-- Every nonzero algebraic integer `x : 𝓞 K` in an `e`-th cyclotomic extension `K / ℚ` with
`2 < e` has strictly positive `ℤ`-norm. -/
theorem norm_int_pos_of_two_lt (he : 2 < e) {x : 𝓞 K} (hx : x ≠ 0) :
    0 < Algebra.norm ℤ x := by
  have : NeZero e := ⟨by omega⟩
  let E := (_root_.IsCyclotomicExtension.zeta_spec e ℚ K).cyclotomicEquivRingOfIntegers
  have hnm : Algebra.norm ℤ (E.symm x) = Algebra.norm ℤ x :=
    Algebra.norm_eq_of_algEquiv E.symm.toIntAlgEquiv x
  rw [← hnm]
  exact PaperLib.Cyclotomic.norm_pos_of_two_lt he
    (E.symm.injective.ne hx |>.trans_eq (map_zero _))

/-- Every algebraic integer `x : 𝓞 K` in an `e`-th cyclotomic extension `K / ℚ` with `2 < e` has
nonnegative `ℤ`-norm. -/
theorem norm_int_nonneg_of_two_lt (he : 2 < e) (x : 𝓞 K) :
    0 ≤ Algebra.norm ℤ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (norm_int_pos_of_two_lt he hx).le

/-- Every unit `u : (𝓞 K)ˣ` in an `e`-th cyclotomic extension `K / ℚ` with `2 < e` has `ℤ`-norm
equal to `1`. -/
theorem norm_units_eq_one_of_two_lt (he : 2 < e) (u : (𝓞 K)ˣ) :
    Algebra.norm ℤ (u : 𝓞 K) = 1 := by
  have : NeZero e := ⟨by omega⟩
  let E := (_root_.IsCyclotomicExtension.zeta_spec e ℚ K).cyclotomicEquivRingOfIntegers
  let v : (TauCeti.Cyclotomic e)ˣ := Units.map E.symm.toRingHom.toMonoidHom u
  have hnm : Algebra.norm ℤ (v : TauCeti.Cyclotomic e) = Algebra.norm ℤ (u : 𝓞 K) :=
    Algebra.norm_eq_of_algEquiv E.symm.toIntAlgEquiv (u : 𝓞 K)
  exact hnm ▸ PaperLib.Cyclotomic.norm_units_eq_one_of_two_lt he v

end NormPositivity

end PaperLib.IsCyclotomicExtension.Rat

/-! ## 2. Kummer's unit-conjugate ratio lemma and sharpness witnesses -/

namespace PaperLib.Cyclotomic

section KummerUnitRatio

/-- Across all conductors `e : ℕ` (including `e = 0`), `1 - zeta e` divides `x - star x` for every
`x : Cyclotomic e`. -/
theorem one_sub_zeta_dvd_sub_star {e : ℕ} (x : Cyclotomic e) :
    1 - zeta e ∣ x - star x := by
  let I : Ideal (Cyclotomic e) := Ideal.span {1 - zeta e}
  let q : Cyclotomic e →+* Cyclotomic e ⧸ I := Ideal.Quotient.mk I
  have hζ : q (zeta e) = 1 := by
    have h0 : q (1 - zeta e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0.symm
  have hcomp : q = q.comp (starRingEnd (Cyclotomic e)) :=
    ringHom_ext (by rw [RingHom.comp_apply, starRingEnd_apply, star_zeta, map_pow, hζ, one_pow])
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change q (x - star x) = 0
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun hcomp x

/-- At any odd prime conductor `p`, the uniformizer `1 - zeta p : Cyclotomic p` has `ℤ`-norm `p`. -/
theorem norm_one_sub_zeta_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Algebra.norm ℤ (1 - zeta p) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have h2lt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  let K := CyclotomicField p ℚ
  have : _root_.IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hζ := _root_.IsCyclotomicExtension.zeta_spec p ℚ K
  let E := hζ.cyclotomicEquivRingOfIntegers
  have hnm_eq : Algebra.norm ℤ (E (zeta p - 1)) = Algebra.norm ℤ (zeta p - 1) :=
    Algebra.norm_eq_of_algEquiv E.toIntAlgEquiv (zeta p - 1)
  have hnm_sub : Algebra.norm ℤ (zeta p - 1) = p := by
    rw [← hnm_eq, map_sub, hζ.cyclotomicEquivRingOfIntegers_zeta, map_one,
      hζ.norm_toInteger_sub_one_of_prime_ne_two' hp2]
  have hneg : (1 - zeta p : Cyclotomic p) =
      ((-1 : (Cyclotomic p)ˣ) : Cyclotomic p) * (zeta p - 1) := by
    rw [Units.val_neg, Units.val_one]; ring
  rw [hneg, map_mul, norm_units_eq_one_of_two_lt h2lt (-1 : (Cyclotomic p)ˣ), one_mul, hnm_sub]

/-- At any prime conductor `p` (including `p = 2`), the uniformizer `1 - zeta p : Cyclotomic p` has
`ℤ`-norm `p`. -/
theorem norm_one_sub_zeta_of_prime {p : ℕ} (hp : p.Prime) :
    Algebra.norm ℤ (1 - zeta p) = p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hsum : (1 : Cyclotomic 2) + zeta 2 = 0 := by
      have h := sum_range_zeta_pow_eq_zero_of_prime hp
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        using h
    have h2 : (1 - zeta 2 : Cyclotomic 2) = algebraMap ℤ (Cyclotomic 2) 2 := by
      rw [map_ofNat]
      linear_combination -hsum
    rw [h2, Algebra.norm_algebraMap, finrank_int]
    decide
  · exact norm_one_sub_zeta_of_odd_prime hp hp2

/-- At any odd prime conductor `p`, `1 - zeta p` does not divide `2` in `Cyclotomic p`. -/
theorem one_sub_zeta_not_dvd_two_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ((1 - zeta p : Cyclotomic p) ∣ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2lt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  let K := CyclotomicField p ℚ
  have : _root_.IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hζ := _root_.IsCyclotomicExtension.zeta_spec p ℚ K
  let E := hζ.cyclotomicEquivRingOfIntegers
  rintro ⟨c, hc⟩
  have hdvdK : hζ.toInteger - 1 ∣ (2 : 𝓞 K) := by
    refine ⟨-E c, ?_⟩
    have hE := congrArg E hc
    rw [map_ofNat, map_mul, map_sub, map_one, hζ.cyclotomicEquivRingOfIntegers_zeta] at hE
    linear_combination hE
  exact _root_.IsCyclotomicExtension.Rat.two_notMem_span_zeta_sub_one' p hζ h2lt
    (Ideal.mem_span_singleton.mpr hdvdK)

private lemma unit_mul_inv_star_mem_unitary {e : ℕ} (u : (Cyclotomic e)ˣ) :
    let v : (Cyclotomic e)ˣ :=
      Units.map (starRingAut : Cyclotomic e ≃+* Cyclotomic e).toRingHom.toMonoidHom u
    ((u * v⁻¹ : (Cyclotomic e)ˣ) : Cyclotomic e) ∈ unitary (Cyclotomic e) := by
  intro v
  have hv_val : (v : Cyclotomic e) = star (u : Cyclotomic e) := rfl
  have hstar_inv : star (↑v⁻¹ : Cyclotomic e) * (u : Cyclotomic e) = 1 := by
    have hmul := congrArg (star : Cyclotomic e → Cyclotomic e) (Units.mul_inv v)
    rwa [star_mul, hv_val, star_star, star_one] at hmul
  rw [mem_unitary_iff_star_mul_self, Units.val_mul, star_mul]
  calc
    (star (↑v⁻¹ : Cyclotomic e) * star (u : Cyclotomic e)) * ((u : Cyclotomic e) * ↑v⁻¹)
      = (star (↑v⁻¹ : Cyclotomic e) * (u : Cyclotomic e)) * ((v : Cyclotomic e) * ↑v⁻¹) := by
          rw [hv_val]; ring
    _ = 1 * 1 := by rw [hstar_inv, Units.mul_inv]
    _ = 1 := mul_one 1

/-- **Kummer's unit-conjugate ratio lemma** at odd prime conductors: for every odd prime `p` and
every unit `u : (Cyclotomic p)ˣ`, there exists a unique `k < p` such that
`(u : Cyclotomic p) = zeta p ^ k * star (u : Cyclotomic p)`. -/
theorem existsUnique_eq_zeta_pow_mul_star_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (u : (Cyclotomic p)ˣ) :
    ∃! k : ℕ, k < p ∧ (u : Cyclotomic p) = zeta p ^ k * star (u : Cyclotomic p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let v : (Cyclotomic p)ˣ :=
    Units.map (starRingAut : Cyclotomic p ≃+* Cyclotomic p).toRingHom.toMonoidHom u
  have hv_val : (v : Cyclotomic p) = star (u : Cyclotomic p) := rfl
  let w : Cyclotomic p := ↑(u * v⁻¹)
  have hw_mul : w * star (u : Cyclotomic p) = (u : Cyclotomic p) := by
    change (u : Cyclotomic p) * ↑v⁻¹ * (v : Cyclotomic p) = (u : Cyclotomic p)
    rw [mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨k, hk_lt, hpos | hneg⟩ :=
    ((kronecker_tfae w).out 3 2).mp (unit_mul_inv_star_mem_unitary u)
  · refine ⟨k, ⟨hk_lt, by rw [← hpos, hw_mul]⟩, fun m ⟨hm_lt, hm_eq⟩ ↦ ?_⟩
    refine (isPrimitiveRoot_zeta p).pow_inj hm_lt hk_lt (v.isUnit.mul_right_cancel ?_)
    rw [hv_val, ← hm_eq, ← hpos, hw_mul]
  · exfalso
    have hu_neg : (u : Cyclotomic p) = -zeta p ^ k * star (u : Cyclotomic p) := by
      rw [← hneg, hw_mul]
    have h2u : 2 * (u : Cyclotomic p) =
        ((u : Cyclotomic p) - star (u : Cyclotomic p)) +
          (1 - zeta p ^ k) * star (u : Cyclotomic p) := by
      calc
        2 * (u : Cyclotomic p) = (u : Cyclotomic p) + (u : Cyclotomic p) := two_mul _
        _ = (u : Cyclotomic p) + (-zeta p ^ k * star (u : Cyclotomic p)) := by
            conv_lhs => rhs; rw [hu_neg]
        _ = ((u : Cyclotomic p) - star (u : Cyclotomic p)) +
              (1 - zeta p ^ k) * star (u : Cyclotomic p) := by ring
    have hdvd_pow : 1 - zeta p ∣ 1 - zeta p ^ k := by
      simpa only [one_pow] using sub_dvd_pow_sub_pow (1 : Cyclotomic p) (zeta p) k
    have hdvd_2u : 1 - zeta p ∣ 2 * (u : Cyclotomic p) :=
      h2u ▸ dvd_add (one_sub_zeta_dvd_sub_star _) (dvd_mul_of_dvd_left hdvd_pow _)
    exact one_sub_zeta_not_dvd_two_of_odd_prime hp hp2 ((IsUnit.dvd_mul_right u.isUnit).mp hdvd_2u)

/-- Prime-conductor unit-conjugate ratio theorem across all primes `p` (both `p = 2` and odd primes
`p ≠ 2`): every `u : (Cyclotomic p)ˣ` satisfies
`(u : Cyclotomic p) = zeta p ^ k * star (u : Cyclotomic p)` for a unique `k < p`. -/
theorem existsUnique_eq_zeta_pow_mul_star_of_prime {p : ℕ} (hp : p.Prime)
    (u : (Cyclotomic p)ˣ) :
    ∃! k : ℕ, k < p ∧ (u : Cyclotomic p) = zeta p ^ k * star (u : Cyclotomic p) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · let v : (Cyclotomic 2)ˣ :=
      Units.map (starRingAut : Cyclotomic 2 ≃+* Cyclotomic 2).toRingHom.toMonoidHom u
    have hv_val : (v : Cyclotomic 2) = star (u : Cyclotomic 2) := rfl
    let w : Cyclotomic 2 := ↑(u * v⁻¹)
    have hw_mul : w * star (u : Cyclotomic 2) = (u : Cyclotomic 2) := by
      change (u : Cyclotomic 2) * ↑v⁻¹ * (v : Cyclotomic 2) = (u : Cyclotomic 2)
      rw [mul_assoc, Units.inv_mul, mul_one]
    obtain ⟨k, hk_lt, hk_eq⟩ :=
      (mem_unitary_iff_exists_zeta_pow_of_even (e := 2) even_two).mp
        (unit_mul_inv_star_mem_unitary u)
    refine ⟨k, ⟨hk_lt, by rw [← hk_eq, hw_mul]⟩, fun m ⟨hm_lt, hm_eq⟩ ↦ ?_⟩
    refine (isPrimitiveRoot_zeta 2).pow_inj hm_lt hk_lt (v.isUnit.mul_right_cancel ?_)
    rw [hv_val, ← hm_eq, ← hk_eq, hw_mul]
  · exact existsUnique_eq_zeta_pow_mul_star_of_odd_prime hp hp2 u

end KummerUnitRatio

end PaperLib.Cyclotomic

namespace PaperLib.IsCyclotomicExtension.Rat

section KummerUnitRatio

open _root_.IsCyclotomicExtension.Rat (galEquivZMod)

/-- In the ring of integers `𝓞 K` of any `e`-th cyclotomic extension `K / ℚ` (`e ≠ 0`),
`1 - (zeta_spec e ℚ K).toInteger` divides `x - (galEquivZMod e K).symm (-1) • x` for every
`x : 𝓞 K`. -/
theorem one_sub_zeta_dvd_sub_conj {e : ℕ} [NeZero e] {K : Type*} [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {e} ℚ K] (x : 𝓞 K) :
    1 - (_root_.IsCyclotomicExtension.zeta_spec e ℚ K).toInteger ∣
      x - (galEquivZMod e K).symm (-1) • x := by
  have hζ := _root_.IsCyclotomicExtension.zeta_spec e ℚ K
  let E := hζ.cyclotomicEquivRingOfIntegers
  obtain ⟨c, hc⟩ := PaperLib.Cyclotomic.one_sub_zeta_dvd_sub_star (E.symm x)
  refine ⟨E c, ?_⟩
  have hE := congrArg E hc
  rw [map_sub, PaperLib.IsPrimitiveRoot.cyclotomicEquivRingOfIntegers_star hζ,
    E.apply_symm_apply, map_mul, map_sub, map_one, hζ.cyclotomicEquivRingOfIntegers_zeta] at hE
  exact hE

/-- **Kummer's unit-conjugate ratio lemma** in `𝓞 K` for an odd prime conductor `p`: every unit
`u : (𝓞 K)ˣ` satisfies
`(u : 𝓞 K) = (zeta_spec p ℚ K).toInteger ^ k * (galEquivZMod p K).symm (-1) • (u : 𝓞 K)` for a
unique `k < p`. -/
theorem existsUnique_unit_eq_zeta_pow_mul_conj_of_odd_prime
    {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {p} ℚ K] (hp2 : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃! k : ℕ, k < p ∧
      (u : 𝓞 K) = (_root_.IsCyclotomicExtension.zeta_spec p ℚ K).toInteger ^ k *
        ((galEquivZMod p K).symm (-1) • (u : 𝓞 K)) := by
  have hζ := _root_.IsCyclotomicExtension.zeta_spec p ℚ K
  let E := hζ.cyclotomicEquivRingOfIntegers
  let u₀ : (TauCeti.Cyclotomic p)ˣ := Units.map E.symm.toRingHom.toMonoidHom u
  have hequiv (k : ℕ) :
      ((u₀ : TauCeti.Cyclotomic p) =
          TauCeti.Cyclotomic.zeta p ^ k * star (u₀ : TauCeti.Cyclotomic p)) ↔
        (u : 𝓞 K) = hζ.toInteger ^ k * ((galEquivZMod p K).symm (-1) • (u : 𝓞 K)) := by
    rw [← E.injective.eq_iff]
    change E (E.symm (u : 𝓞 K)) =
        E (TauCeti.Cyclotomic.zeta p ^ k * star (E.symm (u : 𝓞 K))) ↔ _
    rw [E.apply_symm_apply, map_mul, map_pow, hζ.cyclotomicEquivRingOfIntegers_zeta,
      PaperLib.IsPrimitiveRoot.cyclotomicEquivRingOfIntegers_star hζ, E.apply_symm_apply]
  simpa only [hequiv] using
    PaperLib.Cyclotomic.existsUnique_eq_zeta_pow_mul_star_of_odd_prime hp.out hp2 u₀

/-- Prime-conductor unit-conjugate ratio theorem in `𝓞 K` across all primes `p` (including
`p = 2`). -/
theorem existsUnique_unit_eq_zeta_pow_mul_conj_of_prime
    {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {p} ℚ K] (u : (𝓞 K)ˣ) :
    ∃! k : ℕ, k < p ∧
      (u : 𝓞 K) = (_root_.IsCyclotomicExtension.zeta_spec p ℚ K).toInteger ^ k *
        ((galEquivZMod p K).symm (-1) • (u : 𝓞 K)) := by
  have hζ := _root_.IsCyclotomicExtension.zeta_spec p ℚ K
  let E := hζ.cyclotomicEquivRingOfIntegers
  let u₀ : (TauCeti.Cyclotomic p)ˣ := Units.map E.symm.toRingHom.toMonoidHom u
  have hequiv (k : ℕ) :
      ((u₀ : TauCeti.Cyclotomic p) =
          TauCeti.Cyclotomic.zeta p ^ k * star (u₀ : TauCeti.Cyclotomic p)) ↔
        (u : 𝓞 K) = hζ.toInteger ^ k * ((galEquivZMod p K).symm (-1) • (u : 𝓞 K)) := by
    rw [← E.injective.eq_iff]
    change E (E.symm (u : 𝓞 K)) =
        E (TauCeti.Cyclotomic.zeta p ^ k * star (E.symm (u : 𝓞 K))) ↔ _
    rw [E.apply_symm_apply, map_mul, map_pow, hζ.cyclotomicEquivRingOfIntegers_zeta,
      PaperLib.IsPrimitiveRoot.cyclotomicEquivRingOfIntegers_star hζ, E.apply_symm_apply]
  simpa only [hequiv] using
    PaperLib.Cyclotomic.existsUnique_eq_zeta_pow_mul_star_of_prime hp.out u₀

end KummerUnitRatio

end PaperLib.IsCyclotomicExtension.Rat

namespace PaperLib.Cyclotomic

section KummerBenchmarks

/-- Positive unit benchmark in `Cyclotomic 7`: `1 + zeta 7` is a unit, with explicit inverse
`-zeta 7 - zeta 7 ^ 3 - zeta 7 ^ 5`. -/
theorem isUnit_one_add_zeta_seven : IsUnit (1 + zeta 7 : Cyclotomic 7) := by
  refine IsUnit.of_mul_eq_one (-zeta 7 - zeta 7 ^ 3 - zeta 7 ^ 5) ?_
  have hphi : (1 : Cyclotomic 7) + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 + zeta 7 ^ 5 +
      zeta 7 ^ 6 = 0 := by
    have h := sum_range_zeta_pow_eq_zero_of_prime (by decide : Nat.Prime 7)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] using h
  linear_combination -hphi

/-- `1 + zeta 7 : Cyclotomic 7` has `ℤ`-norm `1`. -/
theorem norm_one_add_zeta_seven : Algebra.norm ℤ (1 + zeta 7 : Cyclotomic 7) = 1 :=
  (isUnit_iff_norm_eq_one_of_two_lt (by decide)).mp isUnit_one_add_zeta_seven

/-- Positive Kummer unit-ratio witness in `Cyclotomic 7`:
`1 + zeta 7 = zeta 7 * star (1 + zeta 7)` (`k = 1 < 7`). -/
theorem one_add_zeta_seven_eq_zeta_mul_star :
    (1 + zeta 7 : Cyclotomic 7) = zeta 7 * star (1 + zeta 7) := by
  rw [star_add, star_one, star_zeta]
  have hz : zeta 7 ^ 7 = 1 := zeta_pow_self 7
  linear_combination -hz

/-- `1 + 2 * zeta 7` is nonzero in `Cyclotomic 7`. -/
theorem one_add_two_zeta_seven_ne_zero : (1 + 2 * zeta 7 : Cyclotomic 7) ≠ 0 := by
  intro h
  have hc := congrArg (fun x : Cyclotomic 7 ↦ x.coeff 0) h
  rw [coeff_add, ← Int.cast_one, coeff_intCast, ← Int.cast_ofNat 2, coeff_intCast_mul,
    ← pow_one (zeta 7), coeff_zeta_pow_of_lt (by decide : 1 < Nat.totient 7) 0, coeff_zero] at hc
  simp at hc

/-- `1 + 2 * zeta 7 : Cyclotomic 7` has `ℤ`-norm `43`. -/
theorem norm_one_add_two_zeta_seven : Algebra.norm ℤ (1 + 2 * zeta 7 : Cyclotomic 7) = 43 := by
  let x : Cyclotomic 7 := 1 + 2 * zeta 7
  let z : Cyclotomic 7 := zeta 7
  have hcast : ((Algebra.norm ℤ x : ℤ) : Cyclotomic 7) = ((43 : ℤ) : Cyclotomic 7) := by
    rw [← prod_unitRingEquiv_eq_norm]
    have himg : (Finset.univ : Finset (ZMod 7)ˣ).image (fun u : (ZMod 7)ˣ ↦ (u : ZMod 7).val) =
        {1, 2, 3, 4, 5, 6} := by decide
    have hinj :
        Set.InjOn (fun u : (ZMod 7)ˣ ↦ (u : ZMod 7).val) ↑(Finset.univ : Finset (ZMod 7)ˣ) :=
      fun u _ v _ huv ↦ Units.ext (ZMod.val_injective 7 huv)
    have hprod : ∏ u : (ZMod 7)ˣ, unitRingEquiv u x =
        ∏ k ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), (1 + 2 * z ^ k) := by
      rw [← himg, Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      change unitRingEquiv u (1 + 2 * zeta 7) = 1 + 2 * z ^ (u : ZMod 7).val
      rw [map_add, map_one, map_mul, map_ofNat, unitRingEquiv_zeta]
    rw [hprod]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, pow_one, Int.cast_ofNat]
    have hphi : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 = 0 := by
      have h := sum_range_zeta_pow_eq_zero_of_prime (by decide : Nat.Prime 7)
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] using h
    linear_combination (-42 + 44 * z + 4 * z ^ 3 + 4 * z ^ 5 + 8 * z ^ 6 - 40 * z ^ 7 +
      48 * z ^ 8 + 8 * z ^ 9 + 16 * z ^ 10 + 16 * z ^ 12 - 32 * z ^ 14 + 64 * z ^ 15) * hphi
  exact Int.cast_injective hcast

/-- Negative Kummer ratio benchmark in `Cyclotomic 7`: the nonzero non-unit `1 + 2 * zeta 7` is not
of the form `zeta 7 ^ k * star (1 + 2 * zeta 7)` for any `k < 7`. -/
theorem one_add_two_zeta_seven_ne_zeta_pow_mul_star :
    ∀ k < 7, (1 + 2 * zeta 7 : Cyclotomic 7) ≠ zeta 7 ^ k * star (1 + 2 * zeta 7) := by
  have hpow7 : (16 : ZMod 29) ^ 7 = 1 := by decide
  have hrem0 : ∀ r < 7, (16 : ZMod 29) ^ r = 1 → r = 0 := by decide
  have hstar_val : (1 + (16 : ZMod 29) ^ (7 - 1) * 2 : ZMod 29) = 12 := by decide
  have hneq_mod : ∀ k < 7, (1 + 2 * 16 : ZMod 29) ≠ (16 : ZMod 29) ^ k * 12 := by decide
  have hr : _root_.IsPrimitiveRoot (16 : ZMod 29) 7 := by
    rw [_root_.IsPrimitiveRoot.iff_def]
    refine ⟨hpow7, fun l hl ↦ ?_⟩
    have hmod : (16 : ZMod 29) ^ (l % 7) = 1 := by
      have hdiv : l = 7 * (l / 7) + l % 7 := (Nat.div_add_mod l 7).symm
      rw [hdiv, pow_add, pow_mul, hpow7, one_pow, one_mul] at hl
      exact hl
    exact Nat.dvd_of_mod_eq_zero (hrem0 (l % 7) (Nat.mod_lt l (by decide)) hmod)
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  let φ := reduceRingHom 29 (16 : ZMod 29) hr
  have hφζ : φ (zeta 7) = (16 : ZMod 29) := by
    rw [reduceRingHom_apply, reduce_zeta (hr.eval₂_cyclotomic _)]
  have hφstar : φ (star (1 + 2 * zeta 7)) = (12 : ZMod 29) := by
    rw [star_add, star_one, star_mul, show star (2 : Cyclotomic 7) = 2 by simp, star_zeta,
      map_add, map_one, map_mul, map_ofNat, map_pow, hφζ, hstar_val]
  intro k hk heq
  have hmod := congrArg φ heq
  rw [map_add, map_one, map_mul, map_ofNat, hφζ, map_mul, map_pow, hφζ, hφstar] at hmod
  exact hneq_mod k hk hmod

/-- `1 + 2 * zeta 7` is not a unit in `Cyclotomic 7`, showing that the unit hypothesis in
`existsUnique_eq_zeta_pow_mul_star_of_odd_prime` cannot be weakened to `x ≠ 0`. -/
theorem not_isUnit_one_add_two_zeta_seven : ¬ IsUnit (1 + 2 * zeta 7 : Cyclotomic 7) := by
  rw [isUnit_iff_norm_eq_one_of_two_lt (by decide), norm_one_add_two_zeta_seven]
  decide

/-- At the composite odd conductor `15`, `1 - zeta 15` has `ℤ`-norm `1`. -/
theorem norm_one_sub_zeta_fifteen : Algebra.norm ℤ (1 - zeta 15 : Cyclotomic 15) = 1 := by
  let K := CyclotomicField 15 ℚ
  have : _root_.IsCyclotomicExtension {15} ℚ K := CyclotomicField.isCyclotomicExtension 15 ℚ
  have hζ := _root_.IsCyclotomicExtension.zeta_spec 15 ℚ K
  let E := hζ.cyclotomicEquivRingOfIntegers
  have hnot_pp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 15 := by
    intro p hp k hpk
    have hdvd : p ∣ 15 := hpk ▸ dvd_pow_self p (by rintro rfl; simp at hpk)
    have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    have hp35 : p = 3 ∨ p = 5 := by revert hp hdvd; interval_cases p <;> decide
    rcases hp35 with rfl | rfl
    · have hk3 : k < 3 := by
        by_contra! hge; have := Nat.pow_le_pow_right (by decide : 0 < 3) hge; omega
      revert hpk; interval_cases k <;> decide
    · have hk2 : k < 2 := by
        by_contra! hge; have := Nat.pow_le_pow_right (by decide : 0 < 5) hge; omega
      revert hpk; interval_cases k <;> decide
  have hnm_eq : Algebra.norm ℤ (E (zeta 15 - 1)) = Algebra.norm ℤ (zeta 15 - 1) :=
    Algebra.norm_eq_of_algEquiv E.toIntAlgEquiv (zeta 15 - 1)
  have hnm_sub : Algebra.norm ℤ (zeta 15 - 1) = 1 := by
    rw [← hnm_eq, map_sub, hζ.cyclotomicEquivRingOfIntegers_zeta, map_one]
    exact hζ.norm_toInteger_sub_one_eq_one (by decide) hnot_pp
  have hneg : (1 - zeta 15 : Cyclotomic 15) =
      ((-1 : (Cyclotomic 15)ˣ) : Cyclotomic 15) * (zeta 15 - 1) := by
    rw [Units.val_neg, Units.val_one]; ring
  rw [hneg, map_mul, norm_units_eq_one_of_two_lt (by decide) (-1 : (Cyclotomic 15)ˣ), one_mul,
    hnm_sub]

/-- At the composite odd conductor `15`, `1 - zeta 15` is a unit in `Cyclotomic 15`. -/
theorem isUnit_one_sub_zeta_fifteen : IsUnit (1 - zeta 15 : Cyclotomic 15) :=
  (isUnit_iff_norm_eq_one_of_two_lt (by decide)).mpr norm_one_sub_zeta_fifteen

/-- At conductor `15`, the cyclotomic unit `1 - zeta 15` differs from its conjugate by `-zeta 15`.
-/
theorem one_sub_zeta_fifteen_eq_neg_zeta_mul_star :
    (1 - zeta 15 : Cyclotomic 15) = -zeta 15 * star (1 - zeta 15) := by
  rw [star_sub, star_one, star_zeta]
  simp only [Nat.reduceSub]
  have hz : zeta 15 ^ 15 = 1 := zeta_pow_self 15
  linear_combination -hz

/-- Composite-conductor sharpness witness: although `1 - zeta 15` is a unit in `Cyclotomic 15`,
`1 - zeta 15 ≠ zeta 15 ^ k * star (1 - zeta 15)` for every `k < 15`, showing that primality in
`existsUnique_eq_zeta_pow_mul_star_of_odd_prime` cannot be relaxed to odd composite conductors. -/
theorem one_sub_zeta_fifteen_ne_zeta_pow_mul_star :
    ∀ k < 15, (1 - zeta 15 : Cyclotomic 15) ≠ zeta 15 ^ k * star (1 - zeta 15) := by
  intro k _ heq
  have hstar_unit : IsUnit (star (1 - zeta 15 : Cyclotomic 15)) := by
    obtain ⟨u, hu⟩ := isUnit_one_sub_zeta_fifteen
    refine IsUnit.of_mul_eq_one (star (↑u⁻¹ : Cyclotomic 15)) ?_
    rw [← star_mul, ← hu, Units.inv_mul, star_one]
  have hpow : zeta 15 ^ k = -zeta 15 :=
    hstar_unit.mul_right_cancel (heq.symm.trans one_sub_zeta_fifteen_eq_neg_zeta_mul_star)
  have h15 := congrArg (· ^ 15) hpow
  rw [← pow_mul, mul_comm k 15, pow_mul, zeta_pow_self, one_pow,
    Odd.neg_pow (by decide : Odd 15), zeta_pow_self] at h15
  have h2 : ((2 : ℕ) : Cyclotomic 15) = ((0 : ℕ) : Cyclotomic 15) := by linear_combination h15
  exact absurd (Nat.cast_injective h2) (by decide)

end KummerBenchmarks

end PaperLib.Cyclotomic

/-! ## 3. Principal ideal domain structure and class number one at small prime conductors -/

namespace PaperLib.Cyclotomic

section PIDTransfer

/-- For `e ≠ 0` and any `e`-th cyclotomic extension `K / ℚ`, `Cyclotomic e` is a principal ideal
ring if and only if `𝓞 K` is a principal ideal ring. -/
theorem isPrincipalIdealRing_iff_ringOfIntegers {e : ℕ} [NeZero e] (K : Type*) [Field K]
    [NumberField K] [_root_.IsCyclotomicExtension {e} ℚ K] :
    IsPrincipalIdealRing (Cyclotomic e) ↔ IsPrincipalIdealRing (𝓞 K) := by
  let E := (_root_.IsCyclotomicExtension.zeta_spec e ℚ K).cyclotomicEquivRingOfIntegers
  exact ⟨fun _ ↦ IsPrincipalIdealRing.of_surjective E.toRingHom E.surjective,
    fun _ ↦ IsPrincipalIdealRing.of_surjective E.symm.toRingHom E.symm.surjective⟩

/-- For `e ≠ 0` and any `e`-th cyclotomic extension `K / ℚ`, `Cyclotomic e` is a principal ideal
ring if and only if `NumberField.classNumber K = 1`. -/
theorem isPrincipalIdealRing_iff_classNumber_eq_one {e : ℕ} [NeZero e] (K : Type*) [Field K]
    [NumberField K] [_root_.IsCyclotomicExtension {e} ℚ K] :
    IsPrincipalIdealRing (Cyclotomic e) ↔ NumberField.classNumber K = 1 :=
  (isPrincipalIdealRing_iff_ringOfIntegers K).trans NumberField.classNumber_eq_one_iff.symm

/-- `Cyclotomic 3` (`ℤ[ζ₃]`) is a principal ideal domain. -/
scoped instance instIsPrincipalIdealRingThree : IsPrincipalIdealRing (Cyclotomic 3) := by
  let K := CyclotomicField 3 ℚ
  have : _root_.IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  exact (isPrincipalIdealRing_iff_ringOfIntegers K).mpr
    (_root_.IsCyclotomicExtension.Rat.three_pid K)

/-- `Cyclotomic 5` (`ℤ[ζ₅]`) is a principal ideal domain. -/
scoped instance instIsPrincipalIdealRingFive : IsPrincipalIdealRing (Cyclotomic 5) := by
  let K := CyclotomicField 5 ℚ
  have : _root_.IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ
  exact (isPrincipalIdealRing_iff_ringOfIntegers K).mpr
    (_root_.IsCyclotomicExtension.Rat.five_pid K)

/-- In `Cyclotomic 11`, the split-prime generator `1 + zeta 11 + zeta 11 ^ 3` has `ℤ`-norm `23`. -/
theorem norm_one_add_zeta_add_zeta_cube_eleven :
    Algebra.norm ℤ (1 + zeta 11 + zeta 11 ^ 3 : Cyclotomic 11) = 23 := by
  let x : Cyclotomic 11 := 1 + zeta 11 + zeta 11 ^ 3
  let z : Cyclotomic 11 := zeta 11
  have hz_mod (m : ℕ) : z ^ m = z ^ (m % 11) :=
    zeta_pow_eq_of_modEq_aux (Nat.mod_modEq m 11).symm
  have hcast : ((Algebra.norm ℤ x : ℤ) : Cyclotomic 11) = ((23 : ℤ) : Cyclotomic 11) := by
    rw [← prod_unitRingEquiv_eq_norm]
    have himg : (Finset.univ : Finset (ZMod 11)ˣ).image (fun u : (ZMod 11)ˣ ↦ (u : ZMod 11).val) =
        {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    have hinj :
        Set.InjOn (fun u : (ZMod 11)ˣ ↦ (u : ZMod 11).val) ↑(Finset.univ : Finset (ZMod 11)ˣ) :=
      fun u _ v _ huv ↦ Units.ext (ZMod.val_injective 11 huv)
    have hprod : ∏ u : (ZMod 11)ˣ, unitRingEquiv u x =
        ∏ k ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ), (1 + z ^ k + z ^ ((3 * k) % 11)) := by
      rw [← himg, Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have h3 : (z ^ (u : ZMod 11).val) ^ 3 = z ^ ((3 * (u : ZMod 11).val) % 11) := by
        rw [← pow_mul, mul_comm _ 3, hz_mod]
      simp [x, z, h3]
    rw [hprod]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Nat.reduceMul, Nat.reduceMod,
      pow_one, Int.cast_ofNat]
    have hphi : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + z ^ 9 +
        z ^ 10 = 0 := by
      have h := sum_range_zeta_pow_eq_zero_of_prime (by decide : Nat.Prime 11)
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] using h
    have hh1 :
        (1 + z + z ^ 3) * (1 + z ^ 2 + z ^ 6) * (1 + z ^ 3 + z ^ 9) *
          (1 + z ^ 4 + z) * (1 + z ^ 5 + z ^ 4) =
          -2 - 3 * z - 4 * z ^ 2 - 2 * z ^ 3 - 2 * z ^ 4 - 2 * z ^ 5 - 2 * z ^ 6 - 4 * z ^ 8 := by
      linear_combination (3 + 2 * z + z ^ 2 + 2 * z ^ 4 + z ^ 5 + 3 * z ^ 6 + z ^ 7 + 3 * z ^ 8 -
        z ^ 9 + 3 * z ^ 10 + 2 * z ^ 11 + z ^ 13 + 2 * z ^ 14 + z ^ 17) * hphi
    have hh2 :
        (1 + z ^ 6 + z ^ 7) * ((1 + z ^ 7 + z ^ 10) * ((1 + z ^ 8 + z ^ 2) *
          ((1 + z ^ 9 + z ^ 5) * (1 + z ^ 10 + z ^ 8)))) =
          1 + 3 * z + 3 * z ^ 2 - z ^ 3 + 3 * z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 - z ^ 9 := by
      linear_combination (-3 * z + z ^ 2 + 3 * z ^ 3 - 4 * z ^ 4 + 3 * z ^ 5 + 2 * z ^ 7 +
        2 * z ^ 9 - z ^ 10 - z ^ 11 - z ^ 12 + z ^ 13 + 4 * z ^ 14 + z ^ 16 + 3 * z ^ 17 +
        z ^ 19 + z ^ 21 + z ^ 23 + 2 * z ^ 24 + 3 * z ^ 25 - z ^ 26 + z ^ 27 + z ^ 28 +
        z ^ 31 + z ^ 34) * hphi
    have hreassemble :
        (1 + z + z ^ 3) * ((1 + z ^ 2 + z ^ 6) * ((1 + z ^ 3 + z ^ 9) *
          ((1 + z ^ 4 + z) * ((1 + z ^ 5 + z ^ 4) * ((1 + z ^ 6 + z ^ 7) *
            ((1 + z ^ 7 + z ^ 10) * ((1 + z ^ 8 + z ^ 2) *
              ((1 + z ^ 9 + z ^ 5) * (1 + z ^ 10 + z ^ 8))))))))) =
          ((1 + z + z ^ 3) * (1 + z ^ 2 + z ^ 6) * (1 + z ^ 3 + z ^ 9) *
            (1 + z ^ 4 + z) * (1 + z ^ 5 + z ^ 4)) *
            ((1 + z ^ 6 + z ^ 7) * ((1 + z ^ 7 + z ^ 10) * ((1 + z ^ 8 + z ^ 2) *
              ((1 + z ^ 9 + z ^ 5) * (1 + z ^ 10 + z ^ 8))))) := by ring
    rw [hreassemble, hh1, hh2]
    linear_combination (-25 + 16 * z - 10 * z ^ 2 - 2 * z ^ 3 - 2 * z ^ 4 + 2 * z ^ 5 -
      8 * z ^ 6 + 4 * z ^ 7) * hphi
  exact Int.cast_injective hcast

end PIDTransfer

end PaperLib.Cyclotomic

namespace PaperLib.IsCyclotomicExtension.Rat

section SevenAndElevenPID

open Ideal NumberField InfinitePlace NumberField.RingOfIntegers
open _root_.IsCyclotomicExtension.Rat (discr_prime finrank inertiaDeg_eq_of_not_dvd
  isPrime_span_zeta_sub_one' liesOver_span_zeta_sub_one nrComplexPlaces_eq_totient_div_two)

private lemma floor_minkowskiBound_seven_lt_five (K : Type*) [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {7} ℚ K] :
    ⌊(4 / Real.pi) ^ nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|)⌋₊ < 5 := by
  refine (Nat.floor_lt (by positivity)).mpr ?_
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfin : Module.finrank ℚ K = 6 := by rw [finrank 7 K, Nat.totient_prime (by norm_num)]
  have hcplx : nrComplexPlaces K = 3 := by
    rw [nrComplexPlaces_eq_totient_div_two 7 K, Nat.totient_prime (by norm_num)]
  have hdiscr : |(NumberField.discr K : ℝ)| = 16807 := by rw [discr_prime 7 K]; norm_num
  rw [hfin, hcplx, hdiscr]
  have hsqrt : Real.sqrt 16807 < 130 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi : 4 / Real.pi < 4 / 3 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
  have hstep :
      (4 / Real.pi) ^ 3 * ((Nat.factorial 6 : ℝ) / (6 : ℝ) ^ 6 * Real.sqrt 16807) <
        (4 / 3 : ℝ) ^ 3 * ((720 : ℝ) / (6 : ℝ) ^ 6 * 130) := by
    rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]]
    gcongr
  exact hstep.trans (by norm_num)

/-- **The ring of integers of a `7`-th cyclotomic extension of `ℚ` is a principal ideal domain.** -/
theorem seven_pid (K : Type*) [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {7} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) := by
  have : IsGalois ℚ K := _root_.IsCyclotomicExtension.isGalois {7} ℚ K
  apply isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
  intro q hq_mem hq_prime
  have hfloor_lt := floor_minkowskiBound_seven_lt_five K
  have hq_le : q ≤ 4 := by have := (Finset.mem_Icc.mp hq_mem).2; omega
  have hq_ge : 2 ≤ q := hq_prime.two_le
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ := (span {(q : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  refine ⟨P, ⟨hP_prime, hP_over⟩, Or.inl ?_⟩
  have hnot_dvd : ¬ q ∣ 7 := by interval_cases q <;> decide
  rw [inertiaDeg_eq_of_not_dvd q K P hnot_dvd]
  interval_cases q
  · have hord : orderOf (2 : ZMod 7) = 3 := (orderOf_eq_iff (by decide)).mpr (by decide)
    rw [Nat.cast_ofNat, hord]; omega
  · have hord : orderOf (3 : ZMod 7) = 6 := (orderOf_eq_iff (by decide)).mpr (by decide)
    rw [Nat.cast_ofNat, hord]; omega
  · exact absurd hq_prime (by decide)

/-- Every `7`-th cyclotomic extension `K / ℚ` has class number `1`. -/
theorem classNumber_seven_eq_one (K : Type*) [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {7} ℚ K] :
    NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr (seven_pid K)

private lemma floor_minkowskiBound_eleven_lt_fifty_nine (K : Type*) [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {11} ℚ K] :
    ⌊(4 / Real.pi) ^ nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|)⌋₊ < 59 := by
  refine (Nat.floor_lt (by positivity)).mpr ?_
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hfin : Module.finrank ℚ K = 10 := by rw [finrank 11 K, Nat.totient_prime (by norm_num)]
  have hcplx : nrComplexPlaces K = 5 := by
    rw [nrComplexPlaces_eq_totient_div_two 11 K, Nat.totient_prime (by norm_num)]
  have hdiscr : |(NumberField.discr K : ℝ)| = 2357947691 := by rw [discr_prime 11 K]; norm_num
  rw [hfin, hcplx, hdiscr]
  have hsqrt : Real.sqrt 2357947691 < 48559 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi : 4 / Real.pi < 4 / 3.1415 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d4
  have hstep :
      (4 / Real.pi) ^ 5 * ((Nat.factorial 10 : ℝ) / (10 : ℝ) ^ 10 * Real.sqrt 2357947691) <
        (4 / 3.1415 : ℝ) ^ 5 * ((3628800 : ℝ) / (10 : ℝ) ^ 10 * 48559) := by
    rw [show (Nat.factorial 10 : ℝ) = 3628800 by norm_num [Nat.factorial]]
    gcongr
  exact hstep.trans (by norm_num)

private lemma fifty_eight_lt_pow_orderOf_zmod_eleven {q : ℕ} (hq_le : q ≤ 58) (hq_prime : q.Prime)
    (hq11 : q ≠ 11) (hq23 : q ≠ 23) :
    58 < q ^ orderOf (q : ZMod 11) := by
  by_cases hq8 : 8 ≤ q
  · have hnot_one : ∀ r ∈ Finset.Icc 1 58, Nat.Prime r → r ≠ 23 → (r : ZMod 11) ≠ 1 := by decide
    have hq_mem : q ∈ Finset.Icc 1 58 := Finset.mem_Icc.mpr ⟨hq_prime.one_le, hq_le⟩
    have hne_one : orderOf (q : ZMod 11) ≠ 1 :=
      orderOf_eq_one_iff.not.mpr (hnot_one q hq_mem hq_prime hq23)
    have hcop : q.Coprime 11 :=
      hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
        hq11 ((Nat.prime_dvd_prime_iff_eq hq_prime (by decide)).mp hdvd)
    have hu : orderOf (ZMod.unitOfCoprime q hcop) = orderOf (q : ZMod 11) := by
      rw [← orderOf_injective _ Units.coeHom_injective (ZMod.unitOfCoprime q hcop),
        Units.coeHom_apply, ZMod.coe_unitOfCoprime]
    have hord_pos : 0 < orderOf (q : ZMod 11) := hu ▸ orderOf_pos _
    calc
      58 < 8 ^ 2 := by decide
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq8 2
      _ ≤ q ^ orderOf (q : ZMod 11) := Nat.pow_le_pow_right hq_prime.pos (by omega)
  · have hq_ge : 2 ≤ q := hq_prime.two_le
    interval_cases q
    · have hord : orderOf (2 : ZMod 11) = 10 := (orderOf_eq_iff (by decide)).mpr (by decide)
      rw [Nat.cast_ofNat, hord]; decide
    · have hord : orderOf (3 : ZMod 11) = 5 := (orderOf_eq_iff (by decide)).mpr (by decide)
      rw [Nat.cast_ofNat, hord]; decide
    · exact absurd hq_prime (by decide)
    · have hord : orderOf (5 : ZMod 11) = 5 := (orderOf_eq_iff (by decide)).mpr (by decide)
      rw [Nat.cast_ofNat, hord]; decide
    · exact absurd hq_prime (by decide)
    · have hord : orderOf (7 : ZMod 11) = 10 := (orderOf_eq_iff (by decide)).mpr (by decide)
      rw [Nat.cast_ofNat, hord]; decide

/-- **The ring of integers of an `11`-th cyclotomic extension of `ℚ` is a principal ideal
domain.** -/
theorem eleven_pid (K : Type*) [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {11} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : IsGalois ℚ K := _root_.IsCyclotomicExtension.isGalois {11} ℚ K
  apply isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
  intro q hq_mem hq_prime
  have hfloor_lt := floor_minkowskiBound_eleven_lt_fifty_nine K
  have hq_le : q ≤ 58 := by have := (Finset.mem_Icc.mp hq_mem).2; omega
  by_cases hq11 : q = 11
  · subst hq11
    have hζ := _root_.IsCyclotomicExtension.zeta_spec 11 ℚ K
    refine ⟨span {hζ.toInteger - 1},
      ⟨isPrime_span_zeta_sub_one' 11 hζ, liesOver_span_zeta_sub_one 11 0 hζ⟩,
      Or.inr ⟨⟨hζ.toInteger - 1, rfl⟩⟩⟩
  · by_cases hq23 : q = 23
    · subst hq23
      have hζ := _root_.IsCyclotomicExtension.zeta_spec 11 ℚ K
      let E := hζ.cyclotomicEquivRingOfIntegers
      let η₀ : TauCeti.Cyclotomic 11 :=
        1 + TauCeti.Cyclotomic.zeta 11 + TauCeti.Cyclotomic.zeta 11 ^ 3
      let η : 𝓞 K := E η₀
      have hnorm : Algebra.norm ℤ η = 23 := by
        have hnm_eq : Algebra.norm ℤ η = Algebra.norm ℤ η₀ :=
          Algebra.norm_eq_of_algEquiv E.toIntAlgEquiv η₀
        rw [hnm_eq, PaperLib.Cyclotomic.norm_one_add_zeta_add_zeta_cube_eleven]
      have habs : absNorm (span {η}) = 23 := by rw [absNorm_span_singleton, hnorm]; decide
      have hp23 : (absNorm (span {η})).Prime := by rw [habs]; norm_num
      have hlies : (span {η}).LiesOver (span {(23 : ℤ)}) := by
        rw [liesOver_iff]
        have hcomap := span_singleton_absNorm hp23
        rwa [habs, Nat.cast_ofNat] at hcomap
      exact ⟨span {η}, ⟨isPrime_of_irreducible_absNorm hp23, hlies⟩, Or.inr ⟨⟨η, rfl⟩⟩⟩
    · have : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨⟨P, hP_prime, hP_over⟩⟩ := (span {(q : ℤ)}).nonempty_primesOver (S := 𝓞 K)
      refine ⟨P, ⟨hP_prime, hP_over⟩, Or.inl ?_⟩
      have hnot_dvd : ¬ q ∣ 11 := fun hdvd ↦
        hq11 ((Nat.prime_dvd_prime_iff_eq hq_prime (by decide)).mp hdvd)
      rw [inertiaDeg_eq_of_not_dvd q K P hnot_dvd]
      have h58 := fifty_eight_lt_pow_orderOf_zmod_eleven hq_le hq_prime hq11 hq23
      omega

/-- Every `11`-th cyclotomic extension `K / ℚ` has class number `1`. -/
theorem classNumber_eleven_eq_one (K : Type*) [Field K] [NumberField K]
    [_root_.IsCyclotomicExtension {11} ℚ K] :
    NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr (eleven_pid K)

end SevenAndElevenPID

end PaperLib.IsCyclotomicExtension.Rat

namespace PaperLib.Cyclotomic

/-- `Cyclotomic 7` (`ℤ[ζ₇]`) is a principal ideal domain. -/
scoped instance instIsPrincipalIdealRingSeven : IsPrincipalIdealRing (Cyclotomic 7) := by
  let K := CyclotomicField 7 ℚ
  have : _root_.IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  exact (isPrincipalIdealRing_iff_ringOfIntegers K).mpr
    (PaperLib.IsCyclotomicExtension.Rat.seven_pid K)

/-- `Cyclotomic 11` (`ℤ[ζ₁₁]`) is a principal ideal domain. -/
scoped instance instIsPrincipalIdealRingEleven : IsPrincipalIdealRing (Cyclotomic 11) := by
  let K := CyclotomicField 11 ℚ
  have : _root_.IsCyclotomicExtension {11} ℚ K := CyclotomicField.isCyclotomicExtension 11 ℚ
  exact (isPrincipalIdealRing_iff_ringOfIntegers K).mpr
    (PaperLib.IsCyclotomicExtension.Rat.eleven_pid K)

end PaperLib.Cyclotomic
