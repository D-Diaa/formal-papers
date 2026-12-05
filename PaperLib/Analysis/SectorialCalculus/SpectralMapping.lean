module

public import PaperLib.Analysis.SectorialCalculus.UnboundedFredholm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Data.Finset.NoncommProd

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Fredholm.Pow
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Spectral Mapping, Fredholm Index Factorization, and Point Spectra for Sectorial Operators

Spectral mapping theorems, Weierstrass finite-order factorization, Fredholm index sum, and point
spectrum inclusions for `LinearPMap.extendedSectorCalc` of a sectorial operator $A$ on a complex
Banach space $X$:

1. **Unconditional spectral mapping theorems**:
   `LinearPMap.IsSectorialOfAngle.spectrum_extendedSectorCalc` and
   `LinearPMap.IsSectorialOfAngle.essentialSpectrum_extendedSectorCalc`.
2. **Weierstrass finite-order factorization & Fredholm index sum**:
   `LinearPMap.IsSectorialOfAngle.finite_zeroSet_extendedSectorCalc`,
   `LinearPMap.IsSectorialOfAngle.commute_normalizedShift_pow`,
   `LinearPMap.IsSectorialOfAngle.extendedSectorCalc_sub_factorization`,
   `LinearPMap.IsSectorialOfAngle.index_smul_sub_extendedSectorCalc`,
   `LinearPMap.IsSectorialOfAngle.injective_smul_sub_extendedSectorCalc`, and
   `LinearPMap.IsSectorialOfAngle.surjective_smul_sub_extendedSectorCalc`.
3. **Point spectrum inclusions**:
   `LinearPMap.IsSectorialOfAngle.image_pointSpectrum_subset_pointSpectrum_extendedSectorCalc`,
   `LinearPMap.IsSectorialOfAngle.pointSpectrum_extendedSectorCalc_subset_union_limits`, and
   `LinearPMap.IsSectorialOfAngle.pointSpectrum_extendedSectorCalc_subset`.
-/

public section

open Filter Metric Set Topology
open scoped OnePoint

namespace LinearPMap

/-! ### Part 1: Bicommutant Gelfand machinery and symbol factorization helpers -/

section PrivateHelpers

private lemma alg_one {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) : φ 1 = 1 := _root_.map_one φ

private lemma alg_add {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (x y : R) : φ (x + y) = φ x + φ y := _root_.map_add φ x y

private lemma alg_mul {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (x y : R) : φ (x * y) = φ x * φ y := _root_.map_mul φ x y

private lemma alg_smul {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (c : ℂ) (x : R) : φ (c • x) = c • φ x := _root_.map_smul φ c x

private lemma alg_pow {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (x : R) (n : ℕ) : φ (x ^ n) = φ x ^ n := _root_.map_pow φ x n

private lemma alg_neg {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (x : R) : φ (-x) = -φ x := _root_.map_neg φ x

private lemma alg_sub {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (x y : R) : φ (x - y) = φ x - φ y := _root_.map_sub φ x y

private lemma extAlg_neg {θ : ℝ} {hθ : θ < Real.pi} {S : Type*} [Ring S] [Algebra ℂ S]
    (φ : Complex.extendedHInftySubalg θ hθ →ₐ[ℂ] S) (x : Complex.extendedHInftySubalg θ hθ) :
    φ (-x) = -φ x := by
  have hx : -x = (-1 : ℂ) • x := Subtype.ext (by
    rw [Subalgebra.coe_neg, Subalgebra.coe_smul, neg_one_smul])
  rw [hx, alg_smul, neg_one_smul]

private lemma extAlg_sub {θ : ℝ} {hθ : θ < Real.pi} {S : Type*} [Ring S] [Algebra ℂ S]
    (φ : Complex.extendedHInftySubalg θ hθ →ₐ[ℂ] S)
    (x y : Complex.extendedHInftySubalg θ hθ) :
    φ (x - y) = φ x - φ y := by
  have hxy : x - y = x + (-1 : ℂ) • y := Subtype.ext (by
    rw [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_smul, neg_one_smul, sub_eq_add_neg])
  rw [hxy, alg_add, alg_smul, neg_one_smul, sub_eq_add_neg]

private lemma norm_one_add_ge_cos_half {θ : ℝ} (hθ : θ < Real.pi)
    {z : ℂ} (hz : z ∈ Complex.openSector θ) : Real.cos (θ / 2) * (1 + ‖z‖) ≤ ‖1 + z‖ := by
  have hz' := Complex.mem_openSector_iff.mp hz
  have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg z.arg) hz'.2
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le : Real.cos θ ≤ Real.cos z.arg := by
    rw [← Real.cos_abs z.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ.le hz'.2.le
  have hsq : (Real.cos (θ / 2) * (1 + ‖z‖)) ^ 2 ≤ ‖1 + z‖ ^ 2 := by
    have hnorm_sq : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, zero_add, Complex.sq_norm, Complex.normSq_apply]; ring
    have hhalf : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
      have h := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at h; linarith
    rw [hnorm_sq, ← Complex.norm_mul_cos_arg z, mul_pow, hhalf]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg z))
      (sub_nonneg.mpr hcos_le), mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))
      (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (1 - ‖z‖))]
  nlinarith [norm_nonneg (1 + z), mul_nonneg hcos.le (show (0 : ℝ) ≤ 1 + ‖z‖ by positivity)]

private lemma norm_div_one_add_le {θ : ℝ} (hθ : θ < Real.pi)
    {z : ℂ} (hz : z ∈ Complex.openSector θ) :
    ‖z / (1 + z)‖ ≤ (Real.cos (θ / 2))⁻¹ * (‖z‖ / (1 + ‖z‖)) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg z.arg) (Complex.mem_openSector_iff.mp hz).2
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hlb := norm_one_add_ge_cos_half hθ hz
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (mul_pos hcos (by positivity)) hlb)]
  calc ‖z‖ = ((Real.cos (θ / 2))⁻¹ * (‖z‖ / (1 + ‖z‖))) * (Real.cos (θ / 2) * (1 + ‖z‖)) := by
        field_simp [hcos.ne', (show (0 : ℝ) < 1 + ‖z‖ by positivity).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlb (by positivity)

private lemma one_add_ne_zero_of_mem_openSector {θ : ℝ} (hθ : θ < Real.pi)
    {z : ℂ} (hz : z ∈ Complex.openSector θ) : 1 + z ≠ 0 := fun h0 ↦
  Complex.neg_one_notMem_closedSector hθ
    ((show -(1 : ℂ) = z by linear_combination -h0) ▸ Complex.openSector_subset_closedSector θ hz)

private lemma min_norm_rpow_le_one (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    min (‖z‖ ^ δ) (‖z‖ ^ (-δ)) ≤ 1 := by
  rcases le_or_gt ‖z‖ 1 with hle | hgt
  · exact (min_le_left _ _).trans (Real.rpow_le_one (norm_nonneg z) hle hδ.le)
  · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by linarith))

private lemma norm_div_one_add_sq_le_min_rpow {z : ℂ} (hz0 : 0 < ‖z‖) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : ‖z‖ / (1 + ‖z‖) ^ 2 ≤ min (‖z‖ ^ δ) (‖z‖ ^ (-δ)) := by
  rcases le_or_gt ‖z‖ 1 with hle | hgt
  · rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge hz0 hle (by linarith))]
    exact (div_le_self hz0.le (by nlinarith)).trans <| by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz0 hle hδ1
  · rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith))]
    exact ((div_le_iff₀ (by positivity)).mpr (by
      rw [Real.rpow_neg_one, inv_mul_eq_div, le_div_iff₀ hz0]; nlinarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith))

private lemma isClosed_centralizer {B : Type*} [Ring B] [TopologicalSpace B] [T2Space B]
    [IsTopologicalRing B] (S : Set B) : _root_.IsClosed (Set.centralizer S) := by
  rw [show Set.centralizer S = ⋂ s ∈ S, {x : B | s * x = x * s} by
    ext x; simp [Set.mem_centralizer_iff]]
  exact isClosed_biInter fun _ _ ↦
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

private lemma mem_spectrum_iff_exists_char_on_bicommutant {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {S : Set B} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (a : Subalgebra.centralizer ℂ (Set.centralizer S)) (μ : ℂ) :
    μ ∈ _root_.spectrum ℂ (a : B) ↔
      ∃ χ : Subalgebra.centralizer ℂ (Set.centralizer S) →ₐ[ℂ] ℂ, χ a = μ := by
  let _ : NormedCommRing (Subalgebra.centralizer ℂ (Set.centralizer S)) :=
    { (inferInstance : NormedRing (Subalgebra.centralizer ℂ (Set.centralizer S))) with
      mul_comm := fun x y ↦
        Subtype.ext (x.2 y.1 fun s hs ↦ y.2 s fun b hb ↦ (hS s hs b hb).symm).symm }
  let _ : CompleteSpace (Subalgebra.centralizer ℂ (Set.centralizer S)) :=
    (isClosed_centralizer (Set.centralizer S)).completeSpace_coe
  have hspec : _root_.spectrum ℂ (a : B) = _root_.spectrum ℂ a := by
    ext ν; simp only [spectrum.mem_iff, not_iff_not]
    set b : Subalgebra.centralizer ℂ (Set.centralizer S) := algebraMap ℂ _ ν - a
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h.map (Subalgebra.val _)⟩
    have hbu : (u : B) = (b : B) := hu
    have hinv : (↑u⁻¹ : B) ∈ Subalgebra.centralizer ℂ (Set.centralizer S) := fun y hy ↦ by
      have hay : y * (u : B) = (u : B) * y := hbu ▸ b.2 y hy
      calc y * (↑u⁻¹ : B) = (↑u⁻¹ : B) * (u : B) * y * (↑u⁻¹ : B) := by rw [Units.inv_mul, one_mul]
        _ = (↑u⁻¹ : B) * (y * (u : B)) * (↑u⁻¹ : B) := by rw [mul_assoc (↑u⁻¹ : B), ← hay]
        _ = (↑u⁻¹ : B) * y := by simp only [mul_assoc, Units.mul_inv, mul_one]
    exact ⟨⟨b, ⟨(↑u⁻¹ : B), hinv⟩,
      Subtype.ext (by change (b : B) * (↑u⁻¹ : B) = 1; rw [← hbu]; exact u.mul_inv),
      Subtype.ext (by change (↑u⁻¹ : B) * (b : B) = 1; rw [← hbu]; exact u.inv_mul)⟩, rfl⟩
  rw [hspec, WeakDual.CharacterSpace.mem_spectrum_iff_exists]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨WeakDual.CharacterSpace.equivAlgHom f, hf⟩,
    fun ⟨χ, hχ⟩ ↦ ⟨WeakDual.CharacterSpace.equivAlgHom.symm χ, hχ⟩⟩

private lemma sectorRegularizer_div_mem_hInftyZeroIdeal {θ : ℝ} (hθ : θ < Real.pi)
    {f₀ : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hf₀ : f₀ ∈ Complex.HInftyZeroIdeal θ) :
    ∃ m : ℕ, 0 < m ∧ ∃ h : Complex.HInftyBanachAlg (Complex.openSector θ),
      h ∈ Complex.HInftyZeroIdeal θ ∧ f₀ ^ m = Complex.sectorRegularizer θ hθ * h := by
  obtain ⟨s, hs, C, hC, hb⟩ :=
    Complex.isSectorDecay_iff_min_rpow.mp (Complex.mem_hInftyZeroIdeal_iff.mp hf₀)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / s)
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hm; exact not_lt_of_ge (div_nonneg zero_le_one hs.le) hm
  set δ : ℝ := (m : ℝ) * s - 1
  have hδ : 0 < δ := by linarith [(div_lt_iff₀ hs).mp hm]
  set g : ℂ → ℂ := fun z ↦ (Complex.bcfZeroExtend f₀.1 z) ^ m * ((1 + z) ^ 2 / z)
  have hg_diff : DifferentiableOn ℂ g (Complex.openSector θ) :=
    (f₀.2.pow m).mul ((((differentiableOn_const 1).add differentiableOn_id).pow 2).div
      differentiableOn_id fun z hz ↦ (Complex.mem_openSector_iff.mp hz).1)
  have hg_decay : ∀ z ∈ Complex.openSector θ,
      ‖g z‖ ≤ (C ^ m * 4) * min (‖z‖ ^ δ) (‖z‖ ^ (-δ)) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1
    have h1z : ‖1 + z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le 1 z).trans_eq (by rw [norm_one])) 2
    dsimp only [g]; rw [norm_mul, norm_pow, norm_div, norm_pow]
    rcases le_or_gt ‖z‖ 1 with hle | hgt
    · rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge hz0 hle (by linarith))]
      have hfm : ‖Complex.bcfZeroExtend f₀.1 z‖ ^ m ≤ C ^ m * ‖z‖ ^ ((m : ℝ) * s) :=
        (pow_le_pow_left₀ (norm_nonneg _) ((hb z hz).trans (mul_le_mul_of_nonneg_left
          (min_le_left _ _) hC.le)) m).trans_eq (by
            rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ s) m, ← Real.rpow_mul hz0.le, mul_comm s])
      have hrat : ‖1 + z‖ ^ 2 / ‖z‖ ≤ 4 * ‖z‖ ^ (-1 : ℝ) :=
        (div_le_div_of_nonneg_right (h1z.trans (by nlinarith : (1 + ‖z‖) ^ 2 ≤ 4)) hz0.le).trans_eq
          (by rw [Real.rpow_neg_one, div_eq_mul_inv])
      exact (mul_le_mul hfm hrat (by positivity) (by positivity)).trans_eq (by
        rw [show (C ^ m * ‖z‖ ^ ((m : ℝ) * s)) * (4 * ‖z‖ ^ (-1 : ℝ)) =
          (C ^ m * 4) * (‖z‖ ^ ((m : ℝ) * s) * ‖z‖ ^ (-1 : ℝ)) by ring,
          ← Real.rpow_add hz0, show (m : ℝ) * s + (-1 : ℝ) = δ by dsimp only [δ]; ring])
    · rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith))]
      have hfm : ‖Complex.bcfZeroExtend f₀.1 z‖ ^ m ≤ C ^ m * ‖z‖ ^ (-((m : ℝ) * s)) :=
        (pow_le_pow_left₀ (norm_nonneg _) ((hb z hz).trans (mul_le_mul_of_nonneg_left
          (min_le_right _ _) hC.le)) m).trans_eq (by
            rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ (-s)) m, ← Real.rpow_mul hz0.le]; congr 2; ring)
      have hrat : ‖1 + z‖ ^ 2 / ‖z‖ ≤ 4 * ‖z‖ ^ (1 : ℝ) :=
        (div_le_div_of_nonneg_right (h1z.trans (by nlinarith : (1 + ‖z‖) ^ 2 ≤ 4 * ‖z‖ ^ 2))
          hz0.le).trans_eq (by rw [Real.rpow_one]; field_simp [hz0.ne'])
      exact (mul_le_mul hfm hrat (by positivity) (by positivity)).trans_eq (by
        rw [show (C ^ m * ‖z‖ ^ (-((m : ℝ) * s))) * (4 * ‖z‖ ^ (1 : ℝ)) =
          (C ^ m * 4) * (‖z‖ ^ (-((m : ℝ) * s)) * ‖z‖ ^ (1 : ℝ)) by ring,
          ← Real.rpow_add hz0, show -((m : ℝ) * s) + (1 : ℝ) = -δ by dsimp only [δ]; ring])
  let h : Complex.HInftyBanachAlg (Complex.openSector θ) :=
    Complex.toHInftyBanachAlg ⟨hg_diff, C ^ m * 4, by positivity, fun z hz ↦
      (hg_decay z hz).trans ((mul_le_mul_of_nonneg_left (min_norm_rpow_le_one z hδ)
        (by positivity)).trans_eq (mul_one _))⟩
  refine ⟨m, hm0, h, Complex.mem_hInftyZeroIdeal_iff.mpr <| Complex.isSectorDecay_iff_min_rpow.mpr
    ⟨δ, hδ, C ^ m * 4, by positivity, fun z hz ↦ by
      rw [Complex.bcfZeroExtend_of_mem h.1 hz]; exact hg_decay z hz⟩, ?_⟩
  ext z; simp only [Subalgebra.coe_pow, Subalgebra.coe_mul, FunLike.coe_pow, FunLike.coe_mul,
    Pi.pow_apply, Pi.mul_apply, Complex.coe_sectorRegularizer_apply]
  change (f₀.1 z) ^ m = z.1 / (1 + z.1) ^ 2 * g z.1
  dsimp only [g]; rw [Complex.bcfZeroExtend_of_mem f₀.1 z.2]
  field_simp [one_add_ne_zero_of_mem_openSector hθ z.2, (Complex.mem_openSector_iff.mp z.2).1]

private lemma sub_const_eq_mul_linearFactor_of_root {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) {z : ℂ} (hz : z ∈ Complex.openSector θ) {μ : ℂ}
    (hfz : Complex.bcfZeroExtend f.1.1 z = μ) :
    ∃ g : Complex.extendedHInftySubalg θ hθ,
      (μ • (1 : Complex.extendedHInftySubalg θ hθ) - f) =
        g * (-((z + 1) • ⟨Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ),
          Complex.sectorResolvent_mem_extendedHInftySubalg hθ _⟩ + 1)) := by
  have hz' := Complex.mem_openSector_iff.mp hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz'.1
  set F : ℂ → ℂ := Complex.bcfZeroExtend f.1.1
  set q : ℂ → ℂ := dslope F z
  set G : ℂ → ℂ := fun w ↦ q w * (1 + w)
  have hopen := Complex.isOpen_openSector θ
  obtain ⟨f₀, hf₀, c, d, hf_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp f.2
  set c' : ℂ := -(μ - c)
  set d' : ℂ := c' - (μ - (c - d)) / z
  set H : ℂ → ℂ := fun w ↦ G w - c' - d' * (-1 - w)⁻¹
  have hH_diff : DifferentiableOn ℂ H (Complex.openSector θ) :=
    ((((Complex.differentiableOn_dslope (hopen.mem_nhds hz)).mpr f.1.2).mul
      ((differentiableOn_const 1).add differentiableOn_id)).sub (differentiableOn_const c')).sub
      ((differentiableOn_const d').mul (((differentiableOn_const (-1 : ℂ)).sub
        differentiableOn_id).inv fun w hw h0 ↦ one_add_ne_zero_of_mem_openSector hθ hw
          (by change (-1 : ℂ) - w = 0 at h0; linear_combination -h0)))
  obtain ⟨s, hs, Cf, hCf, hbf⟩ :=
    Complex.isSectorDecay_iff_min_rpow.mp (Complex.mem_hInftyZeroIdeal_iff.mp hf₀)
  set δ : ℝ := min s 1
  have hδ : 0 < δ := lt_min hs zero_lt_one
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set α : ℂ := (c - μ) * (2 + z) - d + (c - d - μ) / z
  have hH_clean : ∀ w ∈ Complex.openSector θ, w ≠ z →
      H w = (Complex.bcfZeroExtend f₀.1 w * (1 + w) + α * (w / (1 + w))) / (w - z) := by
    intro w hw hne
    have h1w := one_add_ne_zero_of_mem_openSector hθ hw
    have hnw : (-1 : ℂ) - w ≠ 0 := fun h0 ↦ h1w (by linear_combination -h0)
    have hFw : F w = Complex.bcfZeroExtend f₀.1 w + c + d * (-1 - w)⁻¹ := by
      dsimp only [F]; rw [hf_eq]; exact Complex.bcfZeroExtend_decomp_apply hθ hw
    have hGw : G w = (F w - μ) * (1 + w) / (w - z) := by
      dsimp only [G, q]; rw [dslope_of_ne _ hne, slope_def_field, hfz]; ring
    dsimp only [H, c', d', α]; rw [hGw, hFw]
    field_simp [h1w, hnw, hz'.1, sub_ne_zero.mpr hne]; ring
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  set r₁ : ℝ := min (r / 2) (‖z‖ / 2)
  have hr₁ : 0 < r₁ := lt_min (half_pos hr0) (half_pos hz0)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall z r₁).exists_bound_of_continuousOn
    (hH_diff.continuousOn.mono ((Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0))).trans hball))
  set c₁ : ℝ := min (r₁ / (1 + max 1 (2 * ‖z‖))) (1 / 4)
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by norm_num)
  set m_ball : ℝ := min ((‖z‖ / 2) ^ δ) ((2 * ‖z‖) ^ (-δ))
  have hm_ball : 0 < m_ball := lt_min (by positivity) (by positivity)
  set C_H : ℝ := max (max M₁ 0 / m_ball) ((Cf + ‖α‖ * (Real.cos (θ / 2))⁻¹) / c₁) + 1
  have hCH : 0 < C_H := by positivity
  have hH_dec : ∀ w ∈ Complex.openSector θ, ‖H w‖ ≤ C_H * min (‖w‖ ^ δ) (‖w‖ ^ (-δ)) := by
    intro w hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hw).1
    by_cases hbw : w ∈ Metric.closedBall z r₁
    · have hdw : ‖w - z‖ ≤ ‖z‖ / 2 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hbw : ‖w - z‖ ≤ r₁).trans
          (min_le_right _ _)
      have hmin_ge : m_ball ≤ min (‖w‖ ^ δ) (‖w‖ ^ (-δ)) := le_min
        ((min_le_left _ _).trans (Real.rpow_le_rpow (by positivity)
          (by have := norm_sub_norm_le z w; rw [norm_sub_rev] at this; linarith) hδ.le))
        ((min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hw0
          (by have := norm_sub_norm_le w z; linarith) (by linarith)))
      have hle : max M₁ 0 / m_ball ≤ C_H := by
        have := le_max_left (max M₁ 0 / m_ball) ((Cf + ‖α‖ * (Real.cos (θ / 2))⁻¹) / c₁)
        linarith [show C_H = _ from rfl]
      calc ‖H w‖ ≤ max M₁ 0 := (hM₁ w hbw).trans (le_max_left _ _)
        _ = (max M₁ 0 / m_ball) * m_ball := by field_simp [hm_ball.ne']
        _ ≤ C_H * min (‖w‖ ^ δ) (‖w‖ ^ (-δ)) := mul_le_mul hle hmin_ge hm_ball.le hCH.le
    · have hgt : r₁ < ‖w - z‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hbw; exact hbw
      have hwz_lb : c₁ * (1 + ‖w‖) ≤ ‖w - z‖ := by
        rcases le_or_gt ‖w‖ (max 1 (2 * ‖z‖)) with hle | hgt'
        · exact (mul_le_mul (min_le_left _ _) (by linarith) (by positivity) (by positivity)).trans
            ((div_mul_cancel₀ r₁ (by positivity)).le.trans hgt.le)
        · have h1 := (le_max_left 1 (2 * ‖z‖)).trans hgt'.le
          have h2 := (le_max_right 1 (2 * ‖z‖)).trans hgt'.le
          have h3 := norm_sub_norm_le w z
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (by linarith)
      rw [hH_clean w hw (sub_ne_zero.mp (norm_pos_iff.mp (hr₁.trans hgt))), norm_div]
      have hf_d : ‖Complex.bcfZeroExtend f₀.1 w‖ ≤ Cf * min (‖w‖ ^ δ) (‖w‖ ^ (-δ)) :=
        (hbf w hw).trans <| mul_le_mul_of_nonneg_left (by
          rcases le_or_gt ‖w‖ 1 with hw1 | hw1
          · exact le_min
              ((min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (min_le_left s 1)))
              ((min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by linarith)))
          · exact le_min
              ((min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith)))
              ((min_le_right _ _).trans
                (Real.rpow_le_rpow_of_exponent_le hw1.le (neg_le_neg (min_le_left s 1))))) hCf.le
      have ht1 : ‖Complex.bcfZeroExtend f₀.1 w * (1 + w)‖ / (c₁ * (1 + ‖w‖)) ≤
          (Cf / c₁) * min (‖w‖ ^ δ) (‖w‖ ^ (-δ)) := by
        rw [norm_mul, div_le_iff₀ (by positivity)]
        exact (mul_le_mul hf_d ((norm_add_le 1 w).trans_eq (by rw [norm_one])) (norm_nonneg _)
          (by positivity)).trans_eq (by field_simp [hc₁.ne'])
      have ht2 : ‖α * (w / (1 + w))‖ / (c₁ * (1 + ‖w‖)) ≤
          (‖α‖ * (Real.cos (θ / 2))⁻¹ / c₁) * min (‖w‖ ^ δ) (‖w‖ ^ (-δ)) := by
        rw [norm_mul, div_le_iff₀ (by positivity)]
        calc _ ≤ ‖α‖ * ((Real.cos (θ / 2))⁻¹ * (‖w‖ / (1 + ‖w‖))) :=
              mul_le_mul_of_nonneg_left (norm_div_one_add_le hθ hw) (norm_nonneg _)
          _ = (‖α‖ * (Real.cos (θ / 2))⁻¹ / c₁) * (‖w‖ / (1 + ‖w‖) ^ 2) * (c₁ * (1 + ‖w‖)) := by
              field_simp [hc₁.ne', (show (0 : ℝ) < 1 + ‖w‖ by positivity).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (norm_div_one_add_sq_le_min_rpow hw0 hδ (min_le_right s 1)) (by positivity))
              (by positivity)
      have hle : (Cf + ‖α‖ * (Real.cos (θ / 2))⁻¹) / c₁ ≤ C_H := by
        have := le_max_right (max M₁ 0 / m_ball) ((Cf + ‖α‖ * (Real.cos (θ / 2))⁻¹) / c₁)
        linarith [show C_H = _ from rfl]
      exact ((div_le_div₀ (by positivity) (norm_add_le _ _) (by positivity) hwz_lb).trans_eq
        (add_div _ _ _)).trans (((add_le_add ht1 ht2).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right hle (le_min (by positivity) (by positivity))))
  let h₀ : Complex.HInftyBanachAlg (Complex.openSector θ) :=
    Complex.toHInftyBanachAlg ⟨hH_diff, C_H, hCH.le, fun w hw ↦
      (hH_dec w hw).trans ((mul_le_mul_of_nonneg_left (min_norm_rpow_le_one w hδ) hCH.le).trans_eq
        (mul_one _))⟩
  have hh₀_mem : h₀ ∈ Complex.HInftyZeroIdeal θ :=
    Complex.mem_hInftyZeroIdeal_iff.mpr <| Complex.isSectorDecay_iff_min_rpow.mpr
      ⟨δ, hδ, C_H, hCH, fun w hw ↦ by rw [Complex.bcfZeroExtend_of_mem h₀.1 hw]; exact hH_dec w hw⟩
  set R₁ := Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ)
  refine ⟨⟨h₀ + c' • 1 + d' • R₁,
    Complex.mem_extendedHInftySubalg_iff.mpr ⟨h₀, hh₀_mem, c', d', rfl⟩⟩, ?_⟩
  apply Subtype.ext; ext w
  have h1w := one_add_ne_zero_of_mem_openSector hθ w.2
  have hnw : (-1 : ℂ) - w.1 ≠ 0 := fun h0 ↦ h1w (by linear_combination -h0)
  have hfac : -((z + 1) * (-1 - w.1)⁻¹ + 1) = (z - w.1) / (1 + w.1) := by
    field_simp [h1w, hnw]; ring
  have hds : (w.1 - z) * q w.1 = F w.1 - μ := by
    rw [← hfz]; simpa [q, smul_eq_mul] using sub_smul_dslope F z w.1
  have hgw : (h₀ + c' • (1 : Complex.HInftyBanachAlg (Complex.openSector θ)) + d' • R₁).1 w =
      G w.1 := by
    rw [← Complex.bcfZeroExtend_of_mem _ w.2, Complex.bcfZeroExtend_decomp_apply hθ w.2,
      Complex.bcfZeroExtend_of_mem h₀.1 w.2]
    change H w.1 + c' + d' * (-1 - w.1)⁻¹ = G w.1; dsimp only [H]; ring
  simp only [Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_one, Subalgebra.coe_mul,
    Subalgebra.coe_neg, Subalgebra.coe_add, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_one,
    FunLike.coe_mul, FunLike.coe_neg, FunLike.coe_add, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    Pi.mul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul, Complex.coe_sectorResolvent_apply]
  change μ * 1 - f.1.1 w = (h₀ + c' • 1 + d' • R₁).1 w * -((z + 1) * (-1 - w.1)⁻¹ + 1)
  rw [hfac, hgw, mul_one, show f.1.1 w = F w.1 from (Complex.bcfZeroExtend_of_mem f.1.1 w.2).symm]
  dsimp only [G]
  calc μ - F w.1 = -((w.1 - z) * q w.1) := by rw [hds]; ring
    _ = q w.1 * (1 + w.1) * ((z - w.1) / (1 + w.1)) := by field_simp [h1w]; ring

end PrivateHelpers

/-! ### Part 2: Spectral Mapping Theorems, Weierstrass Factorization, Index Sum, Point Spectrum -/

namespace IsSectorialOfAngle

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →ₗ.[ℂ] X} {ω : ℝ}

private lemma neg_one_mem_resolventSet_of_sectorial (hA : A.IsSectorialOfAngle ω) :
    (-1 : ℂ) ∈ A.resolventSet := by simpa using hA.neg_ofReal_mem_resolventSet zero_lt_one

private lemma mem_openSector_of_mem_spectrum (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ)
    {z : ℂ} (hz : z ∈ A.spectrum) (hz0 : z ≠ 0) : z ∈ Complex.openSector θ :=
  Complex.mem_openSector_iff.mpr ⟨hz0, lt_of_le_of_lt
    ((Complex.mem_closedSector_iff.mp (hA.spectrum_subset hz)).resolve_left hz0) hωθ⟩

private lemma char_eval_extendedHInftySubalg {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hA : A.IsSectorialOfAngle ω) (ψ : Complex.extendedHInftySubalg θ hθ →ₐ[ℂ] ℂ) (μ : ℂ)
    (hψ_R1 : ψ ⟨Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ),
      Complex.sectorResolvent_mem_extendedHInftySubalg hθ _⟩ = μ)
    (hψ_phi : ψ ⟨Complex.sectorRegularizer θ hθ,
      Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ
        (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)⟩ = -μ - μ ^ 2)
    (f : Complex.extendedHInftySubalg θ hθ) :
    (μ = 0 → ψ f = Complex.extendedHInftyEval hθ f ∞) ∧
    (μ ≠ 0 → -1 - μ⁻¹ ∈ A.spectrum → ψ f = Complex.extendedHInftyEval hθ f ((-1 - μ⁻¹ : ℂ))) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set R₁_sub : Complex.extendedHInftySubalg θ hθ :=
    ⟨Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ),
      Complex.sectorResolvent_mem_extendedHInftySubalg hθ _⟩
  have hψ_f0 : -μ - μ ^ 2 = 0 → ∀ f₀ : Complex.HInftyBanachAlg (Complex.openSector θ),
      (hf₀ : f₀ ∈ Complex.HInftyZeroIdeal θ) →
      ψ ⟨f₀, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf₀⟩ = 0 := by
    intro hphi0 f₀ hf₀
    obtain ⟨m, hm0, h, hh, hpow⟩ := sectorRegularizer_div_mem_hInftyZeroIdeal hθ hf₀
    have hmap := congrArg ψ (show (⟨f₀, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf₀⟩ :
        Complex.extendedHInftySubalg θ hθ) ^ m =
        ⟨Complex.sectorRegularizer θ hθ, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ
          (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)⟩ *
          ⟨h, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hh⟩ from Subtype.ext hpow)
    rw [alg_pow ψ, alg_mul ψ, hψ_phi, hphi0, zero_mul] at hmap
    exact (pow_eq_zero_iff hm0.ne').mp hmap
  obtain ⟨f₀, hf₀, c, d, hf_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp f.2
  have hf_sub : f = ⟨f₀, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf₀⟩ +
      c • 1 + d • R₁_sub := Subtype.ext hf_eq
  refine ⟨fun hμ0 ↦ ?_, fun hμ0 hz_spec ↦ ?_⟩
  · rw [Complex.extendedHInftyEval_infty,
      Complex.extendedHInftyLimitAtInfty_eq_of_decomp hθ0 hθ f hf₀ hf_eq, hf_sub,
      alg_add ψ, alg_add ψ, alg_smul ψ, alg_smul ψ, alg_one ψ,
      hψ_f0 (by simp [hμ0]) f₀ hf₀, hψ_R1, hμ0]; simp
  · set z : ℂ := -1 - μ⁻¹
    by_cases hz0 : z = 0
    · have hμ1 : μ = -1 := by
        simpa using congrArg Inv.inv (show μ⁻¹ = -1 by linear_combination -hz0)
      rw [hz0, Complex.extendedHInftyEval_zero,
        Complex.extendedHInftyLimitAtZero_eq_of_decomp hθ0 hθ f hf₀ hf_eq, hf_sub,
        alg_add ψ, alg_add ψ, alg_smul ψ, alg_smul ψ, alg_one ψ,
        hψ_f0 (by rw [hμ1]; norm_num) f₀ hf₀, hψ_R1, hμ1]; simp [sub_eq_add_neg]
    · have hzo := mem_openSector_of_mem_spectrum hA hωθ hz_spec hz0
      obtain ⟨g, hg_fac⟩ := sub_const_eq_mul_linearFactor_of_root hθ0 hθ f hzo rfl
      have hmap := congrArg ψ hg_fac
      have hfac0 : (z + 1) * μ + 1 = 0 := by dsimp only [z]; field_simp [hμ0]; ring
      rw [extAlg_sub ψ, alg_smul ψ, alg_one ψ, alg_mul ψ, extAlg_neg ψ, alg_add ψ, alg_smul ψ,
        alg_one ψ, hψ_R1, smul_eq_mul, smul_eq_mul, mul_one, hfac0, neg_zero, mul_zero,
        sub_eq_zero] at hmap
      rw [Complex.extendedHInftyEval_coe_of_mem_openSector hθ f hzo]; exact hmap.symm

private lemma eval_mem_spectrum_pi [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    {B : Type*} [Ring B] [Algebra ℂ B] (π : (X →L[ℂ] X) →ₐ[ℂ] B)
    (f : Complex.extendedHInftySubalg θ hθ) (z : OnePoint ℂ)
    (hz : match z with
      | ∞ => (0 : ℂ) ∈ _root_.spectrum ℂ (π (A.resolvent (-1)))
      | (w : ℂ) => w ∈ A.spectrum ∧ ¬ IsUnit ((w + 1) • π (A.resolvent (-1)) + 1)) :
    Complex.extendedHInftyEval hθ f z ∈ _root_.spectrum ℂ (π (A.extendedSectorCalc ω θ hθ f)) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set u := π.comp (hA.extendedSectorCalcAlgHom hωθ hθ)
  have hu_apply : ∀ g, u g = π (A.extendedSectorCalc ω θ hθ g) := fun g ↦
    congrArg π (hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ g)
  set R₁_sub : Complex.extendedHInftySubalg θ hθ :=
    ⟨Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ),
      Complex.sectorResolvent_mem_extendedHInftySubalg hθ _⟩
  set φ_sub : Complex.extendedHInftySubalg θ hθ :=
    ⟨Complex.sectorRegularizer θ hθ, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ
      (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)⟩
  have hu_R1 : u R₁_sub = π (A.resolvent (-1)) := by
    rw [hu_apply, hA.extendedSectorCalc_sectorResolvent hωθ hθ]
  obtain ⟨f₀, hf₀, c, d, hf_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp f.2
  rw [spectrum.mem_iff]; intro hunit
  have hsub_unit : IsUnit (u (Complex.extendedHInftyEval hθ f z • 1 - f)) := by
    rwa [extAlg_sub u, alg_smul u, alg_one u, hu_apply, ← Algebra.algebraMap_eq_smul_one]
  have hphi_eq : φ_sub = R₁_sub * (-(1 + R₁_sub)) := Subtype.ext (by
    set R₁ := Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ)
    change Complex.sectorRegularizer θ hθ = R₁ * -(1 + R₁)
    rw [show R₁ * -(1 + R₁) = -(R₁ + R₁ * R₁) by ring,
      Complex.sectorResolvent_neg_one_sq hθ]; abel)
  have hbinom_unit : ∀ (T_sub K_sub : Complex.extendedHInftySubalg θ hθ), φ_sub = T_sub * K_sub →
      IsUnit (u (⟨f₀, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf₀⟩ + d • T_sub)) →
      IsUnit (u T_sub) := by
    intro T_sub K_sub hTK hU
    obtain ⟨m, _, h, hh, hpow⟩ := sectorRegularizer_div_mem_hInftyZeroIdeal hθ hf₀
    set F_sub : Complex.extendedHInftySubalg θ hθ :=
      ⟨f₀, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf₀⟩
    have hpow' : F_sub ^ m =
        T_sub * (K_sub * ⟨h, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hh⟩) := by
      rw [← mul_assoc, ← hTK]; exact Subtype.ext hpow
    have hpow_alg : (d • T_sub + F_sub) ^ m = T_sub * ((∑ k ∈ Finset.range m,
        (d : ℂ) • ((d • T_sub) ^ k * F_sub ^ (m - (k + 1)) * (m.choose (k + 1)))) +
        K_sub * ⟨h, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hh⟩) := by
      rw [add_pow, Finset.sum_range_succ', mul_add, ← hpow', Finset.mul_sum]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, _root_.pow_zero,
        one_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]; congr 1; ring
    have hU' : IsUnit (u ((d • T_sub + F_sub) ^ m)) := by rw [add_comm, alg_pow u]; exact hU.pow m
    rw [hpow_alg, alg_mul u] at hU'
    exact ((Commute.map (Commute.all _ _) u).isUnit_mul_iff.mp hU').1
  cases z with
  | infty =>
    rw [Complex.extendedHInftyEval_infty,
      Complex.extendedHInftyLimitAtInfty_eq_of_decomp hθ0 hθ f hf₀ hf_eq,
      show c • (1 : Complex.extendedHInftySubalg θ hθ) - f =
        -(⟨f₀, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf₀⟩ + d • R₁_sub) from
        Subtype.ext (by change c • 1 - f.1 = -(f₀ + d • _); rw [hf_eq]; abel),
      extAlg_neg u, IsUnit.neg_iff] at hsub_unit
    have hunit_R := hbinom_unit R₁_sub (-(1 + R₁_sub)) hphi_eq hsub_unit
    rw [hu_R1] at hunit_R
    exact (spectrum.mem_iff.mp hz) (by simpa only [_root_.map_zero, zero_sub, IsUnit.neg_iff] using
      hunit_R)
  | coe w =>
    obtain ⟨hw_spec, hw_nunit⟩ := hz
    by_cases hw0 : w = 0
    · subst hw0
      rw [Complex.extendedHInftyEval_zero,
        Complex.extendedHInftyLimitAtZero_eq_of_decomp hθ0 hθ f hf₀ hf_eq,
        show (c - d) • (1 : Complex.extendedHInftySubalg θ hθ) - f =
          -(⟨f₀, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf₀⟩ + d • (1 + R₁_sub)) from
          Subtype.ext (by change (c - d) • 1 - f.1 = -(f₀ + d • (1 + _))
                          rw [hf_eq, sub_smul, smul_add]; abel),
        extAlg_neg u, IsUnit.neg_iff] at hsub_unit
      have hunit_S := hbinom_unit (1 + R₁_sub) (-R₁_sub) (by rw [hphi_eq]; ring) hsub_unit
      rw [alg_add u, alg_one u, hu_R1, add_comm] at hunit_S
      exact hw_nunit (by simpa only [zero_add, one_smul] using hunit_S)
    · have hwo := mem_openSector_of_mem_spectrum hA hωθ hw_spec hw0
      rw [Complex.extendedHInftyEval_coe_of_mem_openSector hθ f hwo] at hsub_unit
      obtain ⟨g, hfac⟩ := sub_const_eq_mul_linearFactor_of_root hθ0 hθ f hwo rfl
      rw [hfac, alg_mul u, (Commute.map (Commute.all _ _) u).isUnit_mul_iff, extAlg_neg u,
        IsUnit.neg_iff, alg_add u, alg_smul u, alg_one u, hu_R1] at hsub_unit
      exact hw_nunit hsub_unit.2

private lemma spectrum_pi_subset_eval [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (π : (X →L[ℂ] X) →ₐ[ℂ] B) (E : Set (OnePoint ℂ))
    (hE_inf : (0 : ℂ) ∈ _root_.spectrum ℂ (π (A.resolvent (-1))) → ∞ ∈ E)
    (hE_fin : ∀ μ : ℂ, μ ≠ 0 → μ ∈ _root_.spectrum ℂ (π (A.resolvent (-1))) →
      -1 - μ⁻¹ ∈ A.spectrum ∧ ((-1 - μ⁻¹ : ℂ) : OnePoint ℂ) ∈ E)
    (f : Complex.extendedHInftySubalg θ hθ) :
    _root_.spectrum ℂ (π (A.extendedSectorCalc ω θ hθ f)) ⊆
      Complex.extendedHInftyEval hθ f '' E := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  have hneg1 := neg_one_mem_resolventSet_of_sectorial hA
  intro ν hν
  set S_op : Set (X →L[ℂ] X) :=
    {T | (∃ z ∈ A.resolventSet, T = A.resolvent z) ∨
      (∃ f₀ : Complex.HInftyBanachAlg (Complex.openSector θ),
        f₀ ∈ Complex.HInftyZeroIdeal θ ∧ T = A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.1))}
  have hS_op : ∀ a ∈ S_op, ∀ b ∈ S_op, a * b = b * a := by
    intro a ha b hb
    rcases ha with ⟨z₁, hz₁, rfl⟩ | ⟨f₀, hf₀, rfl⟩ <;>
    rcases hb with ⟨z₂, hz₂, rfl⟩ | ⟨g₀, hg₀, rfl⟩
    · exact resolvent_comm hz₁ hz₂
    · exact hA.sectorCalc_comm_resolvent hωθ hθ.le hz₁ g₀.2 (Complex.mem_hInftyZeroIdeal_iff.mp hg₀)
    · exact (hA.sectorCalc_comm_resolvent hωθ hθ.le hz₂ f₀.2
        (Complex.mem_hInftyZeroIdeal_iff.mp hf₀)).symm
    · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← hA.sectorCalc_mul hωθ hθ.le hf₀ hg₀, ← hA.sectorCalc_mul hωθ hθ.le hg₀ hf₀, mul_comm]
  set S : Set B := π '' S_op
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [← alg_mul π, ← alg_mul π, hS_op a ha b hb]
  set 𝒜 := Subalgebra.centralizer ℂ (Set.centralizer S)
  have hS_sub : S ⊆ 𝒜 := fun s hs y hy ↦ (hy s hs).symm
  have hmem_u : ∀ g : Complex.extendedHInftySubalg θ hθ,
      (π.comp (hA.extendedSectorCalcAlgHom hωθ hθ)) g ∈ 𝒜 := fun g ↦ by
    change π (hA.extendedSectorCalcAlgHom hωθ hθ g) ∈ 𝒜
    rw [hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ]
    obtain ⟨g₀, hg₀, c, d, hg_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp g.2
    rw [A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ g hg₀ hg_eq, ← ContinuousLinearMap.one_def,
      alg_add π, alg_add π, alg_smul π, alg_smul π, alg_one π]
    exact 𝒜.add_mem (𝒜.add_mem (hS_sub ⟨_, Or.inr ⟨g₀, hg₀, rfl⟩, rfl⟩)
      (𝒜.smul_mem 𝒜.one_mem c)) (𝒜.smul_mem (hS_sub ⟨_, Or.inl ⟨-1, hneg1, rfl⟩, rfl⟩) d)
  let u𝒜 := (π.comp (hA.extendedSectorCalcAlgHom hωθ hθ)).codRestrict 𝒜 hmem_u
  obtain ⟨χ, hχ⟩ := (mem_spectrum_iff_exists_char_on_bicommutant hS (u𝒜 f) ν).mp (by
    change ν ∈ _root_.spectrum ℂ (π (hA.extendedSectorCalcAlgHom hωθ hθ f))
    rwa [hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ])
  set R₁_𝒜 : 𝒜 := ⟨π (A.resolvent (-1)), hS_sub ⟨_, Or.inl ⟨-1, hneg1, rfl⟩, rfl⟩⟩
  set μ : ℂ := χ R₁_𝒜
  have hμ_spec : μ ∈ _root_.spectrum ℂ (π (A.resolvent (-1))) :=
    (mem_spectrum_iff_exists_char_on_bicommutant hS R₁_𝒜 μ).mpr ⟨χ, rfl⟩
  have hψ_R1 : (χ.comp u𝒜) ⟨Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ),
      Complex.sectorResolvent_mem_extendedHInftySubalg hθ _⟩ = μ :=
    congrArg χ (Subtype.ext (by
      change π (hA.extendedSectorCalcAlgHom hωθ hθ _) = π (A.resolvent (-1))
      rw [hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ,
        hA.extendedSectorCalc_sectorResolvent hωθ hθ]))
  have hψ_phi : (χ.comp u𝒜) ⟨Complex.sectorRegularizer θ hθ,
      Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ
        (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)⟩ = -μ - μ ^ 2 := by
    have heq : u𝒜 ⟨Complex.sectorRegularizer θ hθ,
        Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ
          (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)⟩ = -R₁_𝒜 - R₁_𝒜 * R₁_𝒜 :=
      Subtype.ext (by
        change π (hA.extendedSectorCalcAlgHom hωθ hθ _) =
          -π (A.resolvent (-1)) - π (A.resolvent (-1)) * π (A.resolvent (-1))
        rw [hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ,
          A.extendedSectorCalc_of_mem_hInftyZeroIdeal ω hθ0 hθ
            (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ),
          hA.sectorCalc_sectorRegularizer hωθ hθ, ← ContinuousLinearMap.mul_def,
          alg_sub π, alg_neg π, alg_mul π])
    change χ (u𝒜 _) = -μ - μ ^ 2; rw [heq, alg_sub χ, alg_neg χ, alg_mul χ, sq]
  have heval := char_eval_extendedHInftySubalg hωθ hθ hA (χ.comp u𝒜) μ hψ_R1 hψ_phi f
  by_cases hμ0 : μ = 0
  · exact ⟨∞, hE_inf (hμ0 ▸ hμ_spec), (heval.1 hμ0).symm.trans hχ⟩
  · obtain ⟨hz_spec, hz_E⟩ := hE_fin μ hμ0 hμ_spec
    exact ⟨((-1 - μ⁻¹ : ℂ) : OnePoint ℂ), hz_E, (heval.2 hμ0 hz_spec).symm.trans hχ⟩

/-- **Spectral Mapping Theorem for the extended Dunford–Riesz functional calculus**
(unconditional): $\sigma(f(A)) = \tilde{f}(\tilde{\sigma}(A))$. -/
theorem spectrum_extendedSectorCalc [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ) :
    _root_.spectrum ℂ (A.extendedSectorCalc ω θ hθ f) =
      Complex.extendedHInftyEval hθ f '' A.extendedSpectrum := by
  have hneg1 := neg_one_mem_resolventSet_of_sectorial hA
  refine Subset.antisymm (spectrum_pi_subset_eval hA hωθ hθ (AlgHom.id ℂ _) A.extendedSpectrum
      (zero_mem_spectrum_resolvent_iff hneg1).mp (fun μ hμ0 hμ ↦ by
        have hz : -1 - μ⁻¹ ∈ A.spectrum := by
          rw [mem_spectrum_iff, ← TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hneg1 hμ0]
          exact not_not.mpr hμ
        exact ⟨hz, (coe_mem_extendedSpectrum_iff A _).mpr hz⟩) f) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine eval_mem_spectrum_pi hA hωθ hθ (AlgHom.id ℂ _) f z ?_
  cases z with
  | infty => exact (zero_mem_spectrum_resolvent_iff hneg1).mpr hz
  | coe w =>
    rw [coe_mem_extendedSpectrum_iff] at hz
    refine ⟨hz, fun hu ↦ (A.mem_spectrum_iff w).mp hz ?_⟩
    rw [TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent hneg1]
    rwa [show (1 : X →L[ℂ] X) - ((-1 : ℂ) - w) • A.resolvent (-1) =
      (w + 1) • A.resolvent (-1) + 1 by
        rw [show (-1 : ℂ) - w = -(w + 1) by ring, neg_smul, sub_neg_eq_add, add_comm]]

/-- **Essential Spectral Mapping Theorem for the extended Dunford–Riesz functional calculus**
(unconditional): $\sigma_{\mathrm{ess}}(f(A)) = \tilde{f}(\tilde{\sigma}_{\mathrm{ess}}(A))$. -/
theorem essentialSpectrum_extendedSectorCalc [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ) :
    ContinuousLinearMap.essentialSpectrum ℂ (A.extendedSectorCalc ω θ hθ f) =
      Complex.extendedHInftyEval hθ f '' A.extendedEssentialSpectrum := by
  have hneg1 := neg_one_mem_resolventSet_of_sectorial hA
  rw [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk]
  set π := ContinuousLinearMap.calkinMk ℂ X
  refine Subset.antisymm (spectrum_pi_subset_eval hA hωθ hθ π A.extendedEssentialSpectrum
      (fun h0 ↦ (zero_mem_essentialSpectrum_resolvent_iff hneg1).mp
        (by rwa [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk]))
      (fun μ hμ0 hμ ↦ by
        have hz_ess := (mem_essentialSpectrum_resolvent_iff hneg1 hμ0).mp
          (by rwa [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk])
        exact ⟨essentialSpectrum_subset_spectrum A hz_ess,
          (coe_mem_extendedEssentialSpectrum_iff A _).mpr hz_ess⟩) f) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine eval_mem_spectrum_pi hA hωθ hθ π f z ?_
  cases z with
  | infty =>
    rw [← ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk]
    exact (zero_mem_essentialSpectrum_resolvent_iff hneg1).mpr hz
  | coe w =>
    rw [coe_mem_extendedEssentialSpectrum_iff] at hz
    refine ⟨essentialSpectrum_subset_spectrum A hz, fun hu ↦ (A.mem_essentialSpectrum_iff).mp hz ?_⟩
    rw [isFredholmShift_iff_isFredholm_normalizedShift hneg1]
    have heq : (w + 1) • π (A.resolvent (-1)) + 1 =
        π ((w - (-1 : ℂ)) • A.resolvent (-1) + ContinuousLinearMap.id ℂ X) := by
      rw [sub_neg_eq_add, ← ContinuousLinearMap.one_def, alg_add π, alg_smul π, alg_one π]
    rwa [heq, ContinuousLinearMap.isUnit_calkinMk_iff_isFredholm] at hu

/-! ### Weierstrass finite-order factorization, Fredholm index sum, and point spectrum -/

private lemma finite_zeroSet_of_notMem_endpoints [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ)
    {μ : ℂ} (h0_ok : μ ≠ Complex.extendedHInftyLimitAtZero hθ f ∨ (0 : ℂ) ∉ A.spectrum)
    (hinf_ok : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f ∨ ∞ ∉ A.extendedSpectrum)
    (hf_ne : f ≠ μ • 1) :
    let M := {z ∈ A.spectrum | Complex.extendedHInftyEval hθ f (z : OnePoint ℂ) = μ}
    M.Finite ∧ M ⊆ Complex.openSector θ ∧
      ∀ z ∈ M, ∃ n : ℕ, 0 < n ∧
        meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z = (n : ℤ) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set M := {z ∈ A.spectrum | Complex.extendedHInftyEval hθ f (z : OnePoint ℂ) = μ}
  have hM_open : M ⊆ Complex.openSector θ := fun z ⟨hz_spec, hfz⟩ ↦ by
    by_cases hz0 : z = 0
    · exfalso; subst hz0; rw [Complex.extendedHInftyEval_zero] at hfz
      exact h0_ok.elim (· hfz.symm) (· hz_spec)
    · exact mem_openSector_of_mem_spectrum hA hωθ hz_spec hz0
  have hbound_zero : ∃ r > 0, ∀ z ∈ M, r ≤ ‖z‖ := by
    rcases h0_ok with hμ0 | h0_not
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp <|
        (Complex.tendsto_openSector_extendedHInftyLimitAtZero hθ0 hθ f).eventually_ne hμ0.symm
      refine ⟨r, hr, fun z hz ↦ by_contra fun hlt ↦ ?_⟩
      have hmem : z ∈ Metric.ball 0 r ∩ Complex.openSector θ :=
        ⟨by simpa [Metric.mem_ball] using not_le.mp hlt, hM_open hz⟩
      exact hball hmem (by
        simpa [Complex.extendedHInftyEval_coe_of_mem_openSector hθ f (hM_open hz)] using hz.2)
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp A.isOpen_resolventSet 0
        (not_not.mp ((A.mem_spectrum_iff 0).not.mp h0_not))
      exact ⟨r, hr, fun z hz ↦ by_contra fun hlt ↦ (A.mem_spectrum_iff z).mp hz.1
        (hball (by simpa [Metric.mem_ball] using not_le.mp hlt))⟩
  have hbound_infty : ∃ R > 0, ∀ z ∈ M, ‖z‖ ≤ R := by
    rcases hinf_ok with hμinf | hinf_not
    · obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.mp <| Filter.mem_inf_principal.mp <|
        (Complex.tendsto_openSector_extendedHInftyLimitAtInfty hθ0 hθ f).eventually_ne hμinf.symm
      obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hS
      exact ⟨max R 1, by positivity, fun z hz ↦ by_contra fun hgt ↦
        hsub (hR ‖z‖ ((le_max_left R 1).trans (not_le.mp hgt).le)) (hM_open hz) (by
          simpa [Complex.extendedHInftyEval_coe_of_mem_openSector hθ f (hM_open hz)] using hz.2)⟩
    · rw [infty_mem_extendedSpectrum_iff, not_not] at hinf_not
      obtain ⟨hdom_top, T, hT⟩ := hinf_not
      obtain ⟨R, hR⟩ := (spectrum.isCompact (𝕜 := ℂ) T).isBounded.subset_closedBall 0
      refine ⟨max R 1, by positivity, fun z hz ↦ by_contra fun hgt ↦ ?_⟩
      obtain ⟨U, hU⟩ := spectrum.notMem_iff.mp fun hzs ↦
        not_le_of_gt (lt_of_le_of_lt (le_max_left R 1) (not_le.mp hgt))
          (by simpa [Metric.mem_closedBall] using hR hzs)
      have hU_app : ∀ v : X, (U : X →L[ℂ] X) v = z • v - T v := fun v ↦ by
        rw [hU, _root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      refine (A.mem_spectrum_iff z).mp hz.1 (mem_resolventSet_iff.mpr
        ⟨(↑U⁻¹ : X →L[ℂ] X), fun _ ↦ hdom_top ▸ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩)
      · rw [hT ⟨_, _⟩, ← hU_app, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          Units.mul_inv, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      · rw [hT x, ← hU_app, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          Units.inv_mul, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  obtain ⟨r, hr, hsmall⟩ := hbound_zero
  obtain ⟨R, _, hlarge⟩ := hbound_infty
  set F_sub : ℂ → ℂ := fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ
  have hF_an : AnalyticOnNhd ℂ F_sub (Complex.openSector θ) :=
    (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_openSector θ)).mpr
      (f.1.2.sub (differentiableOn_const μ))
  have ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ Complex.openSector θ, F_sub w₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hf_ne; apply Subtype.ext; ext w
    have h1 := sub_eq_zero.mp (hall w.1 w.2)
    rw [Complex.bcfZeroExtend_of_mem f.1.1 w.2] at h1
    simpa [Subalgebra.coe_smul, Subalgebra.coe_one] using h1
  have hM_fin : M.Finite := by
    set K : Set ℂ := A.spectrum ∩ (Metric.closedBall 0 R \ Metric.ball 0 r)
    have hK_cpct : IsCompact K := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_spectrum A).inter (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball))
      (Metric.isBounded_closedBall.subset (Set.inter_subset_right.trans Set.sdiff_subset))
    by_contra hinf
    obtain ⟨z, hzK, hzacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK_cpct
      (fun z hz ↦ ⟨hz.1, by simpa [Metric.mem_closedBall] using hlarge z hz,
        by simpa [Metric.mem_ball, not_lt] using hsmall z hz⟩)
    have hne0 : z ≠ 0 := fun h0 ↦ by subst h0; exact hzK.2.2 (by simpa [Metric.mem_ball] using hr)
    exact hw₀_ne (hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (Complex.isPreconnected_openSector θ) (mem_openSector_of_mem_spectrum hA hωθ hzK.1 hne0)
      ((accPt_iff_frequently_nhdsNE.mp hzacc).mono fun w hw ↦ sub_eq_zero.mpr (by
        simpa [Complex.extendedHInftyEval_coe_of_mem_openSector hθ f (hM_open hw)] using hw.2))
      hw₀_mem)
  refine ⟨hM_fin, hM_open, fun z hz ↦ ?_⟩
  have hzo := hM_open hz
  have hfz : F_sub z = 0 := sub_eq_zero.mpr (by
    simpa [Complex.extendedHInftyEval_coe_of_mem_openSector hθ f hzo] using hz.2)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp <|
    hF_an.analyticOrderAt_ne_top_of_isPreconnected (Complex.isPreconnected_openSector θ) hw₀_mem hzo
      (by rw [(hF_an _ hw₀_mem).analyticOrderAt_eq_zero.mpr hw₀_ne]; exact ENat.natCast_ne_top 0)
  exact ⟨n, Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero] at hn; exact ((hF_an z hzo).analyticOrderAt_eq_zero.mp hn.symm) hfz,
    by rw [(hF_an z hzo).meromorphicOrderAt_eq, ← hn]; rfl⟩

/-- For $\mu \notin \{f(0), f(\infty)\}$, the spectral preimage
$M_\mu = \{z \in \sigma(A) : \tilde{f}(z) = \mu\}$ is finite, contained in $\Sigma_\theta$, and
every $z \in M_\mu$ is a finite positive-order zero of $f - \mu$. -/
theorem finite_zeroSet_extendedSectorCalc [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ)
    {μ : ℂ} (hμ0 : μ ≠ Complex.extendedHInftyLimitAtZero hθ f)
    (hμinf : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f) :
    let M := {z ∈ A.spectrum | Complex.extendedHInftyEval hθ f (z : OnePoint ℂ) = μ}
    M.Finite ∧ M ⊆ Complex.openSector θ ∧
      ∀ z ∈ M, ∃ n : ℕ, 0 < n ∧
        meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z = (n : ℤ) :=
  finite_zeroSet_of_notMem_endpoints hA hωθ hθ f (Or.inl hμ0) (Or.inl hμinf) fun heq ↦
    hμinf (by
      have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
      rw [heq, Complex.extendedHInftyLimitAtInfty_smul hθ0 hθ,
        Complex.extendedHInftyLimitAtInfty_one hθ0 hθ, mul_one])

private lemma weierstrass_symbol_factorization_general [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) {μ : ℂ}
    (h0_ok : μ ≠ Complex.extendedHInftyLimitAtZero hθ f ∨ (0 : ℂ) ∉ A.spectrum)
    (hinf_ok : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f ∨ ∞ ∉ A.extendedSpectrum)
    (hf_ne : f ≠ μ • 1) :
    let hfin := finite_zeroSet_of_notMem_endpoints hA hωθ hθ f h0_ok hinf_ok hf_ne
    let M := hfin.1.toFinset
    let ord : ℂ → ℕ :=
      fun z ↦ (meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z).untop₀.toNat
    ∃ g : Complex.extendedHInftySubalg θ hθ,
      (μ • (1 : Complex.extendedHInftySubalg θ hθ) - f) =
        g * ∏ z ∈ M, (-((z + 1) • ⟨Complex.sectorResolvent θ
          (Complex.neg_one_notMem_closedSector hθ),
          Complex.sectorResolvent_mem_extendedHInftySubalg hθ _⟩ + 1)) ^ ord z ∧
      ∀ z ∈ A.extendedSpectrum, Complex.extendedHInftyEval hθ g z ≠ 0 := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set hfin := finite_zeroSet_of_notMem_endpoints hA hωθ hθ f h0_ok hinf_ok hf_ne
  set M := hfin.1.toFinset
  set ord : ℂ → ℕ :=
    fun z ↦ (meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z).untop₀.toNat
  set R₁_sub : Complex.extendedHInftySubalg θ hθ :=
    ⟨Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ),
      Complex.sectorResolvent_mem_extendedHInftySubalg hθ _⟩
  set L : ℂ → Complex.extendedHInftySubalg θ hθ := fun z ↦ -((z + 1) • R₁_sub + 1)
  have hAn : ∀ h : Complex.extendedHInftySubalg θ hθ, ∀ z ∈ Complex.openSector θ,
      AnalyticAt ℂ (Complex.bcfZeroExtend h.1.1) z := fun h z hz ↦
    ((Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_openSector θ)).mpr h.1.2) z hz
  have hL_val : ∀ z w : ℂ, w ∈ Complex.openSector θ →
      Complex.bcfZeroExtend (L z).1.1 w = (z - w) / (1 + w) := fun z w hw ↦ by
    have h1w := one_add_ne_zero_of_mem_openSector hθ hw
    have hnw : (-1 : ℂ) - w ≠ 0 := fun h0 ↦ h1w (by linear_combination -h0)
    change Complex.bcfZeroExtend (-((z + 1) • Complex.sectorResolvent θ _ + 1)).1 w = _
    rw [Complex.bcfZeroExtend_of_mem _ hw]
    simp only [Subalgebra.coe_neg, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one,
      FunLike.coe_neg, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_one, Pi.neg_apply,
      Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Complex.coe_sectorResolvent_apply]
    field_simp [h1w, hnw]; ring
  have hL_ord : ∀ z {w : ℂ}, w ∈ Complex.openSector θ →
      meromorphicOrderAt (Complex.bcfZeroExtend (L z).1.1) w =
        if w = z then (1 : ℤ) else (0 : ℤ) := by
    intro z w hw
    have h1w := one_add_ne_zero_of_mem_openSector hθ hw
    by_cases hwz : w = z
    · subst hwz; simp only [ite_true]
      refine (meromorphicOrderAt_eq_int_iff (hAn (L w) w hw).meromorphicAt).mpr
        ⟨fun u ↦ -(1 + u)⁻¹, ((analyticAt_const.add analyticAt_id).inv h1w).neg,
          neg_ne_zero.mpr (inv_ne_zero h1w), ?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((Complex.isOpen_openSector θ).mem_nhds hw)] with u hu
      rw [hL_val w u hu, zpow_one, smul_eq_mul]; ring
    · simp only [hwz, ite_false]
      rw [(hAn (L z) w hw).meromorphicOrderAt_eq,
        (hAn (L z) w hw).analyticOrderAt_eq_zero.mpr (by
          rw [hL_val z w hw]; exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hwz)) h1w)]; rfl
  have hmul_ord : ∀ (a b : Complex.extendedHInftySubalg θ hθ) {z : ℂ}, z ∈ Complex.openSector θ →
      meromorphicOrderAt (Complex.bcfZeroExtend (a * b).1.1) z =
        meromorphicOrderAt (Complex.bcfZeroExtend a.1.1) z +
          meromorphicOrderAt (Complex.bcfZeroExtend b.1.1) z := fun a b {z} hz ↦ by
    have hev : Complex.bcfZeroExtend (a * b).1.1 =ᶠ[𝓝[≠] z]
        Complex.bcfZeroExtend a.1.1 * Complex.bcfZeroExtend b.1.1 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((Complex.isOpen_openSector θ).mem_nhds hz)] with w hw
      exact Complex.bcfZeroExtend_mul_of_mem a.1 b.1 hw
    rw [meromorphicOrderAt_congr hev,
      meromorphicOrderAt_mul (hAn a z hz).meromorphicAt (hAn b z hz).meromorphicAt]
  have hpow_ord : ∀ (z : ℂ) (k : ℕ) {w : ℂ}, w ∈ Complex.openSector θ →
      meromorphicOrderAt (Complex.bcfZeroExtend (L z ^ k).1.1) w =
        if w = z then (k : ℤ) else (0 : ℤ) := by
    intro z k w hw; induction k with
    | zero =>
      rw [_root_.pow_zero, (hAn 1 w hw).meromorphicOrderAt_eq,
        (hAn 1 w hw).analyticOrderAt_eq_zero.mpr
          (by rw [Subalgebra.coe_one, Complex.bcfZeroExtend_one_of_mem hw]; exact one_ne_zero)]
      split_ifs <;> rfl
    | succ k ihk =>
      rw [pow_succ, hmul_ord _ _ hw, ihk, hL_ord z hw]
      split_ifs
      · norm_cast
      · simp
  have hprod_ord : ∀ (S : Finset ℂ) {w : ℂ}, w ∈ Complex.openSector θ →
      meromorphicOrderAt (Complex.bcfZeroExtend (∏ z ∈ S, L z ^ ord z).1.1) w =
        if w ∈ S then (ord w : ℤ) else (0 : ℤ) := by
    intro S w hw; induction S using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, ite_false]
      rw [(hAn 1 w hw).meromorphicOrderAt_eq,
        (hAn 1 w hw).analyticOrderAt_eq_zero.mpr
          (by rw [Subalgebra.coe_one, Complex.bcfZeroExtend_one_of_mem hw]; exact one_ne_zero)]; rfl
    | @insert x S hx ih =>
      rw [Finset.prod_insert hx, hmul_ord _ _ hw, hpow_ord x (ord x) hw, ih]
      by_cases hwx : w = x
      · subst hwx; simp [hx]
      · by_cases hwS : w ∈ S
        · simp [hwx, hwS]
        · simp [hwx, hwS]
  have hdiv_pow : ∀ (k : ℕ) (h : Complex.extendedHInftySubalg θ hθ) {z : ℂ},
      z ∈ Complex.openSector θ →
      (k : WithTop ℤ) ≤ meromorphicOrderAt (Complex.bcfZeroExtend h.1.1) z →
      ∃ h' : Complex.extendedHInftySubalg θ hθ, h = h' * L z ^ k := by
    intro k; induction k with
    | zero => exact fun h _ _ _ ↦ ⟨h, by simp⟩
    | succ k ih =>
      intro h z hz hord
      have hhz : Complex.bcfZeroExtend h.1.1 z = 0 := by_contra fun hne ↦ by
        have hpos : (0 : WithTop ℤ) < meromorphicOrderAt (Complex.bcfZeroExtend h.1.1) z :=
          lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) hord
        rw [(hAn h z hz).meromorphicOrderAt_eq,
          (hAn h z hz).analyticOrderAt_eq_zero.mpr hne] at hpos
        exact lt_irrefl _ hpos
      have hneg_z : Complex.bcfZeroExtend (-h).1.1 z = 0 := by
        rw [Complex.bcfZeroExtend_of_mem _ hz]; change -(h.1.1 ⟨z, hz⟩) = 0
        rw [← Complex.bcfZeroExtend_of_mem h.1.1 hz, hhz, neg_zero]
      obtain ⟨h₁, hh₁'⟩ := sub_const_eq_mul_linearFactor_of_root hθ0 hθ (-h) hz hneg_z
      have hh₁ : h = h₁ * L z := by
        apply Subtype.ext
        have h' := congrArg Subtype.val hh₁'
        rw [Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_one, Subalgebra.coe_neg,
          Subalgebra.coe_mul, zero_smul, zero_sub, neg_neg] at h'
        exact h'
      have hord₁ : (k : WithTop ℤ) ≤ meromorphicOrderAt (Complex.bcfZeroExtend h₁.1.1) z := by
        rw [hh₁, hmul_ord _ _ hz, hL_ord z hz] at hord
        simp only [ite_true] at hord
        cases ho : meromorphicOrderAt (Complex.bcfZeroExtend h₁.1.1) z with
        | top => exact le_top
        | coe n =>
          rw [ho, ← WithTop.coe_add, show ((k + 1 : ℕ) : WithTop ℤ) = ((k : ℤ) + 1 : ℤ) by
            norm_cast, WithTop.coe_le_coe] at hord
          exact WithTop.coe_le_coe.mpr (by omega)
      obtain ⟨h', hh'⟩ := ih h₁ hz hord₁
      exact ⟨h', by rw [hh₁, hh', pow_succ, mul_assoc]⟩
  have hsub_ord : ∀ {z : ℂ}, z ∈ Complex.openSector θ →
      meromorphicOrderAt
        (Complex.bcfZeroExtend (μ • (1 : Complex.extendedHInftySubalg θ hθ) - f).1.1) z =
        meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z := fun {z} hz ↦ by
    have hev : Complex.bcfZeroExtend
        (μ • (1 : Complex.extendedHInftySubalg θ hθ) - f).1.1 =ᶠ[𝓝[≠] z]
        -(fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((Complex.isOpen_openSector θ).mem_nhds hz)] with w hw
      rw [Complex.bcfZeroExtend_of_mem _ hw]; simp [Complex.bcfZeroExtend_of_mem f.1.1 hw]
    rw [meromorphicOrderAt_congr hev, ← meromorphicOrderAt_neg]
  have hdiv_finset : ∀ S : Finset ℂ, S ⊆ M → ∃ g : Complex.extendedHInftySubalg θ hθ,
      (μ • (1 : Complex.extendedHInftySubalg θ hθ) - f) = g * ∏ z ∈ S, L z ^ ord z := by
    intro S; induction S using Finset.induction with
    | empty => exact fun _ ↦ ⟨μ • 1 - f, by simp⟩
    | @insert a S ha ih =>
      intro hsub
      obtain ⟨g₁, hg₁⟩ := ih ((Finset.subset_insert a S).trans hsub)
      have haM := hfin.1.mem_toFinset.mp (hsub (Finset.mem_insert_self a S))
      have ha_open := hfin.2.1 haM
      obtain ⟨na, _, hna_ord⟩ := hfin.2.2 a haM
      have hord_eq := congrArg (fun h : Complex.extendedHInftySubalg θ hθ ↦
        meromorphicOrderAt (Complex.bcfZeroExtend h.1.1) a) hg₁
      rw [hsub_ord ha_open, hna_ord, hmul_ord _ _ ha_open, hprod_ord S ha_open] at hord_eq
      simp only [ha, ite_false] at hord_eq
      have hord_a : ord a = na := by dsimp only [ord]; rw [hna_ord]; simp
      have hcast : ((ord a : ℕ) : WithTop ℤ) = (na : ℤ) := by rw [hord_a]; rfl
      obtain ⟨g, hg⟩ := hdiv_pow (ord a) g₁ ha_open (by rw [hcast, hord_eq]; simp)
      exact ⟨g, by rw [hg₁, hg, Finset.prod_insert ha, mul_assoc, mul_comm (L a ^ ord a)]⟩
  obtain ⟨g, hg_fac⟩ := hdiv_finset M Subset.rfl
  refine ⟨g, hg_fac, fun z hz ↦ ?_⟩
  cases z with
  | infty =>
    rw [Complex.extendedHInftyEval_infty]
    have hlim := congrArg (Complex.extendedHInftyLimitAtInfty hθ) hg_fac
    rw [Complex.extendedHInftyLimitAtInfty_sub hθ0 hθ,
      Complex.extendedHInftyLimitAtInfty_smul hθ0 hθ,
      Complex.extendedHInftyLimitAtInfty_one hθ0 hθ, mul_one,
      Complex.extendedHInftyLimitAtInfty_mul hθ0 hθ] at hlim
    exact fun h0 ↦ sub_ne_zero.mpr (hinf_ok.resolve_right (not_not.mpr hz))
      (by rw [hlim, h0, zero_mul])
  | coe w =>
    by_cases hw0 : w = 0
    · subst hw0; rw [Complex.extendedHInftyEval_zero]
      have hlim := congrArg (Complex.extendedHInftyLimitAtZero hθ) hg_fac
      rw [Complex.extendedHInftyLimitAtZero_sub hθ0 hθ,
        Complex.extendedHInftyLimitAtZero_smul hθ0 hθ,
        Complex.extendedHInftyLimitAtZero_one hθ0 hθ, mul_one,
        Complex.extendedHInftyLimitAtZero_mul hθ0 hθ] at hlim
      exact fun h0 ↦ sub_ne_zero.mpr
        (h0_ok.resolve_right (not_not.mpr ((coe_mem_extendedSpectrum_iff A 0).mp hz)))
        (by rw [hlim, h0, zero_mul])
    · rw [coe_mem_extendedSpectrum_iff] at hz
      have hwo := mem_openSector_of_mem_spectrum hA hωθ hz hw0
      rw [Complex.extendedHInftyEval_coe_of_mem_openSector hθ g hwo]
      by_cases hwM : w ∈ M
      · obtain ⟨nw, _, hnw_ord⟩ := hfin.2.2 w (hfin.1.mem_toFinset.mp hwM)
        have hord_w : ord w = nw := by dsimp only [ord]; rw [hnw_ord]; simp
        have hord_eq := congrArg (fun h : Complex.extendedHInftySubalg θ hθ ↦
          meromorphicOrderAt (Complex.bcfZeroExtend h.1.1) w) hg_fac
        rw [hsub_ord hwo, hnw_ord, hmul_ord _ _ hwo, hprod_ord M hwo] at hord_eq
        simp only [hwM, ite_true, hord_w] at hord_eq
        have hg_ord0 : meromorphicOrderAt (Complex.bcfZeroExtend g.1.1) w = (0 : ℤ) := by
          cases ho : meromorphicOrderAt (Complex.bcfZeroExtend g.1.1) w with
          | top => rw [ho, WithTop.top_add] at hord_eq; exact absurd hord_eq WithTop.coe_ne_top
          | coe m =>
            rw [ho, ← WithTop.coe_add, WithTop.coe_inj] at hord_eq
            rw [show m = 0 by omega]
        intro h0; rw [(hAn g w hwo).meromorphicOrderAt_eq] at hg_ord0
        cases hoa : analyticOrderAt (Complex.bcfZeroExtend g.1.1) w with
        | top => rw [hoa] at hg_ord0; exact WithTop.top_ne_coe hg_ord0
        | coe m =>
          rw [hoa] at hg_ord0
          have hm : m = 0 := by exact_mod_cast WithTop.coe_inj.mp hg_ord0
          exact ((hAn g w hwo).analyticOrderAt_eq_zero.mp (by rw [hoa, hm]; rfl)) h0
      · intro h0
        have hev := congrArg (fun h : Complex.extendedHInftySubalg θ hθ ↦
          Complex.bcfZeroExtend h.1.1 w) hg_fac
        rw [Subalgebra.coe_mul, Complex.bcfZeroExtend_mul_of_mem _ _ hwo, h0, zero_mul,
          Complex.bcfZeroExtend_of_mem _ hwo] at hev
        simp only [Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_one, FunLike.coe_sub,
          FunLike.coe_smul, FunLike.coe_one, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one] at hev
        rw [show f.1.1 ⟨w, hwo⟩ = Complex.bcfZeroExtend f.1.1 w from
          (Complex.bcfZeroExtend_of_mem f.1.1 hwo).symm, sub_eq_zero] at hev
        exact hwM <| hfin.1.mem_toFinset.mpr ⟨hz, by
          rw [Complex.extendedHInftyEval_coe_of_mem_openSector hθ f hwo]; exact hev.symm⟩

/-- Pairwise commutativity of the normalized resolvent powers
$(-((z + 1) R(-1, A) + I))^{n_z}$. -/
lemma commute_normalizedShift_pow (A : X →ₗ.[ℂ] X) (ord : ℂ → ℕ) (S : Finset ℂ) :
    Set.Pairwise (S : Set ℂ) fun z₁ z₂ ↦
      Commute ((-((z₁ + 1) • A.resolvent (-1) + 1)) ^ ord z₁)
        ((-((z₂ + 1) • A.resolvent (-1) + 1)) ^ ord z₂) := by
  intro z₁ _ z₂ _ _
  have h1 : Commute (-((z₁ + 1) • A.resolvent (-1) + (1 : X →L[ℂ] X)))
      (-((z₂ + 1) • A.resolvent (-1) + 1)) :=
    ((((Commute.refl (A.resolvent (-1))).smul_left (z₁ + 1)).smul_right (z₂ + 1)).add_right
      (Commute.one_right _)).add_left
      (((Commute.one_left _).smul_right (z₂ + 1)).add_right (Commute.one_right _))
      |>.neg_left.neg_right
  exact (h1.pow_left (ord z₁)).pow_right (ord z₂)

private lemma noncommProd_pow_closure {P : (X →L[ℂ] X) → Prop} (h1 : P 1)
    (hmul : ∀ U V : X →L[ℂ] X, P U → P V → P (U * V))
    (A : X →ₗ.[ℂ] X) (ord : ℂ → ℕ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, P (-((z + 1) • A.resolvent (-1) + 1))) :
    P (S.noncommProd (fun z ↦ (-((z + 1) • A.resolvent (-1) + 1)) ^ ord z)
      (commute_normalizedShift_pow A ord S)) := by
  induction S using Finset.induction with
  | empty => rw [Finset.noncommProd_empty]; exact h1
  | @insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hpow : ∀ k : ℕ, P ((-((a + 1) • A.resolvent (-1) + 1)) ^ k) := fun k ↦ by
      induction k with
      | zero => simpa using h1
      | succ k ihk => rw [pow_succ]; exact hmul _ _ ihk (hS a (Finset.mem_insert_self a S))
    exact hmul _ _ (hpow (ord a)) (ih fun z hz ↦ hS z (Finset.mem_insert_of_mem hz))

private lemma extendedSectorCalc_sub_factorization_general [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) {μ : ℂ}
    (h0_ok : μ ≠ Complex.extendedHInftyLimitAtZero hθ f ∨ (0 : ℂ) ∉ A.spectrum)
    (hinf_ok : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f ∨ ∞ ∉ A.extendedSpectrum)
    (hf_ne : f ≠ μ • 1) :
    let hfin := finite_zeroSet_of_notMem_endpoints hA hωθ hθ f h0_ok hinf_ok hf_ne
    let M := hfin.1.toFinset
    let ord : ℂ → ℕ :=
      fun z ↦ (meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z).untop₀.toNat
    ∃ G : (X →L[ℂ] X)ˣ,
      μ • (1 : X →L[ℂ] X) - A.extendedSectorCalc ω θ hθ f =
        (G : X →L[ℂ] X) *
          M.noncommProd (fun z ↦ (-((z + 1) • A.resolvent (-1) + 1)) ^ ord z)
            (commute_normalizedShift_pow A ord M) ∧
      ∀ z : ℂ, Commute (G : X →L[ℂ] X) (-((z + 1) • A.resolvent (-1) + 1)) := by
  set hfin := finite_zeroSet_of_notMem_endpoints hA hωθ hθ f h0_ok hinf_ok hf_ne
  set ord : ℂ → ℕ :=
    fun z ↦ (meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z).untop₀.toNat
  obtain ⟨g, hg_fac, hg_nz⟩ :=
    weierstrass_symbol_factorization_general hA hωθ hθ f h0_ok hinf_ok hf_ne
  obtain ⟨G, hG⟩ : IsUnit (A.extendedSectorCalc ω θ hθ g) := by
    have h0 : (0 : ℂ) ∉ _root_.spectrum ℂ (A.extendedSectorCalc ω θ hθ g) := by
      rw [spectrum_extendedSectorCalc hA hωθ hθ g]; rintro ⟨z, hz, hz0⟩; exact hg_nz z hz hz0
    rwa [spectrum.notMem_iff, _root_.map_zero, zero_sub, IsUnit.neg_iff] at h0
  set u := hA.extendedSectorCalcAlgHom hωθ hθ
  set R₁_sub : Complex.extendedHInftySubalg θ hθ :=
    ⟨Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ),
      Complex.sectorResolvent_mem_extendedHInftySubalg hθ _⟩
  have hu_L : ∀ z : ℂ, u (-((z + 1) • R₁_sub + 1)) = -((z + 1) • A.resolvent (-1) + 1) := fun z ↦ by
    rw [extAlg_neg u, alg_add u, alg_smul u, alg_one u,
      hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ, hA.extendedSectorCalc_sectorResolvent hωθ hθ]
  have hu_prod : ∀ S : Finset ℂ, u (∏ z ∈ S, (-((z + 1) • R₁_sub + 1)) ^ ord z) =
      S.noncommProd (fun z ↦ (-((z + 1) • A.resolvent (-1) + 1)) ^ ord z)
        (commute_normalizedShift_pow A ord S) := by
    intro S; induction S using Finset.induction with
    | empty => rw [Finset.prod_empty, Finset.noncommProd_empty, alg_one u]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha, alg_mul u,
        alg_pow u, hu_L, ih]
  refine ⟨G, ?_, fun z ↦ by
    rw [hG, ← hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ, ← hu_L z]
    exact Commute.map (Commute.all _ _) u⟩
  have hmap := congrArg u hg_fac
  rw [extAlg_sub u, alg_smul u, alg_one u, alg_mul u, hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ,
    hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ, ← hG, hu_prod] at hmap
  exact hmap

/-- **Weierstrass finite-order factorization**: for $\mu \notin \{f(0), f(\infty)\}$,
$\mu I - f(A) = G \cdot \prod_{z \in M_\mu} (-((z + 1) R(-1, A) + I))^{n_z}$ for an invertible
operator $G \in \mathcal{B}(X)^\times$ commuting with all normalized factors. -/
theorem extendedSectorCalc_sub_factorization [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ)
    {μ : ℂ} (hμ0 : μ ≠ Complex.extendedHInftyLimitAtZero hθ f)
    (hμinf : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f) :
    let hfin := finite_zeroSet_extendedSectorCalc hA hωθ hθ f hμ0 hμinf
    let M := hfin.1.toFinset
    let ord : ℂ → ℕ :=
      fun z ↦ (meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z).untop₀.toNat
    ∃ G : (X →L[ℂ] X)ˣ,
      μ • (1 : X →L[ℂ] X) - A.extendedSectorCalc ω θ hθ f =
        (G : X →L[ℂ] X) *
          M.noncommProd (fun z ↦ (-((z + 1) • A.resolvent (-1) + 1)) ^ ord z)
            (commute_normalizedShift_pow A ord M) ∧
      ∀ z : ℂ, Commute (G : X →L[ℂ] X) (-((z + 1) • A.resolvent (-1) + 1)) :=
  extendedSectorCalc_sub_factorization_general hA hωθ hθ f (Or.inl hμ0) (Or.inl hμinf) fun heq ↦
    hμinf (by
      have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
      rw [heq, Complex.extendedHInftyLimitAtInfty_smul hθ0 hθ,
        Complex.extendedHInftyLimitAtInfty_one hθ0 hθ, mul_one])

/-- **Fredholm index sum formula**: for $\mu \notin \{f(0), f(\infty)\} \cup
\sigma_{\mathrm{ess}}(f(A))$, $\mathrm{ind}(\mu I - f(A)) = \sum_{z \in M_\mu}
\mathrm{ord}_z(f - \mu) \cdot \mathrm{ind}(z I - A)$. -/
theorem index_smul_sub_extendedSectorCalc [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ)
    {μ : ℂ} (hμ0 : μ ≠ Complex.extendedHInftyLimitAtZero hθ f)
    (hμinf : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f)
    (hμess : μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (A.extendedSectorCalc ω θ hθ f)) :
    let hfin := finite_zeroSet_extendedSectorCalc hA hωθ hθ f hμ0 hμinf
    let M := hfin.1.toFinset
    let ord : ℂ → ℕ :=
      fun z ↦ (meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z).untop₀.toNat
    (μ • (1 : X →L[ℂ] X) - A.extendedSectorCalc ω θ hθ f).index =
      ∑ z ∈ M, (ord z : ℤ) * A.fredholmIndex z := by
  have hneg1 := neg_one_mem_resolventSet_of_sectorial hA
  set hfin := finite_zeroSet_extendedSectorCalc hA hωθ hθ f hμ0 hμinf
  set ord : ℂ → ℕ :=
    fun z ↦ (meromorphicOrderAt (fun w ↦ Complex.bcfZeroExtend f.1.1 w - μ) z).untop₀.toNat
  obtain ⟨G, hfac, _⟩ := extendedSectorCalc_sub_factorization hA hωθ hθ f hμ0 hμinf
  set T : ℂ → X →L[ℂ] X := fun z ↦ -((z + 1) • A.resolvent (-1) + 1)
  have hT_eq : ∀ z : ℂ, T z = -((z - (-1 : ℂ)) • A.resolvent (-1) + ContinuousLinearMap.id ℂ X) :=
    fun z ↦ by dsimp only [T]; rw [sub_neg_eq_add, ContinuousLinearMap.one_def]
  have hT_fred : ∀ z ∈ hfin.1.toFinset, (T z).IsFredholm := fun z hz ↦ by
    have hzM := hfin.1.mem_toFinset.mp hz
    have hshift : A.IsFredholmShift z := not_not.mp fun hz_ess ↦ hμess <|
      (essentialSpectrum_extendedSectorCalc hA hωθ hθ f).symm ▸
        ⟨(z : OnePoint ℂ),
          (coe_mem_extendedEssentialSpectrum_iff A z).mpr
            ((mem_essentialSpectrum_iff A).mpr hz_ess), hzM.2⟩
    rw [hT_eq]; exact ((isFredholmShift_iff_isFredholm_normalizedShift hneg1 z).mp hshift).neg
  have hprod : ∀ S : Finset ℂ, (∀ z ∈ S, (T z).IsFredholm) →
      let P := S.noncommProd (fun z ↦ T z ^ ord z) (commute_normalizedShift_pow A ord S)
      P.IsFredholm ∧ P.index = ∑ z ∈ S, (ord z : ℤ) * (T z).index := by
    intro S; induction S using Finset.induction with
    | empty =>
      intro _; refine ⟨by simpa [Finset.noncommProd_empty, ContinuousLinearMap.one_def] using
        ContinuousLinearMap.IsFredholm.id (𝕜 := ℂ) (E := X),
        by simp [Finset.noncommProd_empty, ContinuousLinearMap.one_def]⟩
    | @insert a S ha ih =>
      intro hS
      have haF := (hS a (Finset.mem_insert_self a S)).pow (ord a)
      obtain ⟨hSF, hSidx⟩ := ih fun z hz ↦ hS z (Finset.mem_insert_of_mem hz)
      dsimp only
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha,
        ContinuousLinearMap.mul_def]
      refine ⟨haF.comp hSF, ?_⟩
      have hcomp := haF.index_comp hSF; simp only [← ContinuousLinearMap.index_def] at hcomp
      rw [hcomp, ContinuousLinearMap.index_pow _ (hS a (Finset.mem_insert_self a S)), hSidx]
  obtain ⟨hPF, hPidx⟩ := hprod hfin.1.toFinset hT_fred
  have hG_inv := ContinuousLinearMap.IsInvertible.of_inverse G.val_inv G.inv_val
  have hcomp := hG_inv.isFredholm.index_comp hPF
  simp only [← ContinuousLinearMap.index_def] at hcomp
  rw [hfac, ContinuousLinearMap.mul_def, hcomp,
    ContinuousLinearMap.index_eq_zero_of_bijective _ (ContinuousLinearMap.isUnit_iff_bijective.mp
      G.isUnit), zero_add, hPidx]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [fredholmIndex_eq_index_normalizedShift hneg1 z, hT_eq, ContinuousLinearMap.index_neg]

private lemma injective_smul_sub_extendedSectorCalc_general [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) {μ : ℂ}
    (h0_ok : μ ≠ Complex.extendedHInftyLimitAtZero hθ f ∨ (0 : ℂ) ∉ A.spectrum)
    (hinf_ok : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f ∨ ∞ ∉ A.extendedSpectrum)
    (hf_ne : f ≠ μ • 1)
    (hinj : ∀ z ∈ A.spectrum, Complex.extendedHInftyEval hθ f (z : OnePoint ℂ) = μ →
      Function.Injective (A.shiftLinearMap z)) :
    Function.Injective (μ • (1 : X →L[ℂ] X) - A.extendedSectorCalc ω θ hθ f) := by
  have hneg1 := neg_one_mem_resolventSet_of_sectorial hA
  set hfin := finite_zeroSet_of_notMem_endpoints hA hωθ hθ f h0_ok hinf_ok hf_ne
  obtain ⟨G, hfac, _⟩ :=
    extendedSectorCalc_sub_factorization_general hA hωθ hθ f h0_ok hinf_ok hf_ne
  rw [hfac, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
  refine ((ContinuousLinearMap.isUnit_iff_bijective.mp G.isUnit).1).comp <|
    noncommProd_pow_closure (P := fun U : X →L[ℂ] X ↦ Function.Injective U)
      (by simpa [ContinuousLinearMap.one_def] using Function.injective_id)
      (fun _ _ hU hV ↦ hU.comp hV) A _ hfin.1.toFinset fun z hz x y hxy ↦ ?_
  have hzM := hfin.1.mem_toFinset.mp hz
  rw [show -((z + 1) • A.resolvent (-1) + (1 : X →L[ℂ] X)) =
    -((z - (-1 : ℂ)) • A.resolvent (-1) + ContinuousLinearMap.id ℂ X) by
      rw [sub_neg_eq_add, ContinuousLinearMap.one_def],
    _root_.neg_apply, _root_.neg_apply, neg_inj] at hxy
  exact (injective_shiftLinearMap_iff_normalizedShift hneg1 z).mp (hinj z hzM.1 hzM.2) hxy

/-- **Injectivity transfer**: for $\mu \notin \{f(0), f(\infty)\}$, if $z I - A$ is injective for
every $z \in M_\mu$, then $\mu I - f(A)$ is injective. -/
theorem injective_smul_sub_extendedSectorCalc [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ)
    {μ : ℂ} (hμ0 : μ ≠ Complex.extendedHInftyLimitAtZero hθ f)
    (hμinf : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f)
    (hinj : ∀ z ∈ A.spectrum, Complex.extendedHInftyEval hθ f (z : OnePoint ℂ) = μ →
      Function.Injective (A.shiftLinearMap z)) :
    Function.Injective (μ • (1 : X →L[ℂ] X) - A.extendedSectorCalc ω θ hθ f) :=
  injective_smul_sub_extendedSectorCalc_general hA hωθ hθ f (Or.inl hμ0) (Or.inl hμinf)
    (fun heq ↦ hμinf (by
      have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
      rw [heq, Complex.extendedHInftyLimitAtInfty_smul hθ0 hθ,
        Complex.extendedHInftyLimitAtInfty_one hθ0 hθ, mul_one])) hinj

/-- **Surjectivity transfer**: for $\mu \notin \{f(0), f(\infty)\}$, if $z I - A$ is surjective
for every $z \in M_\mu$, then $\mu I - f(A)$ is surjective. -/
theorem surjective_smul_sub_extendedSectorCalc [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ)
    {μ : ℂ} (hμ0 : μ ≠ Complex.extendedHInftyLimitAtZero hθ f)
    (hμinf : μ ≠ Complex.extendedHInftyLimitAtInfty hθ f)
    (hsurj : ∀ z ∈ A.spectrum, Complex.extendedHInftyEval hθ f (z : OnePoint ℂ) = μ →
      Function.Surjective (A.shiftLinearMap z)) :
    Function.Surjective (μ • (1 : X →L[ℂ] X) - A.extendedSectorCalc ω θ hθ f) := by
  have hneg1 := neg_one_mem_resolventSet_of_sectorial hA
  set hfin := finite_zeroSet_extendedSectorCalc hA hωθ hθ f hμ0 hμinf
  obtain ⟨G, hfac, _⟩ := extendedSectorCalc_sub_factorization hA hωθ hθ f hμ0 hμinf
  rw [hfac, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
  refine ((ContinuousLinearMap.isUnit_iff_bijective.mp G.isUnit).2).comp <|
    noncommProd_pow_closure (P := fun U : X →L[ℂ] X ↦ Function.Surjective U)
      (by simpa [ContinuousLinearMap.one_def] using Function.surjective_id)
      (fun _ _ hU hV ↦ hU.comp hV) A _ hfin.1.toFinset fun z hz y ↦ ?_
  have hzM := hfin.1.mem_toFinset.mp hz
  obtain ⟨x, hx⟩ := (surjective_shiftLinearMap_iff_normalizedShift hneg1 z).mp
    (hsurj z hzM.1 hzM.2) (-y)
  refine ⟨x, ?_⟩
  rw [show -((z + 1) • A.resolvent (-1) + (1 : X →L[ℂ] X)) =
    -((z - (-1 : ℂ)) • A.resolvent (-1) + ContinuousLinearMap.id ℂ X) by
      rw [sub_neg_eq_add, ContinuousLinearMap.one_def], _root_.neg_apply, hx, neg_neg]

/-- **Point spectrum forward inclusion**: $\tilde{f}(\sigma_{\mathrm{p}}(A)) \subseteq
\sigma_{\mathrm{p}}(f(A))$ (every eigenvector of $A$ for $z$ is an eigenvector of $f(A)$ for
$\tilde{f}(z)$). -/
theorem image_pointSpectrum_subset_pointSpectrum_extendedSectorCalc [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) :
    Complex.extendedHInftyEval hθ f '' ((↑) '' A.pointSpectrum) ⊆
      ((A.extendedSectorCalc ω θ hθ f).toLinearMap.toPMap ⊤).pointSpectrum := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  have hneg1 := neg_one_mem_resolventSet_of_sectorial hA
  rintro _ ⟨_, ⟨z, hz_pt, rfl⟩, rfl⟩
  obtain ⟨x, hx0, hAx⟩ := (mem_pointSpectrum_iff A).mp hz_pt
  refine (mem_pointSpectrum_iff _).mpr ⟨⟨(x : X), Submodule.mem_top⟩, hx0, ?_⟩
  change A.extendedSectorCalc ω θ hθ f (x : X) =
    Complex.extendedHInftyEval hθ f (z : OnePoint ℂ) • (x : X)
  have hz_spec : z ∈ A.spectrum := pointSpectrum_subset_spectrum A hz_pt
  have hR1x := resolvent_apply_of_apply_eq_smul hneg1 x hAx
  by_cases hz0 : z = 0
  · subst hz0
    obtain ⟨f₀, hf₀, c, d, hf_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp f.2
    rw [A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ f hf₀ hf_eq, _root_.add_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, hR1x, smul_smul,
      Complex.extendedHInftyEval_zero,
      Complex.extendedHInftyLimitAtZero_eq_of_decomp hθ0 hθ f hf₀ hf_eq]
    set γ : ℝ := (ω + θ) / 2
    have hωγ : ω < γ := by dsimp only [γ]; linarith
    have hγθ : γ < θ := by dsimp only [γ]; linarith
    have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
    have hint1 := hA.integrableOn_dunfordRay (γ := -γ) (by rwa [abs_neg, abs_of_pos hγ0])
      (by rwa [abs_neg, abs_of_pos hγ0]) hθ.le (Complex.mem_hInftyZeroIdeal_iff.mp hf₀)
      f₀.2.continuousOn
    have hint2 := hA.integrableOn_dunfordRay (γ := γ) (by rwa [abs_of_pos hγ0])
      (by rwa [abs_of_pos hγ0]) hθ.le (Complex.mem_hInftyZeroIdeal_iff.mp hf₀) f₀.2.continuousOn
    set ray : ℝ → ℝ → ℂ := fun σ t ↦
      Complex.bcfZeroExtend f₀.1 (Complex.sectorRay σ t) * Complex.exp ((σ : ℂ) * Complex.I)
    set F_int : ℝ → X →L[ℂ] X :=
      (fun t ↦ ray (-γ) t • A.resolvent (Complex.sectorRay (-γ) t)) -
      (fun t ↦ ray γ t • A.resolvent (Complex.sectorRay γ t))
    set g_sc : ℝ → ℂ := fun t ↦
      ray (-γ) t * (Complex.sectorRay (-γ) t)⁻¹ - ray γ t * (Complex.sectorRay γ t)⁻¹
    set c₀ : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), g_sc t
    have hf₀x : A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.1) (x : X) = c₀ • (x : X) := by
      rw [LinearPMap.sectorCalc_def, LinearPMap.dunfordSectorIntegral_def, _root_.smul_apply,
        show (fun t ↦ (Complex.bcfZeroExtend f₀.1 (Complex.sectorRay (-γ) t) *
            Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) t) -
          (Complex.bcfZeroExtend f₀.1 (Complex.sectorRay γ t) *
            Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ t)) = F_int by
          ext t; simp [F_int, ray, Complex.ofReal_neg, neg_mul]]
      have heval : (∫ t in Set.Ioi (0 : ℝ), F_int t) (x : X) =
          ∫ t in Set.Ioi (0 : ℝ), F_int t (x : X) :=
        ((ContinuousLinearMap.apply ℂ X (x : X)).integral_comp_comm (hint1.sub hint2)).symm
      have hFx : Set.EqOn (fun t ↦ F_int t (x : X)) (fun t ↦ g_sc t • (x : X)) (Set.Ioi 0) :=
        fun t ht ↦ by
          have h1 := resolvent_apply_of_apply_eq_smul (hA.mem_resolventSet
            (Complex.sectorRay_notMem_closedSector ht (by rwa [abs_neg, abs_of_pos hγ0])
              (by rw [abs_neg, abs_of_pos hγ0]; linarith))) x hAx
          have h2 := resolvent_apply_of_apply_eq_smul (hA.mem_resolventSet
            (Complex.sectorRay_notMem_closedSector ht (by rwa [abs_of_pos hγ0])
              (by rw [abs_of_pos hγ0]; linarith))) x hAx
          simp only [sub_zero] at h1 h2; dsimp only [F_int, g_sc, Pi.sub_apply]
          rw [_root_.sub_apply, _root_.smul_apply, _root_.smul_apply, h1, h2, smul_smul, smul_smul,
            sub_smul]
      rw [heval, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hFx, integral_smul_const,
        smul_smul]
    obtain ⟨m, hm0, h, hh, hpow⟩ := sectorRegularizer_div_mem_hInftyZeroIdeal hθ hf₀
    have hpow_op : (A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.1)) ^ m =
        A.sectorCalc ω θ (Complex.bcfZeroExtend h.1) *
          A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) := by
      set u := hA.extendedSectorCalcAlgHom hωθ hθ
      have h1 := congrArg u (show (⟨f₀, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf₀⟩ :
          Complex.extendedHInftySubalg θ hθ) ^ m =
          ⟨h, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hh⟩ *
            ⟨Complex.sectorRegularizer θ hθ, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ
              (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)⟩ from
          Subtype.ext (by rw [mul_comm]; exact hpow))
      rwa [alg_pow u, alg_mul u, hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ,
        hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ, hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ,
        A.extendedSectorCalc_of_mem_hInftyZeroIdeal ω hθ0 hθ hf₀,
        A.extendedSectorCalc_of_mem_hInftyZeroIdeal ω hθ0 hθ hh,
        A.extendedSectorCalc_of_mem_hInftyZeroIdeal ω hθ0 hθ
          (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)] at h1
    have hpow_apply : ∀ k : ℕ, (A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.1) ^ k) (x : X) =
        c₀ ^ k • (x : X) := fun k ↦ by
      induction k with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ k ihk =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ihk,
          ContinuousLinearMap.map_smul, hf₀x, smul_smul, pow_succ', mul_comm]
    have hc₀ : c₀ = 0 := (pow_eq_zero_iff hm0.ne').mp <| (smul_eq_zero.mp (by
      rw [← hpow_apply m, hpow_op, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hA.sectorCalc_sectorRegularizer hωθ hθ, _root_.sub_apply, _root_.neg_apply,
        ContinuousLinearMap.comp_apply, hR1x, ContinuousLinearMap.map_smul, hR1x, smul_smul]
      simp)).resolve_right hx0
    rw [hf₀x, hc₀, zero_smul, zero_add, sub_zero, inv_neg, inv_one, mul_neg, mul_one, neg_smul,
      sub_smul, sub_eq_add_neg]
  · have hzo := mem_openSector_of_mem_spectrum hA hωθ hz_spec hz0
    rw [Complex.extendedHInftyEval_coe_of_mem_openSector hθ f hzo]
    obtain ⟨g, hg_fac⟩ := sub_const_eq_mul_linearFactor_of_root hθ0 hθ f hzo rfl
    set u := hA.extendedSectorCalcAlgHom hωθ hθ
    have hmap := congrArg (fun T : X →L[ℂ] X ↦ T (x : X)) (congrArg u hg_fac)
    rw [extAlg_sub u, alg_smul u, alg_one u, alg_mul u, extAlg_neg u, alg_add u, alg_smul u,
      alg_one u, hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ,
      hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ, hA.coe_extendedSectorCalcAlgHom_apply hωθ hθ,
      hA.extendedSectorCalc_sectorResolvent hωθ hθ (Complex.neg_one_notMem_closedSector hθ),
      _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      _root_.neg_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, hR1x,
      smul_smul] at hmap
    have hnz : (-1 : ℂ) - z ≠ 0 := fun h0 ↦ one_add_ne_zero_of_mem_openSector hθ hzo
      (by linear_combination -h0)
    have hcancel : ((z + 1) * (-1 - z)⁻¹) • (x : X) + (x : X) = 0 := by
      calc ((z + 1) * (-1 - z)⁻¹) • (x : X) + (x : X)
          = ((z + 1) * (-1 - z)⁻¹ + 1) • (x : X) := by rw [add_smul, one_smul]
        _ = 0 := by rw [show (z + 1) * (-1 - z)⁻¹ + 1 = 0 by field_simp [hnz]; ring, zero_smul]
    rw [hcancel, neg_zero, ContinuousLinearMap.map_zero, sub_eq_zero] at hmap
    exact hmap.symm

private lemma not_mem_pointSpectrum_of_injective (T : X →L[ℂ] X) {μ : ℂ}
    (hInj : Function.Injective (μ • (1 : X →L[ℂ] X) - T)) :
    μ ∉ (T.toLinearMap.toPMap ⊤).pointSpectrum := by
  intro hμ
  obtain ⟨⟨x, _⟩, hx0, hfx⟩ := (mem_pointSpectrum_iff _).mp hμ
  exact hx0 (hInj (by
    rw [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.map_zero]
    exact sub_eq_zero.mpr (by simpa using hfx.symm)))

/-- **Unconditional point spectrum reverse inclusion**: $\sigma_{\mathrm{p}}(f(A)) \subseteq
\tilde{f}(\sigma_{\mathrm{p}}(A)) \cup \{f(0), f(\infty)\}$. -/
theorem pointSpectrum_extendedSectorCalc_subset_union_limits [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) :
    ((A.extendedSectorCalc ω θ hθ f).toLinearMap.toPMap ⊤).pointSpectrum ⊆
      Complex.extendedHInftyEval hθ f '' ((↑) '' A.pointSpectrum) ∪
        {Complex.extendedHInftyLimitAtZero hθ f, Complex.extendedHInftyLimitAtInfty hθ f} := by
  intro μ hμ
  by_cases hμ0 : μ = Complex.extendedHInftyLimitAtZero hθ f
  · exact Or.inr (Or.inl hμ0)
  by_cases hμinf : μ = Complex.extendedHInftyLimitAtInfty hθ f
  · exact Or.inr (Or.inr hμinf)
  left; by_contra hnot
  exact not_mem_pointSpectrum_of_injective _
    (injective_smul_sub_extendedSectorCalc hA hωθ hθ f hμ0 hμinf fun z _ hfz ↦
      by_contra fun hni ↦ hnot ⟨(z : OnePoint ℂ),
        ⟨z, (mem_pointSpectrum_iff_not_injective_shiftLinearMap A z).mpr hni, rfl⟩, hfz⟩) hμ

/-- **Sharp point spectrum reverse inclusion**: for every nonconstant
symbol $f \in \widetilde{H}^\infty_0(\Sigma_\theta)$ (i.e., $f \neq c \cdot 1$ for all
$c \in \mathbb{C}$), $\sigma_{\mathrm{p}}(f(A)) \subseteq \tilde{f}(\sigma_{\mathrm{p}}(A)) \cup
\tilde{f}(\{0, \infty\} \cap \tilde{\sigma}(A))$. -/
theorem pointSpectrum_extendedSectorCalc_subset [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ)
    (hf : ∀ c : ℂ, f ≠ c • 1) :
    ((A.extendedSectorCalc ω θ hθ f).toLinearMap.toPMap ⊤).pointSpectrum ⊆
      Complex.extendedHInftyEval hθ f '' ((↑) '' A.pointSpectrum) ∪
        Complex.extendedHInftyEval hθ f ''
          ({((0 : ℂ) : OnePoint ℂ), ∞} ∩ A.extendedSpectrum) := by
  intro μ hμ
  by_cases h0_in : (0 : ℂ) ∈ A.spectrum ∧ μ = Complex.extendedHInftyLimitAtZero hθ f
  · exact Or.inr ⟨((0 : ℂ) : OnePoint ℂ),
      ⟨Or.inl rfl, (coe_mem_extendedSpectrum_iff A 0).mpr h0_in.1⟩,
      (Complex.extendedHInftyEval_zero hθ f).trans h0_in.2.symm⟩
  by_cases hinf_in : ∞ ∈ A.extendedSpectrum ∧ μ = Complex.extendedHInftyLimitAtInfty hθ f
  · exact Or.inr ⟨∞, ⟨Or.inr rfl, hinf_in.1⟩,
      (Complex.extendedHInftyEval_infty hθ f).trans hinf_in.2.symm⟩
  left; by_contra hnot
  exact not_mem_pointSpectrum_of_injective _
    (injective_smul_sub_extendedSectorCalc_general hA hωθ hθ f
      ((em _).elim (fun h ↦ Or.inr fun h0 ↦ h0_in ⟨h0, h⟩) Or.inl)
      ((em _).elim (fun h ↦ Or.inr fun hi ↦ hinf_in ⟨hi, h⟩) Or.inl) (hf μ)
      fun z _ hfz ↦ by_contra fun hni ↦ hnot ⟨(z : OnePoint ℂ),
        ⟨z, (mem_pointSpectrum_iff_not_injective_shiftLinearMap A z).mpr hni, rfl⟩, hfz⟩) hμ

end IsSectorialOfAngle

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: the spectral mapping theorem instantiates nontrivially on `diagOneTwoPMap`.
-/
theorem spectrum_extendedSectorCalc_diagOneTwoPMap {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) :
    _root_.spectrum ℂ (diagOneTwoPMap.extendedSectorCalc 0 θ hθ f) =
      Complex.extendedHInftyEval hθ f '' diagOneTwoPMap.extendedSpectrum :=
  isSectorialOfAngle_diagOneTwoPMap.spectrum_extendedSectorCalc hθ0 hθ f

/-- Positive witness: the essential spectral mapping theorem instantiates nontrivially on
`diagOneTwoPMap`, where the essential spectrum is empty. -/
theorem essentialSpectrum_extendedSectorCalc_diagOneTwoPMap {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) :
    ContinuousLinearMap.essentialSpectrum ℂ (diagOneTwoPMap.extendedSectorCalc 0 θ hθ f) = ∅ := by
  rw [isSectorialOfAngle_diagOneTwoPMap.essentialSpectrum_extendedSectorCalc hθ0 hθ f]
  ext μ; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  rintro (z | w) hz _
  · exact (infty_mem_extendedEssentialSpectrum_iff _).mp hz inferInstance
  · exact (mem_essentialSpectrum_iff _).mp ((coe_mem_extendedEssentialSpectrum_iff _ _).mp hz)
      ((isFredholmShift_iff _ _).mpr
        ⟨(LinearMap.range (diagOneTwoPMap.shiftLinearMap w)).isClosed_of_finiteDimensional,
          inferInstance, inferInstance⟩)

end LinearPMap
