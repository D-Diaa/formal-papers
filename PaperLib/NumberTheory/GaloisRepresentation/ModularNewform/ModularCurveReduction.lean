module

public import PaperLib.AlgebraicGeometry.ModularCurve.DiamondDegeneracy.Degeneracy
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs

import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.NormNum

/-!
# Modular Curve Reduction: Residue Field, Strict Henselization, and Smooth Base Change

For an integer level `L ≥ 4` and a prime ideal `Q` of `𝓞 (AlgebraicClosure ℚ)` lying over `(ℓ)`
with `¬ (ℓ ∣ L)`, this module establishes the foundational arithmetic base-change infrastructure
for the fine modular curve `Y₁(L)`:

1. **Residue field `k_Q` and strict Henselian localization `W_Q`**: characteristic-`ℓ`
   algebraically closed residue field `ResidueFieldAt Q := 𝓞 (AlgebraicClosure ℚ) ⧸ Q` and
   strict Henselian local ring `LocalRingAt Q := Localization.AtPrime Q`.
2. **Smooth flat affine coordinate rings `Y1CoordRing R L`**: affineness
   (`isAffine_yOne_of_isUnit`), smoothness (`smooth_yOne_of_isUnit`,
   `smooth_y1CoordRing_of_isUnit`), and flatness (`flat_y1CoordRing_of_isUnit`) of `Y₁(L)_R`
   over `R` whenever `(L : R)` is invertible in `R`.
3. **Base-change and quotient equivalences**: functorial pullback morphisms `yOneBaseMap`,
   `y1CoordRingMap`, base-change isomorphism `y1CoordRingBaseChangeEquiv`, and quotient
   compatibility `y1CoordRingQuotientEquiv`.

## References

* J.-I. Igusa, *Kroneckerian model of fields of elliptic modular functions*, Amer. J. Math. **81**
  (1959), 561–577.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), 143–316.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TensorProduct
open TauCeti.AlgebraicGeometry
open scoped NumberField

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction

universe u

/-! ### 1. Residue Field `k_Q`, Strict Henselian Localization `W_Q`, and Smooth Base Change -/

/-- The algebraically closed residue field `k_Q := 𝓞 (AlgebraicClosure ℚ) ⧸ Q` at a prime ideal
`Q` of `𝓞 (AlgebraicClosure ℚ)`. -/
abbrev ResidueFieldAt (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) : Type :=
  𝓞 (AlgebraicClosure ℚ) ⧸ Q

/-- The strict Henselian local ring `(𝓞 (AlgebraicClosure ℚ))_Q` at `Q`. -/
abbrev LocalRingAt (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] : Type :=
  Localization.AtPrime Q

section ResidueAndHenselian

/-- Every monic polynomial over `𝓞 (AlgebraicClosure ℚ)` of positive degree has a root in
`𝓞 (AlgebraicClosure ℚ)`. -/
private theorem exists_root_in_ringOfIntegers {f : (𝓞 (AlgebraicClosure ℚ))[X]}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    ∃ r : 𝓞 (AlgebraicClosure ℚ), f.IsRoot r := by
  let fK : (AlgebraicClosure ℚ)[X] :=
    f.map (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
  have hfK_deg : fK.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hf.map _).ne_zero, hf.natDegree_map]
    exact ne_of_gt (by exact_mod_cast hdeg)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root fK hfK_deg
  have hint_over : IsIntegral (𝓞 (AlgebraicClosure ℚ)) α :=
    ⟨f, hf, by
      rw [← Polynomial.eval_map]
      exact hα⟩
  have hint_Z : IsIntegral ℤ α :=
    isIntegral_trans (R := ℤ) (A := 𝓞 (AlgebraicClosure ℚ)) α hint_over
  let r : 𝓞 (AlgebraicClosure ℚ) :=
    NumberField.RingOfIntegers.restrict (fun _ : Unit ↦ α) (fun _ ↦ hint_Z) ()
  have hr : algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) r = α := rfl
  refine ⟨r, NumberField.RingOfIntegers.coe_injective ?_⟩
  rw [map_zero, ← Polynomial.eval_map_apply, hr]
  exact hα

/-- A natural number `n` maps into `Q` in `𝓞 (AlgebraicClosure ℚ)` iff `ℓ ∣ n`. -/
theorem natCast_mem_prime_iff_dvd (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) {ℓ : ℕ}
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] (n : ℕ) :
    (n : 𝓞 (AlgebraicClosure ℚ)) ∈ Q ↔ ℓ ∣ n := by
  have hover := Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})
  have hmem : (n : 𝓞 (AlgebraicClosure ℚ)) ∈ Q ↔ (n : ℤ) ∈ Q.under ℤ := by
    simp [Ideal.under_def]
  rw [hmem, ← hover, Ideal.mem_span_singleton]
  exact Int.ofNat_dvd

/-- Characteristic `ℓ` of `ResidueFieldAt Q` when `Q` lies over `(ℓ)`. -/
theorem charP_residueFieldAt (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) {ℓ : ℕ}
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    CharP (ResidueFieldAt Q) ℓ := by
  refine ⟨fun n ↦ ?_⟩
  change Ideal.Quotient.mk Q (n : 𝓞 (AlgebraicClosure ℚ)) = 0 ↔ ℓ ∣ n
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact natCast_mem_prime_iff_dvd Q n

/-- Nonvanishing of `(n : ResidueFieldAt Q)` when `¬ (ℓ ∣ n)`. -/
theorem natCast_ne_zero_in_residueFieldAt (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) {ℓ : ℕ}
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {n : ℕ} (hn : ¬ (ℓ ∣ n)) :
    (n : ResidueFieldAt Q) ≠ 0 := by
  have := charP_residueFieldAt Q (ℓ := ℓ)
  intro h0
  exact hn ((CharP.cast_eq_zero_iff (ResidueFieldAt Q) ℓ n).mp h0)

variable (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]

/-- Any prime ideal `Q` of `𝓞 (AlgebraicClosure ℚ)` lying over `(ℓ)` for prime `ℓ` is maximal. -/
theorem isMaximal_of_liesOver_prime {ℓ : ℕ} (hℓ : ℓ.Prime)
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] : Q.IsMaximal := by
  have hmaxZ : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ)).irreducible
  have hcomap : Ideal.comap (algebraMap ℤ (𝓞 (AlgebraicClosure ℚ))) Q =
      Ideal.span {(ℓ : ℤ)} :=
    (Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})).symm
  rw [← hcomap] at hmaxZ
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
    (algebraMap ℤ (𝓞 (AlgebraicClosure ℚ))) (fun x ↦ Algebra.IsIntegral.isIntegral x) Q hmaxZ

/-- Field structure on `ResidueFieldAt Q` when `Q` lies over a rational prime `(ℓ)`. -/
@[instance_reducible]
noncomputable def fieldResidueFieldAt {ℓ : ℕ} (hℓ : ℓ.Prime)
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] : Field (ResidueFieldAt Q) :=
  let _ : Q.IsMaximal := isMaximal_of_liesOver_prime Q hℓ
  Ideal.Quotient.field Q

/-- `ResidueFieldAt Q` is algebraically closed whenever `Q` lies over `(ℓ)` for prime `ℓ`. -/
theorem isAlgClosed_residueFieldAt {ℓ : ℕ} (hℓ : ℓ.Prime)
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    let _ : Field (ResidueFieldAt Q) := fieldResidueFieldAt Q hℓ
    IsAlgClosed (ResidueFieldAt Q) := by
  let _ : Field (ResidueFieldAt Q) := fieldResidueFieldAt Q hℓ
  refine IsAlgClosed.of_exists_root _ fun p hp hirr ↦ ?_
  let d := p.natDegree
  let F : (𝓞 (AlgebraicClosure ℚ))[X] :=
    X ^ d + ∑ i ∈ Finset.range d, C (Quotient.out (p.coeff i)) * X ^ i
  have hF_lt : (∑ i ∈ Finset.range d,
      C (Quotient.out (p.coeff i)) * X ^ i : (𝓞 (AlgebraicClosure ℚ))[X]).degree < d := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (by exact_mod_cast Finset.mem_range.mp hi)
  have hFmonic : F.Monic := Polynomial.monic_X_pow_add hF_lt
  have hFdeg : F.natDegree = d :=
    Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_add_eq_left_of_degree_lt
        (by simpa [Polynomial.degree_X_pow] using hF_lt)).trans (Polynomial.degree_X_pow d))
  have hFmap : F.map (Ideal.Quotient.mk Q) = p := by
    have h1 : F.map (Ideal.Quotient.mk Q) =
        X ^ d + ∑ i ∈ Finset.range d, C (p.coeff i) * X ^ i := by
      simp only [F, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_C]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hout : Ideal.Quotient.mk Q (Quotient.out (p.coeff i)) = p.coeff i := Quotient.out_eq _
      rw [hout]
    rw [h1]
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    rcases lt_trichotomy k d with hkd | rfl | hkd
    · have hkmem : k ∈ Finset.range d := Finset.mem_range.mpr hkd
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd.ne, zero_add,
        Finset.sum_eq_single k (fun i _ hik ↦ by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hik, mul_zero])
        (fun h ↦ absurd hkmem h),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        mul_one]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_zero (fun i hi ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_range.mp hi).ne, mul_zero]),
        add_zero, hp.coeff_natDegree]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd.ne', zero_add,
        Finset.sum_eq_zero (fun i hi ↦ by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm ((Finset.mem_range.mp hi).trans hkd).ne,
            mul_zero]),
        Polynomial.coeff_eq_zero_of_natDegree_lt hkd]
  obtain ⟨r, hr⟩ := exists_root_in_ringOfIntegers hFmonic (hFdeg ▸ hirr.natDegree_pos)
  refine ⟨Ideal.Quotient.mk Q r, ?_⟩
  rw [← hFmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]

/-- Canonical injective ring homomorphism from `LocalRingAt Q` into `AlgebraicClosure ℚ`. -/
@[expose]
noncomputable def localRingAtToAlgClosure : LocalRingAt Q →+* AlgebraicClosure ℚ :=
  IsLocalization.lift (M := Q.primeCompl)
    (g := algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
    fun s ↦ IsUnit.mk0 _ fun hs0 ↦ s.2 <| by
      have : s.1 = 0 := Subtype.ext hs0
      exact this ▸ Q.zero_mem

/-- Injectivity of `localRingAtToAlgClosure Q`. -/
theorem injective_localRingAtToAlgClosure :
    Function.Injective (localRingAtToAlgClosure Q) :=
  (IsLocalization.lift_injective_iff _).mpr fun _ _ ↦
    ⟨fun h ↦ by simpa [localRingAtToAlgClosure] using congrArg (localRingAtToAlgClosure Q) h,
      fun h ↦ congrArg _ (Subtype.ext h)⟩

/-- Every monic polynomial of positive degree over `LocalRingAt Q` has a root in `LocalRingAt Q`. -/
private theorem exists_root_in_localRingAt {f : (LocalRingAt Q)[X]}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    ∃ r : LocalRingAt Q, f.IsRoot r := by
  classical
  let fK : (AlgebraicClosure ℚ)[X] := f.map (localRingAtToAlgClosure Q)
  have hfK_deg : fK.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hf.map _).ne_zero, hf.natDegree_map]
    exact ne_of_gt (by exact_mod_cast hdeg)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root fK hfK_deg
  let n := f.natDegree
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset Q.primeCompl
    (Finset.image f.coeff (Finset.range (n + 1)))
  let c : ℕ → 𝓞 (AlgebraicClosure ℚ) := fun i ↦
    if hi : i ∈ Finset.range (n + 1) then
      (hs (f.coeff i) (Finset.mem_image_of_mem _ hi)).choose
    else 0
  have hc : ∀ i ≤ n, algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) (c i) =
      algebraMap _ (LocalRingAt Q) s.1 * f.coeff i := by
    intro i hi
    have himem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    simp only [c, himem, ↓reduceDIte]
    exact ((hs (f.coeff i) (Finset.mem_image_of_mem _ himem)).choose_spec).trans
      (Algebra.smul_def s.1 (f.coeff i))
  let sK : AlgebraicClosure ℚ := algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) s.1
  let β : AlgebraicClosure ℚ := sK * α
  let P : (𝓞 (AlgebraicClosure ℚ))[X] :=
    X ^ n + ∑ i ∈ Finset.range n, C (c i * s.1 ^ (n - 1 - i)) * X ^ i
  have hPm : P.Monic := by
    refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (by exact_mod_cast Finset.mem_range.mp hi)
  have hPβ : Polynomial.aeval β P = 0 := by
    have heval : sK ^ n * fK.eval α = 0 := by rw [hα, mul_zero]
    rw [← heval]
    simp only [P, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    have hfK_sum : fK.eval α = α ^ n + ∑ i ∈ Finset.range n,
        localRingAtToAlgClosure Q (f.coeff i) * α ^ i := by
      conv_lhs => rw [Polynomial.eval_eq_sum_range, hf.natDegree_map]
      rw [Finset.sum_range_succ, add_comm]
      congr 1
      · simp [fK, n, hf.coeff_natDegree]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [fK]
    rw [hfK_sum, mul_add, ← mul_pow, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hci : algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) (c i) =
        sK * localRingAtToAlgClosure Q (f.coeff i) := by
      have := congrArg (localRingAtToAlgClosure Q) (hc i hi_lt.le)
      simpa [localRingAtToAlgClosure, sK] using this
    change (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) (c i) *
      sK ^ (n - 1 - i)) * β ^ i = _
    rw [hci]
    have hexp : 1 + (n - 1 - i) + i = n := by omega
    calc
      (sK * localRingAtToAlgClosure Q (f.coeff i) * sK ^ (n - 1 - i)) * (sK * α) ^ i
          = sK ^ (1 + (n - 1 - i) + i) * (localRingAtToAlgClosure Q (f.coeff i) * α ^ i) := by
            rw [mul_pow]; ring
      _ = sK ^ n * (localRingAtToAlgClosure Q (f.coeff i) * α ^ i) := by rw [hexp]
  have hβ_int : IsIntegral ℤ β :=
    isIntegral_trans (R := ℤ) (A := 𝓞 (AlgebraicClosure ℚ)) β ⟨P, hPm, hPβ⟩
  let βO : 𝓞 (AlgebraicClosure ℚ) :=
    NumberField.RingOfIntegers.restrict (fun _ : Unit ↦ β) (fun _ ↦ hβ_int) ()
  let r : LocalRingAt Q := IsLocalization.mk' (LocalRingAt Q) βO s
  refine ⟨r, ?_⟩
  apply injective_localRingAtToAlgClosure Q
  have hrK : localRingAtToAlgClosure Q r = α :=
    (IsLocalization.lift_mk'_spec _ _ _ _).mpr rfl
  rw [map_zero]
  exact (Polynomial.eval_map_apply (localRingAtToAlgClosure Q) r).symm.trans (hrK ▸ hα)

/-- Every monic polynomial over `LocalRingAt Q` factors completely into monic linear factors. -/
private theorem exists_splits_monic_localRingAt :
    ∀ {d : ℕ} {f : (LocalRingAt Q)[X]}, f.Monic → f.natDegree = d →
      ∃ s : Multiset (LocalRingAt Q), f = (s.map fun r ↦ X - C r).prod
  | 0, f, hf, hd =>
      ⟨0, by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd, ← hd, hf.coeff_natDegree]
        simp⟩
  | d + 1, f, hf, hd => by
      obtain ⟨r, hr⟩ := exists_root_in_localRingAt Q hf (by omega)
      obtain ⟨g, hfg⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have h1 : (X - C r : (LocalRingAt Q)[X]).Monic := Polynomial.monic_X_sub_C r
      have hgm : g.Monic := h1.of_mul_monic_left (hfg ▸ hf)
      have hgd : g.natDegree = d := by
        have hdeg := h1.natDegree_mul hgm
        rw [← hfg, hd, Polynomial.natDegree_X_sub_C] at hdeg
        omega
      obtain ⟨s, rfl⟩ := exists_splits_monic_localRingAt hgm hgd
      exact ⟨r ::ₘ s, by simp [hfg]⟩

/-- Strict Henselian local ring structure on `LocalRingAt Q` (which automatically provides
`HenselianRing (LocalRingAt Q) (IsLocalRing.maximalIdeal (LocalRingAt Q))`). -/
instance instHenselianLocalRingLocalRingAt : HenselianLocalRing (LocalRingAt Q) where
  is_henselian f hf a₀ ha₀ _ := by
    obtain ⟨s, rfl⟩ := exists_splits_monic_localRingAt Q hf rfl
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at ha₀
    have hprime : (IsLocalRing.maximalIdeal (LocalRingAt Q)).IsPrime :=
      (IsLocalRing.maximalIdeal.isMaximal (LocalRingAt Q)).isPrime
    obtain ⟨y, hy, hyI⟩ := (hprime.multiset_prod_mem_iff_exists_mem _).mp ha₀
    obtain ⟨r, hrs, rfl⟩ := Multiset.mem_map.mp hy
    refine ⟨r, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X - C r,
        Multiset.mem_map.mpr ⟨r, hrs, rfl⟩, by simp⟩)
    · have ha₀r : a₀ - r ∈ IsLocalRing.maximalIdeal (LocalRingAt Q) := by
        simpa using hyI
      simpa using neg_mem ha₀r

end ResidueAndHenselian

/-! ### 2. Coordinate Rings, Smooth Affine Pullback, and Reduction of `Y₁(L)` -/

/-- Coordinate ring `Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤)` of the affine modular curve
`Y₁(L)` over a commutative ring `R`. -/
noncomputable abbrev Y1CoordRing (R : Type u) [CommRing R] (L : ℕ) [NeZero L] : Type u :=
  Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤)

/-- Canonical `R`-algebra structure on `Y1CoordRing R L` via `(yOne (Spec R) L).structureMap`. -/
noncomputable instance instAlgebraY1CoordRing (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    Algebra R (Y1CoordRing R L) :=
  (((EllObj.yOne (Spec (.of R)) L).structureMap.appTop).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra

/-- Function field `FractionRing (Y1CoordRing R L)` of the modular curve `Y₁(L)` over `R`. -/
noncomputable abbrev Y1FunctionField (R : Type u) [CommRing R] (L : ℕ) [NeZero L] : Type u :=
  FractionRing (Y1CoordRing R L)

section BaseChange

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- Nonvanishing of `(L : (Spec R).residueField b)` whenever `(L : R)` is a unit in `R`. -/
theorem residueField_natCast_ne_zero_of_isUnit {R : Type u} [CommRing R] {L : ℕ}
    (hLR : IsUnit (L : R)) (b : Spec (.of R)) :
    (L : (Spec (.of R)).residueField b) ≠ 0 := by
  have hu : IsUnit (algebraMap R ((Spec (.of R)).residueField b) (L : R)) :=
    hLR.map (algebraMap R ((Spec (.of R)).residueField b))
  rw [map_natCast] at hu
  exact hu.ne_zero

/-- `Y₁(L)` over `Spec R` has affine base whenever `(L : R)` is invertible in `R`. -/
theorem isAffine_yOne_of_isUnit (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (hLR : IsUnit (L : R)) :
    IsAffine (EllObj.yOne (Spec (.of R)) L).base :=
  EllObj.isAffine_yOne_base (Spec (.of R)) L (residueField_natCast_ne_zero_of_isUnit hLR)

/-- `Y₁(L)` over `Spec R` is smooth over `Spec R` for `4 ≤ L` when `(L : R)` is invertible. -/
theorem smooth_yOne_of_isUnit (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    Smooth (EllObj.yOne (Spec (.of R)) L).structureMap :=
  EllObj.smooth_yOne_structureMap (Spec (.of R)) L
    (residueField_natCast_ne_zero_of_isUnit hLR) h4

/-- In particular, `Y₁(L)` over `ℤ[1/L]` (`Localization.Away (L : ℤ)`) is smooth and affine. -/
theorem smooth_and_isAffine_yOne_over_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Smooth (EllObj.yOne (Spec (.of (Localization.Away (L : ℤ)))) L).structureMap ∧
      IsAffine (EllObj.yOne (Spec (.of (Localization.Away (L : ℤ)))) L).base := by
  have hL : IsUnit (L : Localization.Away (L : ℤ)) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (L : ℤ)
  exact ⟨smooth_yOne_of_isUnit _ L h4 hL, isAffine_yOne_of_isUnit _ L hL⟩

/-- `Y1CoordRing R L` is a smooth `R`-algebra whenever `4 ≤ L` and `(L : R)` is a unit in `R`. -/
theorem smooth_y1CoordRing_of_isUnit (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    Algebra.Smooth R (Y1CoordRing R L) := by
  have hsm := smooth_yOne_of_isUnit R L h4 hLR
  let _ : IsAffine (EllObj.yOne (Spec (.of R)) L).base := isAffine_yOne_of_isUnit R L hLR
  have happTop : ((EllObj.yOne (Spec (.of R)) L).structureMap.appTop).hom.Smooth :=
    HasRingHomProperty.appTop (P := @Smooth) (EllObj.yOne (Spec (.of R)) L).structureMap hsm
  have hbij : ((Scheme.ΓSpecIso (.of R)).inv.hom).Smooth :=
    RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (.of R)).inv.hom)
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective
  exact RingHom.smooth_algebraMap.mp (hbij.comp happTop)

/-- Flatness of `Y1CoordRing R L` over `R` whenever `4 ≤ L` and `(L : R)` is a unit in `R`. -/
theorem flat_y1CoordRing_of_isUnit (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    Module.Flat R (Y1CoordRing R L) :=
  have := smooth_y1CoordRing_of_isUnit R L h4 hLR
  Algebra.Smooth.flat R (Y1CoordRing R L)

/-- Re-indexing an object of `EllObj B'` along `b : B' ⟶ B`. -/
abbrev pushBaseObj {B B' : Scheme.{u}} (b : B' ⟶ B) (X : EllObj B') : EllObj B :=
  { base := X.base, structureMap := X.structureMap ≫ b, curve := X.curve }

/-- Re-indexing an arrow of `EllObj B'` along `b : B' ⟶ B`. -/
def pushBaseHom {B B' : Scheme.{u}} (b : B' ⟶ B) {X Y : EllObj B'} (f : X ⟶ Y) :
    pushBaseObj b X ⟶ pushBaseObj b Y where
  base := f.base
  base_structureMap := by rw [← Category.assoc, f.base_structureMap]
  total := f.total
  isPullback := f.isPullback
  zero_total := f.zero_total

/-- Uniqueness criterion for arrows into `EllObj.yOne B L` (`4 ≤ L`) via pullback of `yOnePoint`. -/
theorem hom_yOne_Unique {B : Scheme.{u}} {L : ℕ} [NeZero L] (h4 : 4 ≤ L)
    {X : EllObj B} {k₁ k₂ : X ⟶ EllObj.yOne B L}
    (h : EllipticCurveGeom.pointsPullback k₁.isPullback k₁.zero_total
        (EllObj.yOnePoint (B := B) (N := L)) =
      EllipticCurveGeom.pointsPullback k₂.isPullback k₂.zero_total
        (EllObj.yOnePoint (B := B) (N := L))) :
    k₁ = k₂ := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4
  have hpoint (k : X ⟶ EllObj.yOne B L) :
      (ModuliProblem.naiveLevelEquiv X (R.homEquiv k)).1 (.ofAdd 1) =
        EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
          (EllObj.yOnePoint (B := B) (N := L)) := by
    have hcomp := R.homEquiv_comp k (𝟙 _)
    rw [Category.comp_id] at hcomp
    have hmap := DFunLike.congr_fun
      (ModuliProblem.naiveLevelEquiv_map k (R.homEquiv (𝟙 _))) (.ofAdd 1)
    rw [hcomp, hmap, MonoidHom.comp_apply,
      ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4]
  apply R.homEquiv.injective
  apply (ModuliProblem.naiveLevelEquiv X).injective
  apply Subtype.ext
  apply (TauCeti.zmodMonoidHomEquiv L _).injective
  apply Subtype.ext
  rw [TauCeti.coe_zmodMonoidHomEquiv_apply, TauCeti.coe_zmodMonoidHomEquiv_apply,
    hpoint k₁, hpoint k₂, h]

/-- Existence of an arrow into `EllObj.yOne B L` (`4 ≤ L`) pulling `yOnePoint` back to a given
point `P` of naive exact order `L`. -/
theorem exists_hom_yOne_of_point {B : Scheme.{u}} {L : ℕ} [NeZero L] (h4 : 4 ≤ L)
    {X : EllObj B} {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    (hP : X.curve.IsOfNaiveExactOrder P L) :
    ∃ k : X ⟶ EllObj.yOne B L,
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (EllObj.yOnePoint (B := B) (N := L)) = P := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4
  let α : (ModuliProblem.gammaOneNaive B L).obj (op X) :=
    (ModuliProblem.naiveLevelEquiv X).symm
      ⟨(TauCeti.zmodMonoidHomEquiv L _).symm ⟨P, hP.pow_eq_one⟩,
        EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by
          rw [TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one]
          exact hP)⟩
  refine ⟨R.homEquiv.symm α, ?_⟩
  have hcomp := R.homEquiv_comp (R.homEquiv.symm α) (𝟙 _)
  rw [Category.comp_id, Equiv.apply_symm_apply] at hcomp
  have hmap := DFunLike.congr_fun
    (ModuliProblem.naiveLevelEquiv_map (R.homEquiv.symm α) (R.homEquiv (𝟙 _))) (.ofAdd 1)
  rw [← hcomp, Equiv.apply_symm_apply, TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one,
    MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4] at hmap
  exact hmap.symm

/-- Canonical arrow `pushBaseObj b (yOne B' L) ⟶ yOne B L` in `EllObj B` (`4 ≤ L`). -/
noncomputable def yOnePushHom {B B' : Scheme.{u}} (b : B' ⟶ B) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) : pushBaseObj b (EllObj.yOne B' L) ⟶ EllObj.yOne B L :=
  (exists_hom_yOne_of_point h4 (X := pushBaseObj b (EllObj.yOne B' L))
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B') (N := L))).choose

/-- `yOnePushHom` pulls back `yOnePoint` on `B` to `yOnePoint` on `B'`. -/
theorem pointsPullback_yOnePushHom {B B' : Scheme.{u}} (b : B' ⟶ B) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    EllipticCurveGeom.pointsPullback (yOnePushHom b L h4).isPullback
        (yOnePushHom b L h4).zero_total (EllObj.yOnePoint (B := B) (N := L)) =
      EllObj.yOnePoint (B := B') (N := L) :=
  (exists_hom_yOne_of_point h4 (X := pushBaseObj b (EllObj.yOne B' L))
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B') (N := L))).choose_spec

/-- Canonical base-change morphism `(yOne B' L).base ⟶ (yOne B L).base` along `b : B' ⟶ B`
(`4 ≤ L`). -/
noncomputable def yOneBaseMap {B B' : Scheme.{u}} (b : B' ⟶ B) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (EllObj.yOne B' L).base ⟶ (EllObj.yOne B L).base :=
  (yOnePushHom b L h4).base

/-- The base morphism of `yOnePushHom b L h4` is `yOneBaseMap b L h4`. -/
theorem yOnePushHom_base {B B' : Scheme.{u}} (b : B' ⟶ B) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (yOnePushHom b L h4).base = yOneBaseMap b L h4 :=
  (rfl)

/-- `yOneBaseMap b L h4` commutes with structure morphisms over `b : B' ⟶ B`. -/
@[reassoc]
theorem yOneBaseMap_structureMap {B B' : Scheme.{u}} (b : B' ⟶ B) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    yOneBaseMap b L h4 ≫ (EllObj.yOne B L).structureMap =
      (EllObj.yOne B' L).structureMap ≫ b :=
  (yOnePushHom b L h4).base_structureMap

/-- `yOneBaseMap` sends `𝟙 B` to `𝟙 (EllObj.yOne B L).base`. -/
@[simp]
theorem yOneBaseMap_id (B : Scheme.{u}) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    yOneBaseMap (𝟙 B) L h4 = 𝟙 (EllObj.yOne B L).base := by
  let jId : EllObj.yOne B L ⟶ pushBaseObj (𝟙 B) (EllObj.yOne B L) :=
    EllObj.Hom.mk (𝟙 _) (by simp) (𝟙 _) (IsPullback.id_horiz _) (by simp)
  have heq : jId ≫ yOnePushHom (𝟙 B) L h4 = 𝟙 (EllObj.yOne B L) := by
    refine hom_yOne_Unique h4 ?_
    have hidP : EllipticCurveGeom.pointsPullback (EllObj.Hom.isPullback (𝟙 (EllObj.yOne B L)))
        (EllObj.Hom.zero_total (𝟙 (EllObj.yOne B L))) (EllObj.yOnePoint (B := B) (N := L)) =
        EllObj.yOnePoint (B := B) (N := L) := by
      symm
      rw [EllipticCurveGeom.eq_pointsPullback_iff]
      simp
    symm
    rw [hidP, EllipticCurveGeom.eq_pointsPullback_iff, EllObj.comp_total, EllObj.comp_base]
    change (EllObj.yOnePoint (B := B) (N := L)).left ≫
        𝟙 _ ≫ (yOnePushHom (𝟙 B) L h4).total =
      (𝟙 _ ≫ (yOnePushHom (𝟙 B) L h4).base) ≫ _
    rw [Category.id_comp, Category.id_comp,
      ← EllipticCurveGeom.pointsPullback_left_comp
        (yOnePushHom (𝟙 B) L h4).isPullback (yOnePushHom (𝟙 B) L h4).zero_total,
      pointsPullback_yOnePushHom]
  simpa [yOneBaseMap, jId] using congrArg EllObj.Hom.base heq

/-- `yOneBaseMap` preserves composition of base morphisms. -/
theorem yOneBaseMap_comp {B B' B'' : Scheme.{u}} (b' : B'' ⟶ B') (b : B' ⟶ B)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    yOneBaseMap (b' ≫ b) L h4 = yOneBaseMap b' L h4 ≫ yOneBaseMap b L h4 := by
  let jComp : pushBaseObj (b' ≫ b) (EllObj.yOne B'' L) ⟶
      pushBaseObj b (pushBaseObj b' (EllObj.yOne B'' L)) :=
    EllObj.Hom.mk (𝟙 _) (by simp) (𝟙 _) (IsPullback.id_horiz _) (by simp)
  have heq : yOnePushHom (b' ≫ b) L h4 =
      jComp ≫ pushBaseHom b (yOnePushHom b' L h4) ≫ yOnePushHom b L h4 := by
    refine hom_yOne_Unique h4 ?_
    rw [pointsPullback_yOnePushHom, EllipticCurveGeom.eq_pointsPullback_iff,
      EllObj.comp_total, EllObj.comp_total, EllObj.comp_base, EllObj.comp_base]
    change (EllObj.yOnePoint (B := B'') (N := L)).left ≫
        𝟙 _ ≫ (yOnePushHom b' L h4).total ≫ (yOnePushHom b L h4).total =
      (𝟙 _ ≫ (yOnePushHom b' L h4).base ≫ (yOnePushHom b L h4).base) ≫
        (EllObj.yOnePoint (B := B) (N := L)).left
    rw [Category.id_comp, Category.id_comp]
    have h1 := EllipticCurveGeom.pointsPullback_left_comp
      (yOnePushHom b' L h4).isPullback (yOnePushHom b' L h4).zero_total
      (EllObj.yOnePoint (B := B') (N := L))
    rw [pointsPullback_yOnePushHom] at h1
    have h2 := EllipticCurveGeom.pointsPullback_left_comp
      (yOnePushHom b L h4).isPullback (yOnePushHom b L h4).zero_total
      (EllObj.yOnePoint (B := B) (N := L))
    rw [pointsPullback_yOnePushHom] at h2
    rw [reassoc_of% h1, h2, Category.assoc]
  simpa [yOneBaseMap, pushBaseHom, jComp] using congrArg EllObj.Hom.base heq

/-- Universal pullback property of `(yOne B' L).base` over `b : B' ⟶ B` (`4 ≤ L`). -/
theorem isPullback_yOneBaseMap {B B' : Scheme.{u}} (b : B' ⟶ B) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    IsPullback (yOneBaseMap b L h4) (EllObj.yOne B' L).structureMap
      (EllObj.yOne B L).structureMap b := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (yOneBaseMap_structureMap b L h4)
    (fun s ↦
      let XZ := (EllObj.yOne B L).baseChangeFunctor.obj (Over.mk s.fst)
      let fZ := (EllObj.yOne B L).baseChangeFunctorHom (Over.mk s.fst)
      let XZ' : EllObj B' := { base := XZ.base, structureMap := s.snd, curve := XZ.curve }
      let hord := EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback fZ.isPullback fZ.zero_total
      (exists_hom_yOne_of_point h4 (X := XZ') hord).choose.base)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hfst hsnd ↦ ?_))
  · let XZ := (EllObj.yOne B L).baseChangeFunctor.obj (Over.mk s.fst)
    let fZ := (EllObj.yOne B L).baseChangeFunctorHom (Over.mk s.fst)
    have hfZ_base : fZ.base = s.fst :=
      (EllObj.baseChangeFunctorHom_base _).trans (Over.mk_hom _)
    let XZ' : EllObj B' := { base := XZ.base, structureMap := s.snd, curve := XZ.curve }
    have hord := (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)).pointsPullback
      fZ.isPullback fZ.zero_total
    let mHom : XZ' ⟶ EllObj.yOne B' L := (exists_hom_yOne_of_point h4 (X := XZ') hord).choose
    have hmP := (exists_hom_yOne_of_point h4 (X := XZ') hord).choose_spec
    let fZb : pushBaseObj b XZ' ⟶ EllObj.yOne B L :=
      EllObj.Hom.mk fZ.base (by rw [hfZ_base]; exact s.condition) fZ.total fZ.isPullback
        fZ.zero_total
    have heq : pushBaseHom b mHom ≫ yOnePushHom b L h4 = fZb := by
      refine hom_yOne_Unique h4 ?_
      symm
      rw [EllipticCurveGeom.eq_pointsPullback_iff, EllObj.comp_total, EllObj.comp_base]
      have h1 := EllipticCurveGeom.pointsPullback_left_comp mHom.isPullback mHom.zero_total
        (EllObj.yOnePoint (B := B') (N := L))
      rw [hmP] at h1
      have h2 := EllipticCurveGeom.pointsPullback_left_comp
        (yOnePushHom b L h4).isPullback (yOnePushHom b L h4).zero_total
        (EllObj.yOnePoint (B := B) (N := L))
      rw [pointsPullback_yOnePushHom] at h2
      have htot : (pushBaseHom b mHom).total = mHom.total := rfl
      have hbas : (pushBaseHom b mHom).base = mHom.base := rfl
      have hPZ_eq : EllipticCurveGeom.pointsPullback fZb.isPullback fZb.zero_total
          (EllObj.yOnePoint (B := B) (N := L)) =
        EllipticCurveGeom.pointsPullback fZ.isPullback fZ.zero_total
          (EllObj.yOnePoint (B := B) (N := L)) :=
        (EllipticCurveGeom.eq_pointsPullback_iff (hg := fZ.isPullback) (h0 := fZ.zero_total)).mpr
          (EllipticCurveGeom.pointsPullback_left_comp fZb.isPullback fZb.zero_total _)
      rw [hPZ_eq, htot, hbas, reassoc_of% h1, h2, Category.assoc]
    exact (congrArg EllObj.Hom.base heq).trans hfZ_base
  · let XZ := (EllObj.yOne B L).baseChangeFunctor.obj (Over.mk s.fst)
    let fZ := (EllObj.yOne B L).baseChangeFunctorHom (Over.mk s.fst)
    let XZ' : EllObj B' := { base := XZ.base, structureMap := s.snd, curve := XZ.curve }
    have hord := (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)).pointsPullback
      fZ.isPullback fZ.zero_total
    exact (exists_hom_yOne_of_point h4 (X := XZ') hord).choose.base_structureMap
  · let XZ := (EllObj.yOne B L).baseChangeFunctor.obj (Over.mk s.fst)
    let fZ := (EllObj.yOne B L).baseChangeFunctorHom (Over.mk s.fst)
    have hfZ_base : fZ.base = s.fst :=
      (EllObj.baseChangeFunctorHom_base _).trans (Over.mk_hom _)
    let XZ' : EllObj B' := { base := XZ.base, structureMap := s.snd, curve := XZ.curve }
    have hord := (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)).pointsPullback
      fZ.isPullback fZ.zero_total
    let mHom : XZ' ⟶ EllObj.yOne B' L := (exists_hom_yOne_of_point h4 (X := XZ') hord).choose
    have hmP := (exists_hom_yOne_of_point h4 (X := XZ') hord).choose_spec
    let fZb : pushBaseObj b XZ' ⟶ EllObj.yOne B L :=
      EllObj.Hom.mk fZ.base (by rw [hfZ_base]; exact s.condition) fZ.total fZ.isPullback
        fZ.zero_total
    have hfst' : m ≫ (yOnePushHom b L h4).base = fZb.base := hfst.trans hfZ_base.symm
    let lb := EllObj.Hom.lift (yOnePushHom b L h4) fZb m hfst'
    have hlb_base : lb.base = m := EllObj.Hom.lift_base _ _ _ _
    let l' : XZ' ⟶ EllObj.yOne B' L :=
      EllObj.Hom.mk lb.base (by rw [hlb_base]; exact hsnd) lb.total lb.isPullback lb.zero_total
    have hl' : l' = mHom := by
      refine hom_yOne_Unique h4 ?_
      symm
      rw [hmP, EllipticCurveGeom.eq_pointsPullback_iff]
      apply (yOnePushHom b L h4).isPullback.hom_ext
      · have htot : l'.total ≫ (yOnePushHom b L h4).total = fZ.total :=
          EllObj.Hom.lift_total_total (yOnePushHom b L h4) fZb m hfst'
        have h2 := EllipticCurveGeom.pointsPullback_left_comp
          (yOnePushHom b L h4).isPullback (yOnePushHom b L h4).zero_total
          (EllObj.yOnePoint (B := B) (N := L))
        rw [pointsPullback_yOnePushHom] at h2
        have hfst_l' : l'.base ≫ (yOnePushHom b L h4).base = fZ.base := by
          change lb.base ≫ (yOnePushHom b L h4).base = fZb.base
          rw [hlb_base]
          exact hfst'
        rw [Category.assoc, htot, EllipticCurveGeom.pointsPullback_left_comp,
          Category.assoc, h2, ← Category.assoc, hfst_l']
      · rw [Category.assoc, l'.total_structureMap, ← Category.assoc]
        have hw : (EllipticCurveGeom.pointsPullback fZ.isPullback fZ.zero_total
            (EllObj.yOnePoint (B := B) (N := L))).left ≫ XZ'.curve.structureMap = 𝟙 _ :=
          Over.w (EllipticCurveGeom.pointsPullback fZ.isPullback fZ.zero_total
            (EllObj.yOnePoint (B := B) (N := L)))
        rw [hw, Category.id_comp]
        have hw' : (EllObj.yOnePoint (B := B') (N := L)).left ≫
            (EllObj.yOne B' L).curve.structureMap = 𝟙 _ := by
          simp
        rw [Category.assoc, hw']
        exact (Category.comp_id _).symm
    exact hlb_base.symm.trans (congrArg EllObj.Hom.base hl')

/-- Covariant functoriality of `Y1CoordRing R L` in the base ring `R` (`4 ≤ L`). -/
noncomputable def y1CoordRingMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Y1CoordRing R L →+* Y1CoordRing S L :=
  ((yOneBaseMap (Spec.map (CommRingCat.ofHom φ)) L h4).appTop).hom

/-- Evaluation formula for `y1CoordRingMap φ L h4`. -/
theorem y1CoordRingMap_apply {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (x : Y1CoordRing R L) :
    y1CoordRingMap φ L h4 x =
      ((yOneBaseMap (Spec.map (CommRingCat.ofHom φ)) L h4).appTop).hom x :=
  (rfl)

/-- `y1CoordRingMap` commutes with `algebraMap` along `φ : R →+* S`. -/
theorem y1CoordRingMap_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (r : R) :
    y1CoordRingMap φ L h4 (algebraMap R (Y1CoordRing R L) r) =
      algebraMap S (Y1CoordRing S L) (φ r) := by
  have hstr := yOneBaseMap_structureMap (Spec.map (CommRingCat.ofHom φ)) L h4
  have happ := congrArg (fun f ↦ (f.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) hstr
  have hnat : ((Spec.map (CommRingCat.ofHom φ)).appTop).hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom r) =
      (Scheme.ΓSpecIso (.of S)).inv.hom (φ r) :=
    congrArg (fun g : CommRingCat.of R ⟶ _ ↦ g.hom r)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
  change ((yOneBaseMap (Spec.map (CommRingCat.ofHom φ)) L h4).appTop).hom
      (((EllObj.yOne (Spec (.of R)) L).structureMap.appTop).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r)) =
      (((EllObj.yOne (Spec (.of S)) L).structureMap.appTop).hom
        ((Scheme.ΓSpecIso (.of S)).inv.hom (φ r)))
  rw [← hnat]
  exact happ

/-- `y1CoordRingMap` sends `RingHom.id R` to `RingHom.id (Y1CoordRing R L)`. -/
@[simp]
theorem y1CoordRingMap_id (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    y1CoordRingMap (RingHom.id R) L h4 = RingHom.id (Y1CoordRing R L) := by
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id R)) = 𝟙 (Spec (.of R)) := by
    change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
    exact Scheme.Spec.map_id _
  ext x
  change ((yOneBaseMap (Spec.map (CommRingCat.ofHom (RingHom.id R))) L h4).appTop).hom x = x
  rw [hid, yOneBaseMap_id]
  rfl

/-- `y1CoordRingMap` preserves composition of base ring homomorphisms. -/
theorem y1CoordRingMap_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    y1CoordRingMap (ψ.comp φ) L h4 = (y1CoordRingMap ψ L h4).comp (y1CoordRingMap φ L h4) := by
  have hcomp : Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
    change Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom ψ) = _
    exact Spec.map_comp _ _
  ext x
  change ((yOneBaseMap (Spec.map (CommRingCat.ofHom (ψ.comp φ))) L h4).appTop).hom x = _
  rw [hcomp, yOneBaseMap_comp]
  rfl

/-- Pullback square identifying `(yOne (Spec S) L).base` with the fiber product of `Spec S` and
`Spec (Y1CoordRing R L)` over `Spec R` when `4 ≤ L` and `(L : R)` is invertible in `R`. -/
private theorem isPullback_yOneBase_spec (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    let _ : IsAffine (EllObj.yOne (Spec (.of R)) L).base := isAffine_yOne_of_isUnit R L hLR
    IsPullback (EllObj.yOne (Spec (.of S)) L).structureMap
      (yOneBaseMap (Spec.map (CommRingCat.ofHom (algebraMap R S))) L h4 ≫
        (EllObj.yOne (Spec (.of R)) L).base.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Y1CoordRing R L)))) := by
  let _ : IsAffine (EllObj.yOne (Spec (.of R)) L).base := isAffine_yOne_of_isUnit R L hLR
  have hstrR : (EllObj.yOne (Spec (.of R)) L).base.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Y1CoordRing R L))) =
      (EllObj.yOne (Spec (.of R)) L).structureMap ≫ 𝟙 (Spec (.of R)) := by
    rw [Category.comp_id, ← Iso.eq_inv_comp]
    have hnat := Scheme.isoSpec_inv_naturality (EllObj.yOne (Spec (.of R)) L).structureMap
    rw [← hnat, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  exact ((isPullback_yOneBaseMap (Spec.map (CommRingCat.ofHom (algebraMap R S))) L h4).paste_horiz
    (IsPullback.of_horiz_isIso ⟨hstrR⟩)).flip

/-- Canonical scheme isomorphism `(yOne (Spec S) L).base ≅ Spec (S ⊗[R] Y1CoordRing R L)` when
`4 ≤ L` and `(L : R)` is invertible in `R`. -/
private noncomputable def yOneBaseIsoSpecTensor (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    (EllObj.yOne (Spec (.of S)) L).base ≅ Spec (.of (S ⊗[R] Y1CoordRing R L)) :=
  (isPullback_yOneBase_spec R S L h4 hLR).isoPullback ≪≫ pullbackSpecIso R S (Y1CoordRing R L)

/-- Canonical `S`-algebra isomorphism `S ⊗[R] Y1CoordRing R L ≃ₐ[S] Y1CoordRing S L` whenever
`4 ≤ L` and `(L : R)` is invertible in `R`. -/
noncomputable def y1CoordRingBaseChangeEquiv (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    S ⊗[R] Y1CoordRing R L ≃ₐ[S] Y1CoordRing S L := by
  let eScheme := yOneBaseIsoSpecTensor R S L h4 hLR
  let eComm : CommRingCat.of (S ⊗[R] Y1CoordRing R L) ≅ CommRingCat.of (Y1CoordRing S L) :=
    (Scheme.ΓSpecIso (.of (S ⊗[R] Y1CoordRing R L))).symm ≪≫
      Scheme.Γ.mapIso eScheme.op
  let eRing : S ⊗[R] Y1CoordRing R L ≃+* Y1CoordRing S L := eComm.commRingCatIsoToRingEquiv
  have hleft : ∀ s : S, eRing (s ⊗ₜ[R] 1) = algebraMap S (Y1CoordRing S L) s := by
    intro s
    have heScheme_fst : eScheme.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] Y1CoordRing R L))) =
        (EllObj.yOne (Spec (.of S)) L).structureMap := by
      dsimp [eScheme, yOneBaseIsoSpecTensor]
      rw [Category.assoc, pullbackSpecIso_hom_fst', IsPullback.isoPullback_hom_fst]
    have h2 := congrArg (fun f ↦ (f.appTop).hom ((Scheme.ΓSpecIso (.of S)).inv.hom s))
      heScheme_fst
    have hnat : ((Spec.map (CommRingCat.ofHom
        (algebraMap S (S ⊗[R] Y1CoordRing R L)))).appTop).hom
        ((Scheme.ΓSpecIso (.of S)).inv.hom s) =
        (Scheme.ΓSpecIso (.of (S ⊗[R] Y1CoordRing R L))).inv.hom (s ⊗ₜ[R] 1) :=
      congrArg (fun g : CommRingCat.of S ⟶ _ ↦ g.hom s)
        (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (algebraMap S (S ⊗[R] Y1CoordRing R L)))).symm
    change (eScheme.hom.appTop).hom
      ((Scheme.ΓSpecIso (.of (S ⊗[R] Y1CoordRing R L))).inv.hom (s ⊗ₜ[R] 1)) =
      (((EllObj.yOne (Spec (.of S)) L).structureMap.appTop).hom
        ((Scheme.ΓSpecIso (.of S)).inv.hom s))
    rw [← hnat]
    exact h2
  exact AlgEquiv.ofRingEquiv (f := eRing) hleft

/-- Action of `y1CoordRingBaseChangeEquiv` on pure tensors `s ⊗ₜ x`. -/
theorem y1CoordRingBaseChangeEquiv_tmul (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (s : S)
    (x : Y1CoordRing R L) :
    y1CoordRingBaseChangeEquiv R S L h4 hLR (s ⊗ₜ[R] x) =
      algebraMap S (Y1CoordRing S L) s * y1CoordRingMap (algebraMap R S) L h4 x := by
  have hdecomp : (s ⊗ₜ[R] x : S ⊗[R] Y1CoordRing R L) =
      algebraMap S (S ⊗[R] Y1CoordRing R L) s * (1 ⊗ₜ[R] x) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [hdecomp, map_mul, AlgEquiv.commutes]
  congr 1
  let _ : IsAffine (EllObj.yOne (Spec (.of R)) L).base := isAffine_yOne_of_isUnit R L hLR
  let eScheme := yOneBaseIsoSpecTensor R S L h4 hLR
  let incRight : Y1CoordRing R L →+* S ⊗[R] Y1CoordRing R L :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := Y1CoordRing R L)).toRingHom
  have hsnd : eScheme.hom ≫ Spec.map (CommRingCat.ofHom incRight) =
      yOneBaseMap (Spec.map (CommRingCat.ofHom (algebraMap R S))) L h4 ≫
        (EllObj.yOne (Spec (.of R)) L).base.isoSpec.hom := by
    dsimp [eScheme, yOneBaseIsoSpecTensor, incRight]
    rw [Category.assoc, pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]
  have h2 := congrArg (fun f ↦
    (f.appTop).hom ((Scheme.ΓSpecIso Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤)).inv.hom x)) hsnd
  have hnat : ((Spec.map (CommRingCat.ofHom incRight)).appTop).hom
      ((Scheme.ΓSpecIso Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤)).inv.hom x) =
      (Scheme.ΓSpecIso (.of (S ⊗[R] Y1CoordRing R L))).inv.hom (1 ⊗ₜ[R] x) :=
    congrArg (fun g : Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤) ⟶ _ ↦ g.hom x)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom incRight)).symm
  have hisoR : (((EllObj.yOne (Spec (.of R)) L).base.isoSpec.hom).appTop).hom
      ((Scheme.ΓSpecIso Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤)).inv.hom x) = x := by
    have hhom : ((EllObj.yOne (Spec (.of R)) L).base.isoSpec.hom).appTop =
        (Scheme.ΓSpecIso Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤)).hom := by
      change (EllObj.yOne (Spec (.of R)) L).base.toSpecΓ.appTop = _
      exact Scheme.toSpecΓ_appTop _
    rw [hhom]
    exact congrArg (fun g : Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤) ⟶ _ ↦ g.hom x)
      (Scheme.ΓSpecIso Γ((EllObj.yOne (Spec (.of R)) L).base, ⊤)).inv_hom_id
  change (eScheme.hom.appTop).hom
      ((Scheme.ΓSpecIso (.of (S ⊗[R] Y1CoordRing R L))).inv.hom (1 ⊗ₜ[R] x)) =
    ((yOneBaseMap (Spec.map (CommRingCat.ofHom (algebraMap R S))) L h4).appTop).hom x
  rw [← hnat]
  exact h2.trans (congrArg _ hisoR)

/-- Quotient compatibility `Y1CoordRing R L ⧸ I · Y1CoordRing R L ≃ₐ[R ⧸ I] Y1CoordRing (R ⧸ I) L`
for any ideal `I` of `R` when `4 ≤ L` and `(L : R)` is invertible in `R`. -/
noncomputable def y1CoordRingQuotientEquiv (R : Type u) [CommRing R] (I : Ideal R)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    (Y1CoordRing R L ⧸ I.map (algebraMap R (Y1CoordRing R L))) ≃ₐ[R ⧸ I]
      Y1CoordRing (R ⧸ I) L :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Y1CoordRing R L) I).trans
    (y1CoordRingBaseChangeEquiv R (R ⧸ I) L h4 hLR)

/-- Evaluation of `y1CoordRingQuotientEquiv` on quotient classes. -/
@[simp]
theorem y1CoordRingQuotientEquiv_mk (R : Type u) [CommRing R] (I : Ideal R)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (x : Y1CoordRing R L) :
    y1CoordRingQuotientEquiv R I L h4 hLR (Ideal.Quotient.mk _ x) =
      y1CoordRingMap (Ideal.Quotient.mk I) L h4 x := by
  rw [y1CoordRingQuotientEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul]
  rfl

end BaseChange

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction

end
