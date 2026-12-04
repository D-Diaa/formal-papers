module

public import Mathlib.FieldTheory.Galois.Basic
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CyclotomicTateBase
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic

import Mathlib.RingTheory.HahnSeries.Summable
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.NumberTheory.ModularForms.QExpansion.Order

/-!
# The Classical Modular Polynomial `Φ_ℓ(X, Y) ∈ ℤ[X][Y]` at Prime Level `ℓ`

For every rational prime `ℓ`, this module constructs the classical modular polynomial
`modularPolynomial ℓ hℓ : (ℤ[X])[X]` of level `ℓ` from `TauCeti.ModularForm.cyclicIsogenyPolynomial`
and proves its arithmetic and asymptotic structure:

1. **Prime representative enumeration**: `FixedDetMatrices.primitiveReps (ℓ : ℤ)` consists of
   `scaleRep ℓ = diag(ℓ, 1)` and the `ℓ` shift matrices `shiftRep ℓ b = !![1, b; 0, ℓ]`
   (`b : Fin ℓ`).
2. **Width-`ℓ` Laurent `q`-expansions**: computing `UpperHalfPlane.laurentQExpansion ℓ` of
   `τ ↦ j (ℓ τ)` (`expand (ℓ^2) J`) and `τ ↦ j ((τ + b) / ℓ)` (`laurentRescale (ζ_ℓ^b) J`), where
   `J := laurentQExpansion 1 j` has integer coefficients and simple pole `q⁻¹`.
3. **Cyclotomic Galois descent & pole bounds**: comparing the product over `primitiveReps ℓ` with
   the Galois-invariant formal polynomial over `CyclotomicField ℓ ℚ` shows every `q`-coefficient of
   `(cyclicIsogenyPolynomial ℓ j τ).coeff k` lies in `ℤ`, with leading pole `+q^{-(ℓ+1)}` at
   `k = 0` and pole order at most `ℓ` for `1 ≤ k ≤ ℓ`.
4. **Modular polynomial & infinity-chart reciprocal**: applying
   `TauCeti.ModularForm.exists_natDegree_le_and_aeval_j_eq` produces
   `modularPolynomial ℓ hℓ : (ℤ[X])[X]` monic of degree `ℓ + 1`, with `coeff 0` monic of degree
   `ℓ + 1` and `natDegree (coeff k) ≤ ℓ` for `1 ≤ k ≤ ℓ`. Its reciprocal polynomial
   `modularInfUnitPoly ℓ hℓ ∈ ℤ[X]` has constant term `1`, yielding integrality of `1 / y` over
   `ℤ[1/x][1 / modularInfUnitPoly (1/x)]` whenever `Φ_ℓ(x, y) = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley (2013), §11.C.
* S. Lang, *Elliptic Functions*, 2nd ed., GTM **112**, Springer (1987), Ch. 5.
* J.-P. Serre, *A Course in Arithmetic*, GTM **7**, Springer (1973), §VII.3.
-/

public section

noncomputable section

open Complex Filter Matrix Polynomial Topology UpperHalfPlane
open TauCeti TauCeti.ModularForm
open scoped LaurentSeries Manifold MatrixGroups NumberField PowerSeries Real

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

local notation "𝕢" => Function.Periodic.qParam

/-! ### Section 1: Explicit Prime Enumeration of `FixedDetMatrices.primitiveReps ℓ` -/

section PrimeReps

/-- The diagonal representative `diag(ℓ, 1)` of determinant `ℓ`. -/
def scaleRep (ℓ : ℕ) : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) :=
  ⟨!![(ℓ : ℤ), 0; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The upper-triangular representative `!![1, b; 0, ℓ]` (`b : Fin ℓ`) of determinant `ℓ`. -/
def shiftRep (ℓ : ℕ) (b : Fin ℓ) : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) :=
  ⟨!![1, (b : ℤ); 0, (ℓ : ℤ)], by simp [Matrix.det_fin_two]⟩

theorem shiftRep_injective (ℓ : ℕ) : Function.Injective (shiftRep ℓ) := by
  intro b₁ b₂ h
  have h01 := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) ↦ M.1 0 1) h
  simp only [shiftRep, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01
  exact Fin.ext (Int.ofNat.inj h01)

theorem scaleRep_ne_shiftRep {ℓ : ℕ} (hℓ : ℓ.Prime) (b : Fin ℓ) :
    scaleRep ℓ ≠ shiftRep ℓ b := by
  intro h
  have h00 := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) ↦ M.1 0 0) h
  simp only [scaleRep, shiftRep, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero] at h00
  have : ℓ = 1 := Int.ofNat.inj h00
  exact hℓ.ne_one this

private theorem isPrimitive_of_entry_eq_one {M : Matrix (Fin 2) (Fin 2) ℤ} {i j : Fin 2}
    (h : M i j = 1) : TauCeti.IsPrimitive M := by
  rw [TauCeti.isPrimitive_def]
  exact ⟨(Matrix.entryAddMonoidHom ℤ i j).toIntLinearMap, h⟩

open scoped Classical in
/-- For a prime `ℓ`, `primitiveReps (ℓ : ℤ)` consists precisely of `scaleRep ℓ` and
`shiftRep ℓ b` (`b : Fin ℓ`). -/
theorem primitiveReps_prime_eq {ℓ : ℕ} (hℓ : ℓ.Prime) :
    FixedDetMatrices.primitiveReps (ℓ : ℤ) =
      insert (scaleRep ℓ) (Finset.univ.image (shiftRep ℓ)) := by
  have hℓpos : (0 : ℤ) < ℓ := Int.natCast_pos.mpr hℓ.pos
  ext A
  simp only [FixedDetMatrices.mem_primitiveReps, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h10, h00, h01, h11⟩, _⟩
    have hdet : A.1 0 0 * A.1 1 1 = (ℓ : ℤ) :=
      FixedDetMatrices.apply_zero_zero_mul_apply_one_one h10
    have h11_pos : 0 < A.1 1 1 := by nlinarith
    have habs : |A.1 1 1| = A.1 1 1 := abs_of_pos h11_pos
    have habs01 : |A.1 0 1| = A.1 0 1 := abs_of_nonneg h01
    rw [habs, habs01] at h11
    have ha_nat : A.1 0 0 = ((A.1 0 0).toNat : ℤ) := (Int.toNat_of_nonneg h00.le).symm
    have hd_nat : A.1 1 1 = ((A.1 1 1).toNat : ℤ) := (Int.toNat_of_nonneg h11_pos.le).symm
    have hmul : (A.1 0 0).toNat * (A.1 1 1).toNat = ℓ := by
      have hZ : (((A.1 0 0).toNat * (A.1 1 1).toNat : ℕ) : ℤ) = (ℓ : ℤ) := by
        rw [Nat.cast_mul, ← ha_nat, ← hd_nat]; exact hdet
      exact Int.ofNat.inj hZ
    rcases (Nat.dvd_prime hℓ).mp ⟨(A.1 1 1).toNat, hmul.symm⟩ with ha1 | haℓ
    · right
      have ha_eq : A.1 0 0 = 1 := by omega
      have hd_eq : A.1 1 1 = ℓ := by nlinarith
      have hb_lt : (A.1 0 1).toNat < ℓ := by omega
      refine ⟨⟨(A.1 0 1).toNat, hb_lt⟩, Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shiftRep, ha_eq, hd_eq, h10, Int.toNat_of_nonneg h01]
    · left
      have ha_eq : A.1 0 0 = ℓ := by omega
      have hd_eq : A.1 1 1 = 1 := by nlinarith
      have hb_eq : A.1 0 1 = 0 := by omega
      apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [scaleRep, ha_eq, hd_eq, hb_eq, h10]
  · rintro (rfl | ⟨b, rfl⟩)
    · refine ⟨⟨rfl, hℓpos, le_rfl, ?_⟩, isPrimitive_of_entry_eq_one (i := 1) (j := 1) rfl⟩
      change |(0 : ℤ)| < |(1 : ℤ)|; simp
    · refine ⟨⟨rfl, zero_lt_one, Int.natCast_nonneg _, ?_⟩,
        isPrimitive_of_entry_eq_one (i := 0) (j := 0) rfl⟩
      simp [shiftRep, abs_of_pos hℓpos, b.isLt]

theorem card_primitiveReps_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (FixedDetMatrices.primitiveReps (ℓ : ℤ)).card = ℓ + 1 := by
  classical
  rw [primitiveReps_prime_eq hℓ, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (shiftRep_injective ℓ), Finset.card_univ, Fintype.card_fin]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro b hb
  exact scaleRep_ne_shiftRep hℓ b hb.symm

theorem coe_toGLReal_scaleRep_smul {ℓ : ℕ} [NeZero ℓ] (τ : ℍ) :
    ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ : ℍ) : ℂ) =
      (ℓ : ℂ) * (τ : ℂ) := by
  have hdet : 0 < ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast NeZero.pos ℓ
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  have hM (i j : Fin 2) : ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) :
      Matrix (Fin 2) (Fin 2) ℝ) i j) = (scaleRep ℓ).1 i j := FixedDetMatrices.toGLReal_apply _ _ i j
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, hM 0 0, hM 0 1, hM 1 0, hM 1 1]
  simp [scaleRep]

theorem coe_toGLReal_shiftRep_smul {ℓ : ℕ} [NeZero ℓ] (b : Fin ℓ) (τ : ℍ) :
    ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ : ℍ) : ℂ) =
      ((τ : ℂ) + (b : ℂ)) / (ℓ : ℂ) := by
  have hdet : 0 < ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast NeZero.pos ℓ
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  have hM (i j : Fin 2) : ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) :
      Matrix (Fin 2) (Fin 2) ℝ) i j) = (shiftRep ℓ b).1 i j :=
    FixedDetMatrices.toGLReal_apply _ _ i j
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, hM 0 0, hM 0 1, hM 1 0, hM 1 1]
  simp [shiftRep]

theorem cyclicIsogenyPolynomial_prime_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (f : ℍ → ℂ) (τ : ℍ) :
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    cyclicIsogenyPolynomial ℓ f τ =
      (X - C (f (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ))) *
        ∏ b : Fin ℓ,
          (X - C (f (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ))) := by
  classical
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [cyclicIsogenyPolynomial_def, primitiveReps_prime_eq hℓ, Finset.prod_insert,
    Finset.prod_image (fun b₁ _ b₂ _ h ↦ shiftRep_injective ℓ h)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro b hb
  exact scaleRep_ne_shiftRep hℓ b hb.symm

end PrimeReps

/-! ### Section 2: Rescaling of Laurent Series and Width-`ℓ` Expansions of `j(A τ)` -/

section LaurentRescaling

/-- Rescaling a Laurent series by a unit `c : Rˣ`: sends `∑ aₙ Xⁿ` to `∑ (cⁿ aₙ) Xⁿ`. -/
def laurentRescale {R : Type*} [CommRing R] (c : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun f :=
    { coeff := fun n ↦ ((c ^ n : Rˣ) : R) * f.coeff n
      isPWO_support' := f.isPWO_support'.mono fun n hn ↦ by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        exact fun h0 ↦ hn (by rw [h0, mul_zero]) }
  map_one' := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [HahnSeries.coeff_one, hn]
  map_mul' f g := by
    ext n
    change ((c ^ n : Rˣ) : R) * (f * g).coeff n = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq]
      have hne (x : R) (k : ℤ) : x ≠ 0 ↔ ((c ^ k : Rˣ) : R) * x ≠ 0 :=
        ⟨fun h ↦ by simpa [mul_comm] using (c ^ k).isUnit.mul_left_eq_zero.not.mpr h,
          fun h h0 ↦ h (by rw [h0, mul_zero])⟩
      exact and_congr (hne _ _) (and_congr (hne _ _) Iff.rfl)
    · have hp_add : p.1 + p.2 = n := (Finset.mem_antidiagonal.mp hp).2.2
      rw [← hp_add, _root_.zpow_add, Units.val_mul]
      dsimp only
      ring
  map_zero' := by ext n; simp
  map_add' f g := by ext n; exact mul_add _ _ _
  commutes' r := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [HahnSeries.algebraMap_apply']
    · simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply, hn]

@[simp]
theorem coeff_laurentRescale {R : Type*} [CommRing R] (c : Rˣ) (f : R⸨X⸩) (n : ℤ) :
    (laurentRescale c f).coeff n = ((c ^ n : Rˣ) : R) * f.coeff n := (rfl)

theorem orderTop_laurentRescale {R : Type*} [CommRing R] (c : Rˣ) (f : R⸨X⸩) :
    (laurentRescale c f).orderTop = f.orderTop := by
  have hzero (n : ℤ) : (laurentRescale c f).coeff n = 0 ↔ f.coeff n = 0 := by
    rw [coeff_laurentRescale, mul_comm]
    exact (c ^ n).isUnit.mul_left_eq_zero
  refine le_antisymm ?_ ?_
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    exact (hzero j).mp (HahnSeries.coeff_eq_zero_of_lt_orderTop hj)
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    exact (hzero j).mpr (HahnSeries.coeff_eq_zero_of_lt_orderTop hj)

/-- Map a Laurent series along a ring homomorphism `φ : R →+* S` via `HahnSeries.mapRingHom`. -/
theorem mapRingHom_laurentRescale {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Rˣ) (f : R⸨X⸩) :
    HahnSeries.mapRingHom φ (laurentRescale c f) =
      laurentRescale (Units.map φ.toMonoidHom c) (HahnSeries.mapRingHom φ f) := by
  ext n
  simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, coeff_laurentRescale, map_mul]
  congr 1
  change φ ((c ^ n : Rˣ) : R) = (((Units.map φ.toMonoidHom c) ^ n : Sˣ) : S)
  rw [← map_zpow, Units.coe_map]
  rfl

theorem mapRingHom_expand {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ+)
    (f : R⸨X⸩) :
    HahnSeries.mapRingHom φ (LaurentSeries.expand R d f) =
      LaurentSeries.expand S d (HahnSeries.mapRingHom φ f) := by
  ext n
  by_cases hd : (d : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    simp [LaurentSeries.coeff_expand_mul]
  · simp [LaurentSeries.coeff_expand_of_not_dvd d _ hd]

/-- The primitive `ℓ`-th root of unity `exp (2 π i / ℓ)` as a unit in `ℂˣ`. -/
def expZetaUnit (ℓ : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ℓ)) (Complex.exp_ne_zero _)

@[simp]
theorem coe_expZetaUnit (ℓ : ℕ) :
    (expZetaUnit ℓ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ℓ) := (rfl)

/-- Width-`ℓ` meromorphy and Laurent `q`-expansion of `τ ↦ j (ℓ τ)`. -/
theorem laurentQExpansion_j_scale {ℓ : ℕ} [NeZero ℓ] :
    MeromorphicAt
        (cuspFunction (ℓ : ℝ) fun τ : ℍ ↦
          j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion (ℓ : ℝ)
          (fun τ : ℍ ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ)) =
        LaurentSeries.expand ℂ (⟨ℓ * ℓ, mul_pos (NeZero.pos ℓ) (NeZero.pos ℓ)⟩ : ℕ+)
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 j) := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  let d2 : ℕ+ := ⟨ℓ * ℓ, mul_pos (NeZero.pos ℓ) (NeZero.pos ℓ)⟩
  let f : ℍ → ℂ := fun τ ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ)
  let F : ℂ → ℂ := cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)
  have hF_an : AnalyticAt ℂ F 0 := analyticAt_cuspFunction_qParam_mul_j
  have hq_rel (τ : ℍ) :
      𝕢 1 ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ : ℍ) : ℂ) =
        𝕢 (ℓ : ℝ) τ ^ (ℓ * ℓ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, coe_toGLReal_scaleRep_smul,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [hℓC]
  have hF_per : Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ * j τ) ∘ ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have hq1 : 𝕢 1 ((((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) = 𝕢 1 τ := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam]
      have harg : 2 * ↑Real.pi * Complex.I * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) / ((1 : ℝ) : ℂ) =
          2 * ↑Real.pi * Complex.I * (τ : ℂ) / ((1 : ℝ) : ℂ) + 2 * ↑Real.pi * Complex.I := by
        simp [UpperHalfPlane.coe_vadd]; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hj1 : j ((1 : ℝ) +ᵥ τ) = j τ := by
      rw [← modular_T_smul]; exact j_smul_SL2Z ModularGroup.T τ
    rw [hq1, hj1]
  have htw_eq : cuspFunction (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * ℓ) * f τ) =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ F (q ^ (ℓ * ℓ)) := by
    filter_upwards [(Function.Periodic.invQParam_tendsto hℓpos).eventually
        (Filter.preimage_mem_comap (Filter.Ioi_mem_atTop (0 : ℝ))),
      self_mem_nhdsWithin] with q hq_im hq
    rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq]
    have hq_pos : 0 < (Function.Periodic.invQParam (ℓ : ℝ) q).im := hq_im
    let τ : ℍ := ⟨Function.Periodic.invQParam (ℓ : ℝ) q, hq_pos⟩
    have hofC : UpperHalfPlane.ofComplex (Function.Periodic.invQParam (ℓ : ℝ) q) = τ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos hq_pos
    have hqτ : 𝕢 (ℓ : ℝ) (τ : ℂ) = q := Function.Periodic.qParam_right_inv hℓpos.ne' hq
    have hq1 : 𝕢 1 ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ : ℍ) : ℂ) =
        q ^ (ℓ * ℓ) := by rw [hq_rel, hqτ]
    simp only [Function.comp_apply, hofC]
    change 𝕢 (ℓ : ℝ) (τ : ℂ) ^ (ℓ * ℓ) *
        j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ) = F (q ^ (ℓ * ℓ))
    rw [← hq_rel, ← hq1]
    exact (UpperHalfPlane.eq_cuspFunction _ one_ne_zero hF_per).symm
  have hcomp_an : AnalyticAt ℂ (fun q : ℂ ↦ F (q ^ (ℓ * ℓ))) 0 :=
    hF_an.comp_of_eq (analyticAt_id.pow (ℓ * ℓ))
      (zero_pow (mul_ne_zero (NeZero.ne ℓ) (NeZero.ne ℓ)))
  have htw_an : AnalyticAt ℂ (cuspFunction (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * ℓ) * f τ)) 0 :=
    hcomp_an.congr (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      htw_eq hcomp_an.continuousAt).symm
  have hmer : MeromorphicAt (cuspFunction (ℓ : ℝ) f) 0 := by
    have h1 := TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hℓpos (ℓ * ℓ) f
    have heq : cuspFunction (ℓ : ℝ) f =ᶠ[𝓝[≠] 0]
        fun q ↦ (q ^ (ℓ * ℓ))⁻¹ *
          cuspFunction (ℓ : ℝ) (fun τ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * ℓ) * f τ) q := by
      filter_upwards [h1, self_mem_nhdsWithin] with q hq1 hq0
      rw [hq1, inv_mul_cancel_left₀ (pow_ne_zero _ hq0)]
    exact ((analyticAt_id.pow (ℓ * ℓ)).meromorphicAt.inv.mul htw_an.meromorphicAt).congr heq.symm
  refine ⟨hmer, ?_⟩
  change TauCeti.UpperHalfPlane.laurentQExpansion (ℓ : ℝ) f =
    LaurentSeries.expand ℂ d2 (TauCeti.UpperHalfPlane.laurentQExpansion 1 j)
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hℓpos htw_an,
    laurentQExpansion_j, map_mul, LaurentSeries.expand_single, LaurentSeries.expand_coe]
  have hqExp : UpperHalfPlane.qExpansion (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * ℓ) * f τ) =
      PowerSeries.expand (ℓ * ℓ) (mul_ne_zero (NeZero.ne ℓ) (NeZero.ne ℓ))
        (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)) := by
    obtain ⟨r, hr⟩ := hF_an.hasFPowerSeriesAt
    have hmulpos : 0 < ℓ * ℓ := mul_pos (NeZero.pos ℓ) (NeZero.pos ℓ)
    have hexp := ((hr.mono (lt_min hr.r_pos zero_lt_one) (min_le_left _ _)).comp_pow_ofScalars
      (min_le_right _ _) hmulpos).hasFPowerSeriesAt.eq_formalMultilinearSeries
      hcomp_an.hasFPowerSeriesAt
    have hnhds : cuspFunction (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * ℓ) * f τ) =ᶠ[𝓝 0]
        fun q : ℂ ↦ F (q ^ (ℓ * ℓ)) :=
      TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt htw_eq
        hcomp_an.continuousAt
    ext n
    have hn := congrArg (FormalMultilinearSeries.coeff · n) hexp
    simp only [FormalMultilinearSeries.coeff_ofScalars] at hn
    rw [UpperHalfPlane.qExpansion_coeff, hnhds.iteratedDeriv_eq, PowerSeries.coeff_expand,
      UpperHalfPlane.qExpansion_coeff, ← div_eq_inv_mul, ← div_eq_inv_mul, ← hn]
  rw [hqExp]
  simp [d2]

/-- Width-`ℓ` meromorphy and Laurent `q`-expansion of `τ ↦ j ((τ + b) / ℓ)`. -/
theorem laurentQExpansion_j_shift {ℓ : ℕ} [NeZero ℓ] (b : Fin ℓ) :
    MeromorphicAt
        (cuspFunction (ℓ : ℝ) fun τ : ℍ ↦
          j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion (ℓ : ℝ)
          (fun τ : ℍ ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ)) =
        laurentRescale (expZetaUnit ℓ ^ (b : ℕ))
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 j) := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  let c : ℂˣ := expZetaUnit ℓ ^ (b : ℕ)
  let f : ℍ → ℂ := fun τ ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ)
  let F : ℂ → ℂ := cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)
  have hF_an : AnalyticAt ℂ F 0 := analyticAt_cuspFunction_qParam_mul_j
  have hq_rel (τ : ℍ) :
      𝕢 1 ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ : ℍ) : ℂ) =
        (c : ℂ) * 𝕢 (ℓ : ℝ) τ := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, coe_toGLReal_shiftRep_smul]
    simp only [c, Units.val_pow_eq_pow_val, coe_expZetaUnit, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1; push_cast; field_simp [hℓC]; ring
  have hF_per : Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ * j τ) ∘ ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have hq1 : 𝕢 1 ((((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) = 𝕢 1 τ := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam]
      have harg : 2 * ↑Real.pi * Complex.I * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) / ((1 : ℝ) : ℂ) =
          2 * ↑Real.pi * Complex.I * (τ : ℂ) / ((1 : ℝ) : ℂ) + 2 * ↑Real.pi * Complex.I := by
        simp [UpperHalfPlane.coe_vadd]; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hj1 : j ((1 : ℝ) +ᵥ τ) = j τ := by
      rw [← modular_T_smul]; exact j_smul_SL2Z ModularGroup.T τ
    rw [hq1, hj1]
  have htw_eq : cuspFunction (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ 1 * f τ) =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ (c : ℂ)⁻¹ * F ((c : ℂ) * q) := by
    filter_upwards [(Function.Periodic.invQParam_tendsto hℓpos).eventually
        (Filter.preimage_mem_comap (Filter.Ioi_mem_atTop (0 : ℝ))),
      self_mem_nhdsWithin] with q hq_im hq
    rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq]
    have hq_pos : 0 < (Function.Periodic.invQParam (ℓ : ℝ) q).im := hq_im
    let τ : ℍ := ⟨Function.Periodic.invQParam (ℓ : ℝ) q, hq_pos⟩
    have hofC : UpperHalfPlane.ofComplex (Function.Periodic.invQParam (ℓ : ℝ) q) = τ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos hq_pos
    have hqτ : 𝕢 (ℓ : ℝ) (τ : ℂ) = q := Function.Periodic.qParam_right_inv hℓpos.ne' hq
    have hq1 : 𝕢 1 ((FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ : ℍ) : ℂ) =
        (c : ℂ) * q := by rw [hq_rel, hqτ]
    simp only [Function.comp_apply, hofC]
    change 𝕢 (ℓ : ℝ) (τ : ℂ) ^ 1 *
        j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ) =
      (c : ℂ)⁻¹ * F ((c : ℂ) * q)
    dsimp only [F]
    rw [pow_one, ← hq1, UpperHalfPlane.eq_cuspFunction _ one_ne_zero hF_per, hq_rel]
    have hc0 : (c : ℂ) ≠ 0 := c.ne_zero
    field_simp [hc0]
  have hcomp_an : AnalyticAt ℂ (fun q : ℂ ↦ (c : ℂ)⁻¹ * F ((c : ℂ) * q)) 0 :=
    analyticAt_const.mul (hF_an.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _))
  have htw_an : AnalyticAt ℂ (cuspFunction (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ 1 * f τ)) 0 :=
    hcomp_an.congr (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      htw_eq hcomp_an.continuousAt).symm
  have hmer : MeromorphicAt (cuspFunction (ℓ : ℝ) f) 0 := by
    have h1 := TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hℓpos 1 f
    have heq : cuspFunction (ℓ : ℝ) f =ᶠ[𝓝[≠] 0]
        fun q ↦ (q ^ 1)⁻¹ * cuspFunction (ℓ : ℝ) (fun τ ↦ 𝕢 (ℓ : ℝ) τ ^ 1 * f τ) q := by
      filter_upwards [h1, self_mem_nhdsWithin] with q hq1 hq0
      rw [hq1, inv_mul_cancel_left₀ (pow_ne_zero 1 hq0)]
    exact ((analyticAt_id.pow 1).meromorphicAt.inv.mul htw_an.meromorphicAt).congr heq.symm
  refine ⟨hmer, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hℓpos htw_an,
    laurentQExpansion_j]
  have hnhds : cuspFunction (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ 1 * f τ) =ᶠ[𝓝 0]
      fun q : ℂ ↦ (c : ℂ)⁻¹ * F ((c : ℂ) * q) :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt htw_eq
      hcomp_an.continuousAt
  let u : ℂ →L[ℂ] ℂ := (c : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hFp : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ
      fun m ↦ (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff m) (u 0) := by
    simpa [u] using TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hF_an
  have hgp := TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction htw_an
  have hcomp_p : HasFPowerSeriesAt (fun q : ℂ ↦ (c : ℂ)⁻¹ * F ((c : ℂ) * q))
      ((c : ℂ)⁻¹ • ((FormalMultilinearSeries.ofScalars ℂ
        fun m ↦ (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff m)
        |>.compContinuousLinearMap u)) 0 := by
    have h1 := hFp.compContinuousLinearMap
    convert HasFPowerSeriesAt.const_smul (c := (c : ℂ)⁻¹) h1 using 1
    ext q
    simp [u, Function.comp_def, smul_eq_mul]
  have heq_p := hgp.eq_formalMultilinearSeries (hcomp_p.congr hnhds.symm)
  have hcoeff_q (m : ℕ) :
      (UpperHalfPlane.qExpansion (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ 1 * f τ)).coeff m =
        (c : ℂ)⁻¹ * (c : ℂ) ^ m *
          (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff m := by
    have hm :
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦
          (UpperHalfPlane.qExpansion (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ 1 * f τ)).coeff k) m
            (fun _ ↦ (1 : ℂ)) =
        (c : ℂ)⁻¹ • (((FormalMultilinearSeries.ofScalars ℂ fun k ↦
          (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff k)
            |>.compContinuousLinearMap u) m (fun _ ↦ (1 : ℂ))) :=
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p m (fun _ ↦ (1 : ℂ))) heq_p
    simp only [FormalMultilinearSeries.compContinuousLinearMap_apply,
      FormalMultilinearSeries.ofScalars, u, Function.comp_def, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_const, List.prod_replicate, smul_eq_mul, mul_one, one_pow] at hm
    rw [hm]; ring
  ext n
  rw [coeff_laurentRescale, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul]
  simp only [Nat.cast_one, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe]
  by_cases hn : n + 1 < 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, hcoeff_q]
    have hpow : ((c ^ n : ℂˣ) : ℂ) = (c : ℂ)⁻¹ * (c : ℂ) ^ (n + 1).natAbs := by
      have hnn : 0 ≤ n + 1 := not_lt.mp hn
      have hnat : ((n + 1).natAbs : ℤ) = n + 1 := Int.natAbs_of_nonneg hnn
      rw [← zpow_natCast, hnat, zpow_add_one₀ c.ne_zero, Units.val_zpow_eq_zpow_val]
      field_simp [c.ne_zero]
    rw [hpow]

end LaurentRescaling

/-! ### Section 3: Cyclotomic Galois Integrality, Pole Bounds, and `modularPolynomial` -/

section ModularPolynomialConstruction

/-- Integer Laurent series `J_ℤ ∈ ℤ⸨X⸩` lifting `UpperHalfPlane.laurentQExpansion 1 j`. -/
def jIntLaurentSeries : ℤ⸨X⸩ where
  coeff n := (exists_laurentQExpansion_j_coeff_eq_intCast n).choose
  isPWO_support' := (TauCeti.UpperHalfPlane.laurentQExpansion 1 j).isPWO_support'.mono fun n hn ↦ by
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    have hspec : (TauCeti.UpperHalfPlane.laurentQExpansion 1 j).coeff n =
        ((exists_laurentQExpansion_j_coeff_eq_intCast n).choose : ℂ) :=
      (exists_laurentQExpansion_j_coeff_eq_intCast n).choose_spec
    exact hn (Int.cast_injective ((h0.symm.trans hspec).symm.trans Int.cast_zero.symm))

theorem mapRingHom_jIntLaurentSeries :
    HahnSeries.mapRingHom (Int.castRingHom ℂ) jIntLaurentSeries =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 j := by
  ext n
  rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]
  exact (exists_laurentQExpansion_j_coeff_eq_intCast n).choose_spec.symm

@[simp]
theorem orderTop_jIntLaurentSeries : jIntLaurentSeries.orderTop = (-1 : ℤ) := by
  have h := congrArg HahnSeries.orderTop mapRingHom_jIntLaurentSeries
  rw [orderTop_laurentQExpansion_j] at h
  have hmap : (HahnSeries.mapRingHom (Int.castRingHom ℂ) jIntLaurentSeries).orderTop =
      jIntLaurentSeries.orderTop := by
    have hzero (n : ℤ) :
        (HahnSeries.mapRingHom (Int.castRingHom ℂ) jIntLaurentSeries).coeff n = 0 ↔
          jIntLaurentSeries.coeff n = 0 := by
      simp [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, Int.cast_eq_zero]
    refine le_antisymm ?_ ?_
    · rw [HahnSeries.le_orderTop_iff_forall]
      intro j hj
      exact (hzero j).mp (HahnSeries.coeff_eq_zero_of_lt_orderTop hj)
    · rw [HahnSeries.le_orderTop_iff_forall]
      intro j hj
      exact (hzero j).mpr (HahnSeries.coeff_eq_zero_of_lt_orderTop hj)
  exact hmap.symm.trans h

@[simp]
theorem coeff_neg_one_jIntLaurentSeries : jIntLaurentSeries.coeff (-1) = 1 := by
  apply Int.cast_injective (α := ℂ)
  have h := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff (-1)) mapRingHom_jIntLaurentSeries
  simpa [laurentQExpansion_j_coeff_neg_one] using h

private theorem coeff_X_mul_eq {R : Type*} [Semiring R] (p : R[X]) (k : ℕ) :
    (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp

private theorem meromorphicAt_coeff_prod {h : ℝ} {ι : Type*} (s : Finset ι) (a : ι → ℍ → ℂ)
    (ha : ∀ i ∈ s, MeromorphicAt (cuspFunction h (a i)) 0) (k : ℕ) :
    MeromorphicAt (cuspFunction h fun τ : ℍ ↦ (∏ i ∈ s, (X - C (a i τ))).coeff k) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion h
          (fun τ : ℍ ↦ (∏ i ∈ s, (X - C (a i τ))).coeff k) =
        (∏ i ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a i)))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    by_cases hk : k = 0
    · subst hk
      refine ⟨?_, ?_⟩
      · simp
      · simp
    · have h0 : (1 : ℂ[X]).coeff k = 0 := by simp [Polynomial.coeff_one, hk]
      have h0' : (1 : (ℂ⸨X⸩)[X]).coeff k = 0 := by simp [Polynomial.coeff_one, hk]
      refine ⟨?_, ?_⟩
      · simp [h0]
      · simp [h0, h0']
  | insert i s hi ih =>
    have ha_i : MeromorphicAt (cuspFunction h (a i)) 0 := ha i (Finset.mem_insert_self i s)
    have ha_s : ∀ j ∈ s, MeromorphicAt (cuspFunction h (a j)) 0 :=
      fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hcoeff_eq (τ : ℍ) :
        (∏ j ∈ insert i s, (X - C (a j τ))).coeff k =
          (if k = 0 then 0 else (∏ j ∈ s, (X - C (a j τ))).coeff (k - 1)) -
            a i τ * (∏ j ∈ s, (X - C (a j τ))).coeff k := by
      rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, coeff_X_mul_eq,
        Polynomial.coeff_C_mul]
    have hcoeff_L :
        (∏ j ∈ insert i s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a j)))).coeff k =
          (if k = 0 then 0
            else (∏ j ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a j)))).coeff
              (k - 1)) -
            TauCeti.UpperHalfPlane.laurentQExpansion h (a i) *
              (∏ j ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a j)))).coeff k := by
      rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, coeff_X_mul_eq,
        Polynomial.coeff_C_mul]
    simp_rw [hcoeff_eq]
    rw [hcoeff_L]
    obtain ⟨hm_k, hl_k⟩ := ih ha_s k
    have hprod_m : MeromorphicAt (cuspFunction h fun τ ↦
        a i τ * (∏ j ∈ s, (X - C (a j τ))).coeff k) 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul ha_i hm_k
    have hprod_l : TauCeti.UpperHalfPlane.laurentQExpansion h
        (fun τ ↦ a i τ * (∏ j ∈ s, (X - C (a j τ))).coeff k) =
        TauCeti.UpperHalfPlane.laurentQExpansion h (a i) *
          (∏ j ∈ s, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion h (a j)))).coeff k := by
      exact (TauCeti.UpperHalfPlane.laurentQExpansion_mul ha_i hm_k).trans (by rw [hl_k])
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte]
      have hm0 : MeromorphicAt (cuspFunction h fun _ : ℍ ↦ (0 : ℂ)) 0 :=
        TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 0
      refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hm0 hprod_m, ?_⟩
      refine (TauCeti.UpperHalfPlane.laurentQExpansion_sub hm0 hprod_m).trans ?_
      rw [show (fun _ : ℍ ↦ (0 : ℂ)) = 0 from rfl, TauCeti.UpperHalfPlane.laurentQExpansion_zero,
        hprod_l]
    · simp only [hk, ↓reduceIte]
      obtain ⟨hm_prev, hl_prev⟩ := ih ha_s (k - 1)
      refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hm_prev hprod_m, ?_⟩
      exact (TauCeti.UpperHalfPlane.laurentQExpansion_sub hm_prev hprod_m).trans
        (by rw [hl_prev, hprod_l])

/-- Order lower bound for any product of `X - C (r i)` coefficients in `(R⸨X⸩)[X]`. -/
private theorem orderTop_coeff_prod_ge {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} (s : Finset ι) (r : ι → R⸨X⸩) (d : ι → ℤ)
    (hd : ∀ i ∈ s, ((d i : ℤ) : WithTop ℤ) ≤ (r i).orderTop) (k : ℕ) :
    ∀ t : ℤ, (∀ u ⊆ s, u.card = s.card - k → t ≤ ∑ i ∈ u, d i) →
      (t : WithTop ℤ) ≤ ((∏ i ∈ s, (X - C (r i))).coeff k).orderTop := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    intro t ht
    simp only [Finset.prod_empty]
    by_cases hk : k = 0
    · subst hk
      have ht0 : t ≤ 0 := by simpa using ht ∅ (Finset.Subset.refl _) rfl
      simp only [Polynomial.coeff_one, ↓reduceIte, HahnSeries.orderTop_one]
      exact WithTop.coe_le_coe.mpr ht0
    · simp only [Polynomial.coeff_one, hk, ↓reduceIte, HahnSeries.orderTop_zero]
      exact le_top
  | insert a s ha ih =>
    intro t ht
    rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, coeff_X_mul_eq,
      Polynomial.coeff_C_mul]
    have hd_a : ((d a : ℤ) : WithTop ℤ) ≤ (r a).orderTop := hd a (Finset.mem_insert_self a s)
    have hd_s : ∀ i ∈ s, ((d i : ℤ) : WithTop ℤ) ≤ (r i).orderTop :=
      fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have hright : (t : WithTop ℤ) ≤ (r a * (∏ i ∈ s, (X - C (r i))).coeff k).orderTop := by
      by_cases hks : s.card < k
      · have hzero : (∏ i ∈ s, (X - C (r i))).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [natDegree_finsetProd_X_sub_C_eq_card]; exact hks)
        rw [hzero, mul_zero, HahnSeries.orderTop_zero]; exact le_top
      · have hle : ((t - d a : ℤ) : WithTop ℤ) ≤ ((∏ i ∈ s, (X - C (r i))).coeff k).orderTop := by
          refine ih hd_s k (t - d a) fun u hu hcard ↦ ?_
          have hmem : a ∉ u := fun h ↦ ha (hu h)
          have hcard' : (insert a u).card = (insert a s).card - k := by
            rw [Finset.card_insert_of_notMem hmem, Finset.card_insert_of_notMem ha]
            omega
          have hsum := ht (insert a u) (Finset.insert_subset_insert a hu) hcard'
          rw [Finset.sum_insert hmem] at hsum
          omega
        have hsum_eq : (t : WithTop ℤ) = ((d a : ℤ) : WithTop ℤ) + ((t - d a : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add, add_sub_cancel]
        rw [hsum_eq]
        exact (add_le_add hd_a hle).trans HahnSeries.orderTop_add_le_mul
    refine le_trans ?_ (HahnSeries.min_orderTop_le_orderTop_sub)
    rw [le_min_iff]
    refine ⟨?_, hright⟩
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, HahnSeries.orderTop_zero]; exact le_top
    · simp only [hk, ↓reduceIte]
      refine ih hd_s (k - 1) t fun u hu hcard ↦ ?_
      have hcard' : u.card = (insert a s).card - k := by
        rw [Finset.card_insert_of_notMem ha]; omega
      exact ht u (hu.trans (Finset.subset_insert a s)) hcard'

/-- Product of `ζ^{-b}` over `b : Fin ℓ` for prime `ℓ` times `(-1)^(ℓ+1)` equals `1`. -/
private theorem neg_one_pow_mul_prod_inv_zeta {K : Type*} [Field K] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    (-1 : K) ^ (ℓ + 1) * ∏ b : Fin ℓ, (ζ ^ (b : ℕ))⁻¹ = 1 := by
  have hprod : ∏ b : Fin ℓ, ζ ^ (b : ℕ) = ζ ^ (∑ b : Fin ℓ, (b : ℕ)) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  have hsum : ∑ b : Fin ℓ, (b : ℕ) = ℓ * (ℓ - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ n), Finset.sum_range_id]
  rw [Finset.prod_inv_distrib, hprod, hsum]
  rcases hℓ.eq_two_or_odd' with rfl | hodd
  · have hζ2 : ζ = -1 := by
      have hsq : ζ ^ 2 = 1 := hζ.pow_eq_one
      have hne : ζ ≠ 1 := fun h1 ↦ by
        have := hζ.eq_orderOf; rw [h1, orderOf_one] at this; omega
      exact (sq_eq_one_iff.mp hsq).resolve_left hne
    rw [hζ2]; norm_num
  · obtain ⟨m, hm⟩ := hodd
    have hdiv : ℓ * (ℓ - 1) / 2 = ℓ * m := by
      rw [show ℓ - 1 = 2 * m by omega, show ℓ * (2 * m) = 2 * (ℓ * m) by ring,
        Nat.mul_div_right _ two_pos]
    have heven : Even (ℓ + 1) := ⟨m + 1, by omega⟩
    rw [hdiv, pow_mul, hζ.pow_eq_one, one_pow, inv_one, mul_one, heven.neg_one_pow]

/-- **Existence and structure of the classical modular polynomial `Φ_ℓ(X, Y) ∈ ℤ[X][Y]`** for any
rational prime `ℓ`. -/
theorem exists_modularPolynomial_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ∃ Φ : (ℤ[X])[X],
      Φ.Monic ∧
      Φ.natDegree = ℓ + 1 ∧
      (Φ.coeff 0).Monic ∧
      (Φ.coeff 0).natDegree = ℓ + 1 ∧
      (∀ k, 1 ≤ k → k ≤ ℓ → (Φ.coeff k).natDegree ≤ ℓ) ∧
      ∀ τ : ℍ, Φ.map (Polynomial.aeval (j τ)).toRingHom = cyclicIsogenyPolynomial ℓ j τ := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ.pos
  -- Step 1: Cyclotomic embedding `CycloField ℓ →ₐ[ℚ] ℂ` sending `ζ` to `exp (2 π i / ℓ)`.
  let K := CycloField ℓ
  let ζK : K := IsCyclotomicExtension.zeta ℓ ℚ K
  have hζK : IsPrimitiveRoot ζK ℓ := IsCyclotomicExtension.zeta_spec ℓ ℚ K
  have hExp : IsPrimitiveRoot (expZetaUnit ℓ : ℂ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  have hirr : Irreducible (Polynomial.cyclotomic ℓ ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hℓ.pos
  have hlift_hy :
      Polynomial.aeval (expZetaUnit ℓ : ℂ) (minpoly ℚ (hζK.powerBasis ℚ).gen) = 0 := by
    rw [hζK.powerBasis_gen ℚ, ← hζK.minpoly_eq_cyclotomic_of_irreducible hirr,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hExp.isRoot_cyclotomic hℓ.pos
  let ιK : K →ₐ[ℚ] ℂ := (hζK.powerBasis ℚ).lift (expZetaUnit ℓ : ℂ) hlift_hy
  have hιK_ζ : ιK ζK = (expZetaUnit ℓ : ℂ) := by
    dsimp only [ιK]
    simpa [hζK.powerBasis_gen ℚ] using (hζK.powerBasis ℚ).lift_gen (expZetaUnit ℓ : ℂ) hlift_hy
  let ζO : 𝓞 K := ⟨ζK, hζK.isIntegral hℓ.pos⟩
  have hζO_u : IsUnit ζO := isUnit_iff_exists_inv.mpr ⟨ζO ^ (ℓ - 1), by
    apply Subtype.ext
    change ζK * ζK ^ (ℓ - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel hℓ.pos, hζK.pow_eq_one]⟩
  let uO : (𝓞 K)ˣ := hζO_u.unit
  let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom uO
  have huK_val : (uK : K) = ζK := rfl
  have hιK_uK : Units.map ιK.toRingHom.toMonoidHom uK = expZetaUnit ℓ := Units.ext hιK_ζ
  -- Step 2: Formal polynomial `P_O ∈ ((𝓞 K)⸨X⸩)[X]` and its image `P_K ∈ (K⸨X⸩)[X]`.
  let d2 : ℕ+ := ⟨ℓ * ℓ, mul_pos hℓ.pos hℓ.pos⟩
  let JO : (𝓞 K)⸨X⸩ := HahnSeries.mapRingHom (Int.castRingHom (𝓞 K)) jIntLaurentSeries
  let JK : K⸨X⸩ := HahnSeries.mapRingHom (Int.castRingHom K) jIntLaurentSeries
  let J : ℂ⸨X⸩ := TauCeti.UpperHalfPlane.laurentQExpansion 1 j
  let PO : ((𝓞 K)⸨X⸩)[X] :=
    (X - C (LaurentSeries.expand (𝓞 K) d2 JO)) *
      ∏ b : Fin ℓ, (X - C (laurentRescale (uO ^ (b : ℕ)) JO))
  let PK : (K⸨X⸩)[X] :=
    (X - C (LaurentSeries.expand K d2 JK)) *
      ∏ b : Fin ℓ, (X - C (laurentRescale (uK ^ (b : ℕ)) JK))
  let PC : (ℂ⸨X⸩)[X] :=
    (X - C (LaurentSeries.expand ℂ d2 J)) *
      ∏ b : Fin ℓ, (X - C (laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J))
  have hPO_to_PK : PO.map (HahnSeries.mapRingHom (algebraMap (𝓞 K) K)) = PK := by
    have hJK : HahnSeries.mapRingHom (algebraMap (𝓞 K) K) JO = JK := by
      ext n; simp [JO, JK]
    simp only [PO, PK, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, mapRingHom_expand, mapRingHom_laurentRescale, hJK, map_pow]
    rfl
  have hPK_to_PC : PK.map (HahnSeries.mapRingHom ιK.toRingHom) = PC := by
    have hJC : HahnSeries.mapRingHom ιK.toRingHom JK = J := by
      dsimp only [J]
      rw [← mapRingHom_jIntLaurentSeries]
      ext n; simp [JK]
    simp only [PK, PC, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, mapRingHom_expand, mapRingHom_laurentRescale, hJC, map_pow, hιK_uK]
  -- Step 3: Galois invariance of `PK` under `Gal(K/ℚ)` ⇒ all coeffs of `PC.coeff k` lie in `ℤ`.
  have hPK_gal (σ : K ≃ₐ[ℚ] K) : PK.map (HahnSeries.mapRingHom σ.toRingHom) = PK := by
    have hζ_pow : ∃ a : (ZMod ℓ)ˣ, σ ζK = ζK ^ a.val.val := by
      have hroot : IsPrimitiveRoot (σ ζK) ℓ := hζK.map_of_injective σ.injective
      obtain ⟨m, hm_lt, hm_eq⟩ := hζK.eq_pow_of_pow_eq_one hroot.pow_eq_one
      have hm_cop : Nat.Coprime m ℓ :=
        (hζK.pow_iff_coprime hℓ.pos m).mp (hm_eq ▸ hroot)
      refine ⟨ZMod.unitOfCoprime m hm_cop, ?_⟩
      simpa [ZMod.val_natCast_of_lt hm_lt] using hm_eq.symm
    obtain ⟨a, ha⟩ := hζ_pow
    have hσ_uK : Units.map σ.toRingHom.toMonoidHom uK = uK ^ a.val.val := Units.ext ha
    have hσ_JK : HahnSeries.mapRingHom σ.toRingHom JK = JK := by
      ext n; simp [JK]
    simp only [PK, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, mapRingHom_expand, mapRingHom_laurentRescale, hσ_JK, map_pow, hσ_uK]
    congr 1
    let e : Fin ℓ ≃ Fin ℓ :=
      { toFun := fun b ↦ ⟨(a.val.val * b.1) % ℓ, Nat.mod_lt _ hℓ.pos⟩
        invFun := fun b ↦ ⟨((a⁻¹ : (ZMod ℓ)ˣ).val.val * b.1) % ℓ, Nat.mod_lt _ hℓ.pos⟩
        left_inv := fun b ↦ Fin.ext <| by
          have hz : (((a⁻¹ : (ZMod ℓ)ˣ).val.val * ((a.val.val * b.1) % ℓ) % ℓ : ℕ) : ZMod ℓ) =
              (b.1 : ZMod ℓ) := by
            push_cast [ZMod.natCast_mod]
            simp only [ZMod.natCast_zmod_val]
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hℓ.pos), ZMod.val_natCast_of_lt b.isLt] at hval
          exact hval
        right_inv := fun b ↦ Fin.ext <| by
          have hz : ((a.val.val * (((a⁻¹ : (ZMod ℓ)ˣ).val.val * b.1) % ℓ) % ℓ : ℕ) : ZMod ℓ) =
              (b.1 : ZMod ℓ) := by
            push_cast [ZMod.natCast_mod]
            simp only [ZMod.natCast_zmod_val]
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hℓ.pos), ZMod.val_natCast_of_lt b.isLt] at hval
          exact hval }
    refine Fintype.prod_equiv e _ _ fun b ↦ ?_
    congr 2
    have hu_eq : (uK ^ a.val.val) ^ (b : ℕ) = uK ^ (e b : ℕ) := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, huK_val, ← pow_mul]
      change ζK ^ (a.val.val * b.1) = ζK ^ ((a.val.val * b.1) % ℓ)
      conv_lhs => rw [← Nat.div_add_mod (a.val.val * b.1) ℓ]
      rw [pow_add, pow_mul, hζK.pow_eq_one, one_pow, one_mul]
    rw [hu_eq]
  have hcoeff_int (k : ℕ) (n : ℤ) : ∃ m : ℤ, (PC.coeff k).coeff n = (m : ℂ) := by
    have hK_mem :
        (PK.coeff k).coeff n ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) := by
      intro σ
      have h1 := congrArg (fun P : (K⸨X⸩)[X] ↦ (P.coeff k).coeff n) (hPK_gal σ.1)
      simpa [Polynomial.coeff_map, HahnSeries.mapRingHom_apply, HahnSeries.map_coeff,
        Subgroup.smul_def, AlgEquiv.smul_def] using h1
    have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {ℓ} ℚ K
    rw [IsGalois.fixedField_top] at hK_mem
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hK_mem
    have hO : IsIntegral ℤ q := by
      have h1 := congrArg (fun P : (K⸨X⸩)[X] ↦ (P.coeff k).coeff n) hPO_to_PK
      simp only [Polynomial.coeff_map, HahnSeries.mapRingHom_apply, HahnSeries.map_coeff] at h1
      have hq_int : IsIntegral ℤ (algebraMap ℚ K q) := by
        rw [hq, ← h1]; exact NumberField.RingOfIntegers.isIntegral_coe _
      exact isIntegral_algebraMap_iff.mp hq_int
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hO
    refine ⟨m, ?_⟩
    have h2 := congrArg (fun P : (ℂ⸨X⸩)[X] ↦ (P.coeff k).coeff n) hPK_to_PC
    simp only [Polynomial.coeff_map, HahnSeries.mapRingHom_apply, HahnSeries.map_coeff] at h2
    rw [← h2, ← hq, ← hm]
    simp
  -- Step 4: Width-`ℓ` Laurent expansion of `c_k τ := (cyclicIsogenyPolynomial ℓ j τ).coeff k`.
  let c : ℕ → ℍ → ℂ := fun k τ ↦ (cyclicIsogenyPolynomial ℓ j τ).coeff k
  have hc_mer_and_eq (k : ℕ) :
      MeromorphicAt (cuspFunction (ℓ : ℝ) (c k)) 0 ∧
        TauCeti.UpperHalfPlane.laurentQExpansion (ℓ : ℝ) (c k) = PC.coeff k := by
    let idx : Finset (Option (Fin ℓ)) := Finset.univ
    let a : Option (Fin ℓ) → ℍ → ℂ :=
      Option.elim' (fun τ ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (scaleRep ℓ) • τ))
        (fun b τ ↦ j (FixedDetMatrices.toGLReal (NeZero.ne (ℓ : ℤ)) (shiftRep ℓ b) • τ))
    have hc_eq (τ : ℍ) : c k τ = (∏ i ∈ idx, (X - C (a i τ))).coeff k := by
      dsimp only [c, idx]
      rw [cyclicIsogenyPolynomial_prime_eq hℓ, Fintype.prod_option]
      rfl
    have hPC_eq :
        PC = ∏ i ∈ idx, (X - C (TauCeti.UpperHalfPlane.laurentQExpansion (ℓ : ℝ) (a i))) := by
      dsimp only [idx, PC]
      rw [Fintype.prod_option]
      congr 1
      · congr 2; exact laurentQExpansion_j_scale.2.symm
      · refine Finset.prod_congr rfl fun b _ ↦ ?_
        congr 2; exact (laurentQExpansion_j_shift b).2.symm
    have ha_mer : ∀ i ∈ idx, MeromorphicAt (cuspFunction (ℓ : ℝ) (a i)) 0 := by
      rintro (none | b) _
      · exact laurentQExpansion_j_scale.1
      · exact (laurentQExpansion_j_shift b).1
    have h := meromorphicAt_coeff_prod idx a ha_mer k
    simpa only [← hc_eq, ← hPC_eq] using h
  -- Step 5: Exact order bounds on `PC.coeff k` and leading term at `k = 0`.
  have hPC_ord (k : ℕ) :
      ((-(ℓ * (ℓ + 1) : ℕ) : ℤ) : WithTop ℤ) ≤ (PC.coeff k).orderTop := by
    let r : Option (Fin ℓ) → ℂ⸨X⸩ :=
      Option.elim' (LaurentSeries.expand ℂ d2 J)
        (fun b ↦ laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J)
    let d : Option (Fin ℓ) → ℤ := Option.elim' (-((ℓ * ℓ : ℕ) : ℤ)) (fun _ ↦ -1)
    have hPC' : PC = ∏ i ∈ (Finset.univ : Finset (Option (Fin ℓ))), (X - C (r i)) := by
      rw [Fintype.prod_option]; rfl
    rw [hPC']
    refine orderTop_coeff_prod_ge Finset.univ r d (fun i _ ↦ ?_) k
      (-(ℓ * (ℓ + 1) : ℕ)) fun u hu _ ↦ ?_
    · rcases i with _ | b
      · simp only [r, d, Option.elim'_none, LaurentSeries.orderTop_expand, J,
          orderTop_laurentQExpansion_j]
        rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl,
          ← WithTop.coe_nsmul, WithTop.coe_le_coe]
        simp [d2]
      · simp [r, d, J, orderTop_laurentRescale, orderTop_laurentQExpansion_j]
    · have hsum_ge : ∑ i ∈ (Finset.univ : Finset (Option (Fin ℓ))), d i ≤ ∑ i ∈ u, d i :=
        Finset.sum_le_sum_of_subset_of_nonpos hu fun i _ _ ↦ by
          rcases i with _ | b
          · change -((ℓ * ℓ : ℕ) : ℤ) ≤ 0; exact neg_nonpos.mpr (Nat.cast_nonneg _)
          · simp [d]
      have htot :
          ∑ i ∈ (Finset.univ : Finset (Option (Fin ℓ))), d i = -((ℓ * (ℓ + 1) : ℕ) : ℤ) := by
        rw [Fintype.sum_option]
        simp only [d, Option.elim'_none, Option.elim'_some, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_neg, nsmul_eq_mul, mul_one]
        push_cast; ring
      omega
  have hPC_ord_pos {k : ℕ} (hk1 : 1 ≤ k) :
      ((-(ℓ * ℓ + (ℓ - 1) : ℕ) : ℤ) : WithTop ℤ) ≤ (PC.coeff k).orderTop := by
    let r : Option (Fin ℓ) → ℂ⸨X⸩ :=
      Option.elim' (LaurentSeries.expand ℂ d2 J)
        (fun b ↦ laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J)
    let d : Option (Fin ℓ) → ℤ := Option.elim' (-((ℓ * ℓ : ℕ) : ℤ)) (fun _ ↦ -1)
    have hPC' : PC = ∏ i ∈ (Finset.univ : Finset (Option (Fin ℓ))), (X - C (r i)) := by
      rw [Fintype.prod_option]; rfl
    rw [hPC']
    refine orderTop_coeff_prod_ge Finset.univ r d (fun i _ ↦ ?_) k
      (-(ℓ * ℓ + (ℓ - 1) : ℕ)) fun u hu hcard ↦ ?_
    · rcases i with _ | b
      · simp only [r, d, Option.elim'_none, LaurentSeries.orderTop_expand, J,
          orderTop_laurentQExpansion_j]
        rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl,
          ← WithTop.coe_nsmul, WithTop.coe_le_coe]
        simp [d2]
      · simp [r, d, J, orderTop_laurentRescale, orderTop_laurentQExpansion_j]
    · have hcard_univ : (Finset.univ : Finset (Option (Fin ℓ))).card = ℓ + 1 := by
        simp [Fintype.card_option]
      have hcard_le : u.card ≤ ℓ := by rw [hcard, hcard_univ]; omega
      by_cases hnone : (none : Option (Fin ℓ)) ∈ u
      · have hsum : ∑ i ∈ u, d i = -((ℓ * ℓ : ℕ) : ℤ) - ((u.erase none).card : ℤ) := by
          rw [← Finset.add_sum_erase u d hnone]
          have hrest : ∑ i ∈ u.erase none, d i = -((u.erase none).card : ℤ) := by
            have hconst : ∀ i ∈ u.erase none, d i = -1 := by
              intro i hi
              rcases i with _ | b
              · exact absurd rfl (Finset.mem_erase.mp hi).1
              · rfl
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one]
          rw [hrest]; simp [d, sub_eq_add_neg]
        have herase : (u.erase none).card ≤ ℓ - 1 := by
          rw [Finset.card_erase_of_mem hnone]; omega
        rw [hsum]; have := hℓ.pos; omega
      · have hconst : ∀ i ∈ u, d i = -1 := by
          intro i hi; rcases i with _ | b
          · exact absurd hi hnone
          · rfl
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one]
        have hsq : ℓ ≤ ℓ * ℓ := Nat.le_mul_self ℓ
        omega
  have hPC_coeff0 : (PC.coeff 0).coeff (-(ℓ * (ℓ + 1) : ℕ)) = 1 := by
    have hcoeff0 : PC.coeff 0 =
        (-1 : ℂ⸨X⸩) ^ (ℓ + 1) * (LaurentSeries.expand ℂ d2 J *
          ∏ b : Fin ℓ, laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J) := by
      have h0 : ∀ (s : Finset (Option (Fin ℓ))) (r : Option (Fin ℓ) → ℂ⸨X⸩),
          (∏ i ∈ s, (X - C (r i))).coeff 0 = (-1 : ℂ⸨X⸩) ^ s.card * ∏ i ∈ s, r i := by
        intro s r
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha,
            Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, zero_sub, ← Polynomial.coeff_zero_eq_eval_zero,
            ih, pow_succ]; ring
      let r : Option (Fin ℓ) → ℂ⸨X⸩ :=
        Option.elim' (LaurentSeries.expand ℂ d2 J)
          (fun b ↦ laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J)
      have hPC' : PC = ∏ i ∈ (Finset.univ : Finset (Option (Fin ℓ))), (X - C (r i)) := by
        rw [Fintype.prod_option]; rfl
      rw [hPC', h0 Finset.univ r]
      simp [r, Fintype.card_option, Fintype.prod_option]
    rw [hcoeff0]
    have hsign : (-1 : ℂ⸨X⸩) ^ (ℓ + 1) = HahnSeries.C ((-1 : ℂ) ^ (ℓ + 1)) := by
      rw [← map_one HahnSeries.C, ← map_neg, ← map_pow]
    rw [hsign, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    have hJ_ord (b : Fin ℓ) :
        (laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J).orderTop = (-1 : ℤ) := by
      dsimp only [J]
      rw [orderTop_laurentRescale, orderTop_laurentQExpansion_j]; rfl
    have hprod_lead : ∀ (s : Finset (Fin ℓ)),
        ((-s.card : ℤ) : WithTop ℤ) ≤
            (∏ b ∈ s, laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J).orderTop ∧
          (∏ b ∈ s, laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J).coeff (-s.card : ℤ) =
            ∏ b ∈ s, ((expZetaUnit ℓ : ℂ) ^ (b : ℕ))⁻¹ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        set f := laurentRescale (expZetaUnit ℓ ^ (a : ℕ)) J
        set g := ∏ b ∈ s, laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J
        have hf_ord : ((-1 : ℤ) : WithTop ℤ) ≤ f.orderTop := (hJ_ord a).ge
        have hmul_ord : ((-(s.card + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (f * g).orderTop := by
          have hsum_eq : ((-(s.card + 1 : ℕ) : ℤ) : WithTop ℤ) = (-1 : ℤ) + (-s.card : ℤ) := by
            rw [← WithTop.coe_add]; congr 1; omega
          rw [hsum_eq]
          exact (add_le_add hf_ord ih.1).trans HahnSeries.orderTop_add_le_mul
        refine ⟨hmul_ord, ?_⟩
        rw [HahnSeries.coeff_mul]
        have hsingle : ∀ p ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support
            (-(s.card + 1 : ℕ) : ℤ), p = (-1, -(s.card : ℤ)) := by
          intro p hp
          obtain ⟨hp1, hp2, hp_add⟩ := Finset.mem_antidiagonal.mp hp
          have h1 : (-1 : ℤ) ≤ p.1 :=
            WithTop.coe_le_coe.mp (hf_ord.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hp1))
          have h2 : (-s.card : ℤ) ≤ p.2 :=
            WithTop.coe_le_coe.mp (ih.1.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hp2))
          exact Prod.ext (by omega) (by omega)
        have hf1 : f.coeff (-1) = ((expZetaUnit ℓ : ℂ) ^ (a : ℕ))⁻¹ := by
          simp [f, coeff_laurentRescale, J, laurentQExpansion_j_coeff_neg_one]
        by_cases hmem : ((-1 : ℤ), -(s.card : ℤ)) ∈
            Finset.antidiagonal f.isPWO_support g.isPWO_support (-(s.card + 1 : ℕ) : ℤ)
        · rw [Finset.sum_eq_single ((-1 : ℤ), -(s.card : ℤ))
            (fun p hp hne ↦ absurd (hsingle p hp) hne) (fun h ↦ absurd hmem h), hf1, ih.2]
        · exfalso
          apply hmem
          rw [Finset.mem_antidiagonal]
          refine ⟨?_, ?_, by omega⟩
          · rw [HahnSeries.mem_support, hf1]
            exact inv_ne_zero (pow_ne_zero _ (expZetaUnit ℓ).ne_zero)
          · rw [HahnSeries.mem_support, ih.2]
            exact Finset.prod_ne_zero_iff.mpr fun b _ ↦
              inv_ne_zero (pow_ne_zero _ (expZetaUnit ℓ).ne_zero)
    obtain ⟨hP_ord, hP_lead⟩ := hprod_lead Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hP_ord hP_lead
    set f0 := LaurentSeries.expand ℂ d2 J
    set g0 := ∏ b : Fin ℓ, laurentRescale (expZetaUnit ℓ ^ (b : ℕ)) J
    have hf0_ord : ((-((ℓ * ℓ : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ f0.orderTop := by
      dsimp only [f0, J]
      rw [LaurentSeries.orderTop_expand, orderTop_laurentQExpansion_j,
        show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl,
        ← WithTop.coe_nsmul, WithTop.coe_le_coe]
      simp [d2]
    have hf0_lead : f0.coeff (-((ℓ * ℓ : ℕ) : ℤ)) = 1 := by
      have hmul : -((ℓ * ℓ : ℕ) : ℤ) = (d2 : ℤ) * (-1) := by simp [d2]
      rw [hmul, LaurentSeries.coeff_expand_mul]
      exact laurentQExpansion_j_coeff_neg_one
    have hfg : (f0 * g0).coeff (-(ℓ * (ℓ + 1) : ℕ) : ℤ) =
        ∏ b : Fin ℓ, ((expZetaUnit ℓ : ℂ) ^ (b : ℕ))⁻¹ := by
      rw [HahnSeries.coeff_mul]
      have hsingle : ∀ p ∈ Finset.antidiagonal f0.isPWO_support g0.isPWO_support
          (-(ℓ * (ℓ + 1) : ℕ) : ℤ), p = (-((ℓ * ℓ : ℕ) : ℤ), -(ℓ : ℤ)) := by
        intro p hp
        obtain ⟨hp1, hp2, hp_add⟩ := Finset.mem_antidiagonal.mp hp
        have h1 : -((ℓ * ℓ : ℕ) : ℤ) ≤ p.1 :=
          WithTop.coe_le_coe.mp (hf0_ord.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hp1))
        have h2 : -(ℓ : ℤ) ≤ p.2 :=
          WithTop.coe_le_coe.mp (hP_ord.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hp2))
        have hsum_eq : -((ℓ * ℓ : ℕ) : ℤ) + -(ℓ : ℤ) = -(ℓ * (ℓ + 1) : ℕ) := by push_cast; ring
        exact Prod.ext (by omega) (by omega)
      have hmem : (-((ℓ * ℓ : ℕ) : ℤ), -(ℓ : ℤ)) ∈
          Finset.antidiagonal f0.isPWO_support g0.isPWO_support (-(ℓ * (ℓ + 1) : ℕ) : ℤ) := by
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by push_cast; ring⟩
        · rw [HahnSeries.mem_support, hf0_lead]; exact one_ne_zero
        · rw [HahnSeries.mem_support, hP_lead]
          exact Finset.prod_ne_zero_iff.mpr fun b _ ↦
            inv_ne_zero (pow_ne_zero _ (expZetaUnit ℓ).ne_zero)
      rw [Finset.sum_eq_single (-((ℓ * ℓ : ℕ) : ℤ), -(ℓ : ℤ))
        (fun p hp hne ↦ absurd (hsingle p hp) hne) (fun h ↦ absurd hmem h), hf0_lead, one_mul,
        hP_lead]
    rw [hfg]
    exact neg_one_pow_mul_prod_inv_zeta hℓ hExp
  -- Step 6: Pass from width `ℓ` to width `1` via `analyticAt_cuspFunction_zero` +
  -- `laurentQExpansion_pnat_mul`, then apply `exists_natDegree_le_and_aeval_j_eq`.
  let dℓ : ℕ+ := ⟨ℓ, hℓ.pos⟩
  have hc_inv (k : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : c k (γ • τ) = c k τ :=
    congrArg (fun P : ℂ[X] ↦ P.coeff k) (cyclicIsogenyPolynomial_smul j_smul_SL2Z γ τ)
  have hc_holo (k : ℕ) : MDiff (c k) :=
    mdifferentiable_coeff_cyclicIsogenyPolynomial j_mdifferentiable k
  have hc_per (k : ℕ) : Function.Periodic (c k ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by rw [← modular_T_smul]; exact hc_inv k _ τ
  have hc_mer1 (k : ℕ) :
      MeromorphicAt (cuspFunction 1 (c k)) 0 ∧
        LaurentSeries.expand ℂ dℓ (TauCeti.UpperHalfPlane.laurentQExpansion 1 (c k)) =
          PC.coeff k := by
    have htw_an : AnalyticAt ℂ (cuspFunction (ℓ : ℝ)
        (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * (ℓ + 1)) * c k τ)) 0 := by
      refine TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul (hc_mer_and_eq k).1 ?_
      rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion (hc_mer_and_eq k).1,
        (hc_mer_and_eq k).2]
      exact hPC_ord k
    have htw_eq : (fun τ : ℍ ↦ 𝕢 1 τ ^ (ℓ + 1) * c k τ) =
        fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * (ℓ + 1)) * c k τ := by
      funext τ
      rw [pow_mul, ← mul_one (ℓ : ℝ), TauCeti.Periodic.qParam_nat_mul_pow hℓ.ne_zero]
    have htw_per1 : Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ ^ (ℓ + 1) * c k τ) ∘ ofComplex) 1 := by
      intro z
      simpa using congrArg₂ (fun a b ↦ a ^ (ℓ + 1) * b)
        (TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := 1) z) (hc_per k z)
    have htw_perℓ : Function.Periodic
        ((fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * (ℓ + 1)) * c k τ) ∘ ofComplex) (ℓ : ℝ) := by
      rw [← htw_eq]; simpa using htw_per1.nat_mul ℓ
    have htw_bdd : IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ (ℓ + 1) * c k τ) := by
      rw [htw_eq, UpperHalfPlane.isBoundedAtImInfty_iff]
      set L := cuspFunction (ℓ : ℝ) (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * (ℓ + 1)) * c k τ) 0
      have htend : Tendsto (fun τ : ℍ ↦ 𝕢 (ℓ : ℝ) τ ^ (ℓ * (ℓ + 1)) * c k τ) atImInfty (𝓝 L) :=
        (htw_an.continuousAt.tendsto.comp
          (UpperHalfPlane.qParam_tendsto_atImInfty hℓpos)).congr
          fun τ ↦ UpperHalfPlane.eq_cuspFunction τ hℓpos.ne' htw_perℓ
      have hev := htend.eventually (Metric.ball_mem_nhds L zero_lt_one)
      rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
      obtain ⟨A, hA⟩ := hev
      refine ⟨‖L‖ + 1, A, fun z hz ↦ ?_⟩
      have hdist : ‖𝕢 (ℓ : ℝ) z ^ (ℓ * (ℓ + 1)) * c k z - L‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hA z.im hz z rfl
      calc ‖𝕢 (ℓ : ℝ) z ^ (ℓ * (ℓ + 1)) * c k z‖
          = ‖(𝕢 (ℓ : ℝ) z ^ (ℓ * (ℓ + 1)) * c k z - L) + L‖ := by ring_nf
        _ ≤ ‖𝕢 (ℓ : ℝ) z ^ (ℓ * (ℓ + 1)) * c k z - L‖ + ‖L‖ := norm_add_le _ _
        _ ≤ ‖L‖ + 1 := by linarith
    have htw_mdiff : MDiff (fun τ : ℍ ↦ 𝕢 1 τ ^ (ℓ + 1) * c k τ) := by
      have hq_md : MDiff (fun τ : ℍ ↦ 𝕢 1 τ) := by
        change MDiff (fun τ : ℍ ↦
          Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / ((1 : ℝ) : ℂ)))
        exact (Complex.differentiable_exp.comp
          ((differentiable_id.const_mul _).div_const _)).mdifferentiable.comp
          UpperHalfPlane.mdifferentiable_coe
      exact (hq_md.pow (ℓ + 1)).mul (hc_holo k)
    have han1 : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 τ ^ (ℓ + 1) * c k τ)) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero one_pos htw_per1 htw_mdiff htw_bdd
    have hmer1 : MeromorphicAt (cuspFunction 1 (c k)) 0 := by
      have h1 :=
        TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq one_pos (ℓ + 1) (c k)
      have heq : cuspFunction 1 (c k) =ᶠ[𝓝[≠] 0]
          fun q ↦ (q ^ (ℓ + 1))⁻¹ * cuspFunction 1 (fun τ ↦ 𝕢 1 τ ^ (ℓ + 1) * c k τ) q := by
        filter_upwards [h1, self_mem_nhdsWithin] with q hq1 hq0
        rw [hq1, inv_mul_cancel_left₀ (pow_ne_zero _ hq0)]
      exact ((analyticAt_id.pow (ℓ + 1)).meromorphicAt.inv.mul han1.meromorphicAt).congr heq.symm
    refine ⟨hmer1, ?_⟩
    have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul (h := 1) (hc_per k) hmer1 dℓ
    simp only [dℓ, PNat.mk_coe, mul_one] at hexp
    exact hexp.symm.trans (hc_mer_and_eq k).2
  have hc_int1 (k : ℕ) (n : ℤ) :
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (c k)).coeff n ∈
        (algebraMap ℤ ℂ).range := by
    obtain ⟨m, hm⟩ := hcoeff_int k ((dℓ : ℤ) * n)
    refine ⟨m, ?_⟩
    have h1 := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff ((dℓ : ℤ) * n)) (hc_mer1 k).2
    rw [LaurentSeries.coeff_expand_mul] at h1
    exact hm.symm.trans h1.symm
  -- Step 7: Obtain `Q_k ∈ ℤ[X]` via `exists_natDegree_le_and_aeval_j_eq`.
  have hQ0 : ∃ Q : ℤ[X], Q.Monic ∧ Q.natDegree = ℓ + 1 ∧ ∀ τ : ℍ, aeval (j τ) Q = c 0 τ := by
    have hord0 : ((-(ℓ + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (cuspFunction 1 (c 0)) 0 := by
      rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion (hc_mer1 0).1]
      have h1 := (hc_mer1 0).2 ▸ hPC_ord 0
      rw [LaurentSeries.orderTop_expand] at h1
      cases ho : (TauCeti.UpperHalfPlane.laurentQExpansion 1 (c 0)).orderTop with
      | top => exact le_top
      | coe m =>
        rw [ho, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_le_coe] at h1
        have hdℓ : ((dℓ : ℕ) : ℤ) = (ℓ : ℤ) := rfl
        have hℓZ : (0 : ℤ) < (ℓ : ℤ) := Int.natCast_pos.mpr hℓ.pos
        rw [hdℓ] at h1
        rw [WithTop.coe_le_coe]
        push_cast at h1 ⊢
        nlinarith
    obtain ⟨Q, hQdeg, hQeq⟩ := exists_natDegree_le_and_aeval_j_eq (R := ℤ) (hc_holo 0) (hc_inv 0)
      (hc_mer1 0).1 hord0 fun n _ ↦ hc_int1 0 n
    have hcoeff_neg :
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 (c 0)).coeff (-(ℓ + 1 : ℕ)) = 1 := by
      have h1 := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff (-(ℓ * (ℓ + 1) : ℕ) : ℤ)) (hc_mer1 0).2
      have hmul : (-(ℓ * (ℓ + 1) : ℕ) : ℤ) = (dℓ : ℤ) * (-(ℓ + 1 : ℕ) : ℤ) := by
        simp [dℓ]; ring
      rw [hmul, LaurentSeries.coeff_expand_mul] at h1
      exact h1.trans hPC_coeff0
    have hQlead : (Q.coeff (ℓ + 1) : ℂ) = 1 := by
      have hL : TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (j τ) Q) =
          TauCeti.UpperHalfPlane.laurentQExpansion 1 (c 0) := by
        congr 1; exact funext hQeq
      have h1 := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff (-(ℓ + 1 : ℕ) : ℤ)) hL
      rw [Polynomial.laurentQExpansion_aeval_j, hcoeff_neg] at h1
      have heval_sum :
          Polynomial.eval₂ (HahnSeries.C.comp (algebraMap ℤ ℂ))
              (TauCeti.UpperHalfPlane.laurentQExpansion 1 j) Q =
            ∑ m ∈ Finset.range (ℓ + 2),
              (HahnSeries.C.comp (algebraMap ℤ ℂ)) (Q.coeff m) *
                TauCeti.UpperHalfPlane.laurentQExpansion 1 j ^ m := by
        rw [Polynomial.eval₂_eq_sum_range]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
        have hgt : Q.natDegree < m := by
          have := Finset.mem_range.not.mp hm; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
      rw [heval_sum, HahnSeries.coeff_sum] at h1
      have hterm (m : ℕ) (hm : m ∈ Finset.range (ℓ + 2)) :
          ((HahnSeries.C.comp (algebraMap ℤ ℂ)) (Q.coeff m) *
              TauCeti.UpperHalfPlane.laurentQExpansion 1 j ^ m).coeff (-(ℓ + 1 : ℕ) : ℤ) =
            if m = ℓ + 1 then (Q.coeff (ℓ + 1) : ℂ) else 0 := by
        rw [RingHom.comp_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
        split_ifs with hmeq
        · subst hmeq
          have hjpow : (TauCeti.UpperHalfPlane.laurentQExpansion 1 j ^ (ℓ + 1)).coeff
              (-(ℓ + 1 : ℕ) : ℤ) = 1 := by
            rw [laurentQExpansion_j, mul_pow, HahnSeries.single_pow, ← map_pow,
              HahnSeries.coeff_single_mul]
            have hidx : (-(ℓ + 1 : ℕ) : ℤ) - (ℓ + 1) • (-1 : ℤ) = 0 := by simp
            rw [hidx, one_pow, one_mul, PowerSeries.coeff_coe]
            simp only [lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
              qExpansion_qParam_mul_j_coeff_zero, one_pow]
          rw [hjpow, mul_one]; simp
        · have hm_lt : m < ℓ + 1 := by have := Finset.mem_range.mp hm; omega
          have hj0 : (TauCeti.UpperHalfPlane.laurentQExpansion 1 j ^ m).coeff
              (-(ℓ + 1 : ℕ) : ℤ) = 0 := by
            rw [laurentQExpansion_j, mul_pow, HahnSeries.single_pow, ← map_pow,
              HahnSeries.coeff_single_mul]
            have hneg : (-(ℓ + 1 : ℕ) : ℤ) - m • (-1 : ℤ) < 0 := by simp; omega
            rw [one_pow, one_mul, HahnSeries.ofPowerSeries_apply,
              HahnSeries.embDomain_of_notMem_range]
            rintro ⟨k, hk⟩
            simp only [Nat.castOrderEmbedding_apply] at hk
            omega
          rw [hj0, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (ℓ + 2)) (ℓ + 1)] at h1
      simpa [Finset.mem_range] using h1
    have hQcoeff : Q.coeff (ℓ + 1) = 1 := Int.cast_injective (hQlead.trans Int.cast_one.symm)
    have hQdeg_eq : Q.natDegree = ℓ + 1 :=
      le_antisymm hQdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hQcoeff]; exact one_ne_zero))
    exact ⟨Q, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hQdeg_eq, hQcoeff], hQdeg_eq, hQeq⟩
  have hQk : ∀ k : ℕ, 1 ≤ k → k ≤ ℓ →
      ∃ Q : ℤ[X], Q.natDegree ≤ ℓ ∧ ∀ τ : ℍ, aeval (j τ) Q = c k τ := by
    intro k hk1 hkℓ
    have hord : ((-ℓ : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 (c k)) 0 := by
      rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion (hc_mer1 k).1]
      have h1 := (hc_mer1 k).2 ▸ hPC_ord_pos hk1
      rw [LaurentSeries.orderTop_expand] at h1
      cases ho : (TauCeti.UpperHalfPlane.laurentQExpansion 1 (c k)).orderTop with
      | top => exact le_top
      | coe m =>
        rw [ho, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_le_coe] at h1
        have hdℓ : ((dℓ : ℕ) : ℤ) = (ℓ : ℤ) := rfl
        have hℓZ : (0 : ℤ) < (ℓ : ℤ) := Int.natCast_pos.mpr hℓ.pos
        have hsub : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := Int.ofNat_sub hℓ.pos
        rw [hdℓ] at h1
        rw [WithTop.coe_le_coe]
        push_cast [hsub] at h1 ⊢
        nlinarith
    exact exists_natDegree_le_and_aeval_j_eq (R := ℤ) (hc_holo k) (hc_inv k) (hc_mer1 k).1 hord
      fun n _ ↦ hc_int1 k n
  let Q : ℕ → ℤ[X] := fun k ↦
    if hk0 : k = 0 then hQ0.choose
    else if hkℓ : k ≤ ℓ then (hQk k (Nat.pos_of_ne_zero hk0) hkℓ).choose
    else 0
  let Φ : (ℤ[X])[X] := X ^ (ℓ + 1) + ∑ k ∈ Finset.range (ℓ + 1), C (Q k) * X ^ k
  have hsum_deg : (∑ k ∈ Finset.range (ℓ + 1), C (Q k) * X ^ k : (ℤ[X])[X]).degree < ℓ + 1 := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (ℓ + 1))).mpr fun k hk ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  have hΦ_monic : Φ.Monic := Polynomial.monic_X_pow_add hsum_deg
  have hΦ_deg : Φ.natDegree = ℓ + 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_add_eq_left_of_degree_lt
        (by simpa [Polynomial.degree_X_pow] using hsum_deg)).trans (Polynomial.degree_X_pow _))
  have hΦ_coeff (k : ℕ) (hk : k ≤ ℓ) : Φ.coeff k = Q k := by
    dsimp only [Φ]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_add,
      Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k
      (fun m _ hmk ↦ by simp [Ne.symm hmk])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    simp
  refine ⟨Φ, hΦ_monic, hΦ_deg, ?_, ?_, ?_, fun τ ↦ ?_⟩
  · rw [hΦ_coeff 0 (Nat.zero_le ℓ)]; simp only [Q, ↓reduceDIte]; exact hQ0.choose_spec.1
  · rw [hΦ_coeff 0 (Nat.zero_le ℓ)]; simp only [Q, ↓reduceDIte]; exact hQ0.choose_spec.2.1
  · intro k hk1 hkℓ
    rw [hΦ_coeff k hkℓ]
    simp only [Q, show k ≠ 0 by omega, ↓reduceDIte, hkℓ]
    exact (hQk k hk1 hkℓ).choose_spec.1
  · ext k
    rw [Polynomial.coeff_map]
    rcases lt_trichotomy k (ℓ + 1) with hk | rfl | hk
    · have hkℓ : k ≤ ℓ := by omega
      rw [hΦ_coeff k hkℓ]
      by_cases hk0 : k = 0
      · subst hk0; simp only [Q, ↓reduceDIte]; exact hQ0.choose_spec.2.2 τ
      · simp only [Q, hk0, ↓reduceDIte, hkℓ]
        exact (hQk k (Nat.pos_of_ne_zero hk0) hkℓ).choose_spec.2 τ
    · have h1 : Φ.coeff (ℓ + 1) = 1 := by rw [← hΦ_deg]; exact hΦ_monic.coeff_natDegree
      have h2 : (cyclicIsogenyPolynomial ℓ j τ).coeff (ℓ + 1) = 1 := by
        rw [← card_primitiveReps_prime hℓ, ← natDegree_cyclicIsogenyPolynomial j τ]
        exact (monic_cyclicIsogenyPolynomial j τ).coeff_natDegree
      rw [h1, map_one, h2]
    · have h1 : Φ.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hΦ_deg ▸ hk)
      have h2 : (cyclicIsogenyPolynomial ℓ j τ).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_cyclicIsogenyPolynomial, card_primitiveReps_prime hℓ]; exact hk)
      rw [h1, map_zero, h2]

/-- The classical modular polynomial `Φ_ℓ(X, Y) ∈ ℤ[X][Y]` at a rational prime `ℓ`. -/
def modularPolynomial (ℓ : ℕ) (hℓ : ℓ.Prime) : (ℤ[X])[X] :=
  (exists_modularPolynomial_prime hℓ).choose

theorem monic_modularPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime) : (modularPolynomial ℓ hℓ).Monic :=
  (exists_modularPolynomial_prime hℓ).choose_spec.1

theorem natDegree_modularPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (modularPolynomial ℓ hℓ).natDegree = ℓ + 1 :=
  (exists_modularPolynomial_prime hℓ).choose_spec.2.1

theorem monic_coeff_zero_modularPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ((modularPolynomial ℓ hℓ).coeff 0).Monic :=
  (exists_modularPolynomial_prime hℓ).choose_spec.2.2.1

theorem natDegree_coeff_zero_modularPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ((modularPolynomial ℓ hℓ).coeff 0).natDegree = ℓ + 1 :=
  (exists_modularPolynomial_prime hℓ).choose_spec.2.2.2.1

theorem natDegree_coeff_modularPolynomial_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℕ}
    (hk1 : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    ((modularPolynomial ℓ hℓ).coeff k).natDegree ≤ ℓ :=
  (exists_modularPolynomial_prime hℓ).choose_spec.2.2.2.2.1 k hk1 hkℓ

theorem map_aeval_j_modularPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime) (τ : ℍ) :
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    (modularPolynomial ℓ hℓ).map (Polynomial.aeval (j τ)).toRingHom =
      cyclicIsogenyPolynomial ℓ j τ :=
  (exists_modularPolynomial_prime hℓ).choose_spec.2.2.2.2.2 τ

theorem eval_modularPolynomial_of_isPrimitive {ℓ : ℕ} (hℓ : ℓ.Prime)
    {A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)} (hA : TauCeti.IsPrimitive A.1) (τ : ℍ) :
    Polynomial.eval₂ (Polynomial.aeval (j τ)).toRingHom
        (j (FixedDetMatrices.toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ))
        (modularPolynomial ℓ hℓ) = 0 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [← Polynomial.eval_map, map_aeval_j_modularPolynomial hℓ τ]
  exact isRoot_cyclicIsogenyPolynomial j_smul_SL2Z hA τ

/-! ### Section 4: Algebraic Integrality Consequences (Affine and Infinity Charts) -/

/-- The reciprocal leading polynomial `f_ℓ(t) := t^{ℓ+1} Q_0(1/t) ∈ ℤ[t]` of `Φ_ℓ` at infinity,
which has constant term `1`. -/
def modularInfUnitPoly (ℓ : ℕ) (hℓ : ℓ.Prime) : ℤ[X] :=
  ∑ i ∈ Finset.range (ℓ + 2),
    C (((modularPolynomial ℓ hℓ).coeff 0).coeff i) * X ^ (ℓ + 1 - i)

/-- The constant term of `modularInfUnitPoly ℓ hℓ` is `1`. -/
@[simp]
theorem coeff_zero_modularInfUnitPoly {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (modularInfUnitPoly ℓ hℓ).coeff 0 = 1 := by
  dsimp only [modularInfUnitPoly]
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (ℓ + 1)
    (fun i hi hne ↦ by
      have hi_lt : i < ℓ + 1 := by have := Finset.mem_range.mp hi; omega
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)])
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  rw [Nat.sub_self, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ← natDegree_coeff_zero_modularPolynomial hℓ]
  exact (monic_coeff_zero_modularPolynomial hℓ).coeff_natDegree

/-- Any root `y` of `Φ_ℓ(x, Y) = 0` in a commutative `R`-algebra is integral over `R[x]`. -/
theorem isIntegral_of_eval_modularPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime)
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x y : S)
    (hxy : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (modularPolynomial ℓ hℓ) = 0) :
    let _ : Algebra R[X] S := (Polynomial.aeval x).toRingHom.toAlgebra
    IsIntegral R[X] y := by
  dsimp only
  let _ : Algebra R[X] S := (Polynomial.aeval x).toRingHom.toAlgebra
  refine ⟨(modularPolynomial ℓ hℓ).map (Polynomial.mapRingHom (Int.castRingHom R)),
    (monic_modularPolynomial hℓ).map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap R[X] S).comp (Polynomial.mapRingHom (Int.castRingHom R)) =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro n; simp
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
      exact Polynomial.aeval_X x
  rw [hcomp]; exact hxy

/-- If `x, y ≠ 0` in a field `K` satisfy `Φ_ℓ(x, y) = 0`, then `y⁻¹` satisfies a monic equation
over `R[x⁻¹][1 / modularInfUnitPoly (x⁻¹)]` (equivalently, `f_ℓ(x⁻¹) * (y⁻¹)^{ℓ+1}` is a
`ℤ[x⁻¹]`-linear combination of smaller powers of `y⁻¹`). -/
theorem isIntegral_inv_of_eval_modularPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime)
    {R K : Type*} [CommRing R] [Field K] [Algebra R K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (modularPolynomial ℓ hℓ) = 0)
    (hf : Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ) ≠ 0) :
    let tPoly : R[X] →+* K := (Polynomial.aeval x⁻¹).toRingHom
    let fR : R[X] := (modularInfUnitPoly ℓ hℓ).map (Int.castRingHom R)
    let locMap : Localization.Away fR →+* K :=
      IsLocalization.Away.lift fR (g := tPoly) (IsUnit.mk0 _ (by
        have hcomp : tPoly.comp (Polynomial.mapRingHom (Int.castRingHom R)) =
            (Polynomial.aeval x⁻¹).toRingHom := by
          apply Polynomial.ringHom_ext <;> simp [tPoly]
        have hev := DFunLike.congr_fun hcomp (modularInfUnitPoly ℓ hℓ)
        simpa [fR, RingHom.comp_apply, Polynomial.coe_mapRingHom] using hev.symm ▸ hf))
    let _ : Algebra (Localization.Away fR) K := locMap.toAlgebra
    IsIntegral (Localization.Away fR) y⁻¹ := by
  dsimp only
  let tPoly : R[X] →+* K := (Polynomial.aeval x⁻¹).toRingHom
  let fR : R[X] := (modularInfUnitPoly ℓ hℓ).map (Int.castRingHom R)
  have hfR_val : tPoly fR = Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ) := by
    have hcomp : tPoly.comp (Polynomial.mapRingHom (Int.castRingHom R)) =
        (Polynomial.aeval x⁻¹).toRingHom := by
      apply Polynomial.ringHom_ext <;> simp [tPoly]
    simpa [fR, RingHom.comp_apply, Polynomial.coe_mapRingHom] using
      DFunLike.congr_fun hcomp (modularInfUnitPoly ℓ hℓ)
  have hfR_unit : IsUnit (tPoly fR) := IsUnit.mk0 _ (hfR_val.symm ▸ hf)
  let locMap : Localization.Away fR →+* K :=
    IsLocalization.Away.lift fR (g := tPoly) hfR_unit
  let _ : Algebra (Localization.Away fR) K := locMap.toAlgebra
  let fInv : Localization.Away fR := IsLocalization.Away.invSelf fR
  have hfInv_val : locMap fInv = (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ := by
    have hmul : tPoly fR * locMap fInv = 1 := by
      rw [← IsLocalization.Away.lift_eq (S := Localization.Away fR) (x := fR) (g := tPoly)
          hfR_unit, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    rw [hfR_val] at hmul
    exact mul_left_cancel₀ hf (hmul.trans (mul_inv_cancel₀ hf).symm)
  let gInt (k : ℕ) : ℤ[X] :=
    ∑ i ∈ Finset.range (ℓ + 2),
      C (((modularPolynomial ℓ hℓ).coeff k).coeff i) * X ^ (ℓ + 1 - i)
  have hgInt_eval (k : ℕ) (hk : k ≤ ℓ) :
      Polynomial.aeval x⁻¹ (gInt k) =
        Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff k) * (x⁻¹) ^ (ℓ + 1) := by
    have hdeg_le : ((modularPolynomial ℓ hℓ).coeff k).natDegree ≤ ℓ + 1 := by
      by_cases hk0 : k = 0
      · subst hk0; exact (natDegree_coeff_zero_modularPolynomial hℓ).le
      · exact (natDegree_coeff_modularPolynomial_le hℓ (Nat.pos_of_ne_zero hk0) hk).trans
          (Nat.le_succ ℓ)
    dsimp only [gInt]
    rw [map_sum, Polynomial.aeval_eq_sum_range' (n := ℓ + 2) (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ ℓ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [map_mul, map_pow, Polynomial.aeval_X, eq_intCast, Algebra.smul_def, map_intCast]
    rw [mul_assoc, inv_pow, inv_pow]
    congr 1
    have hpow : x ^ (ℓ + 1) = x ^ i * x ^ (ℓ + 1 - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hx), one_mul]
  let cLoc (j : ℕ) : Localization.Away fR :=
    if j = 0 then
      fInv * algebraMap R[X] (Localization.Away fR) (X ^ (ℓ + 1))
    else
      fInv * algebraMap R[X] (Localization.Away fR)
        ((gInt (ℓ + 1 - j)).map (Int.castRingHom R))
  let Q : (Localization.Away fR)[X] :=
    X ^ (ℓ + 1) + ∑ j ∈ Finset.range (ℓ + 1), C (cLoc j) * X ^ j
  have hQ_lt :
      (∑ j ∈ Finset.range (ℓ + 1), C (cLoc j) * X ^ j : (Localization.Away fR)[X]).degree <
        ℓ + 1 := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (ℓ + 1))).mpr fun j hj ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  refine ⟨Q, Polynomial.monic_X_pow_add hQ_lt, ?_⟩
  have hΦ_sum : y ^ (ℓ + 1) + ∑ k ∈ Finset.range (ℓ + 1),
      Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff k) * y ^ k = 0 := by
    have h := hxy
    rw [Polynomial.eval₂_eq_sum_range, natDegree_modularPolynomial hℓ, Finset.sum_range_succ,
      add_comm] at h
    have hlead : (modularPolynomial ℓ hℓ).coeff (ℓ + 1) = 1 := by
      rw [← natDegree_modularPolynomial hℓ]; exact (monic_modularPolynomial hℓ).coeff_natDegree
    simpa [hlead] using h
  have hscaled := congrArg (· * ((x⁻¹) ^ (ℓ + 1) * (y⁻¹) ^ (ℓ + 1) *
      (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹)) hΦ_sum
  rw [zero_mul] at hscaled
  rw [← hscaled]
  dsimp only [Q]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
  have hsum_ev :
      Polynomial.eval₂ (algebraMap (Localization.Away fR) K) y⁻¹
          (∑ j ∈ Finset.range (ℓ + 1), C (cLoc j) * X ^ j) =
        ∑ j ∈ Finset.range (ℓ + 1), locMap (cLoc j) * (y⁻¹) ^ j := by
    rw [← Polynomial.coe_eval₂RingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    rfl
  rw [hsum_ev]
  have hloc_g (k : ℕ) : locMap (algebraMap R[X] (Localization.Away fR)
      ((gInt k).map (Int.castRingHom R))) = Polynomial.aeval x⁻¹ (gInt k) := by
    rw [IsLocalization.Away.lift_eq (S := Localization.Away fR)]
    have hcomp : tPoly.comp (Polynomial.mapRingHom (Int.castRingHom R)) =
        (Polynomial.aeval x⁻¹).toRingHom := by
      apply Polynomial.ringHom_ext <;> simp [tPoly]
    simpa [RingHom.comp_apply, Polynomial.coe_mapRingHom] using DFunLike.congr_fun hcomp (gInt k)
  have hloc_X :
      locMap (algebraMap R[X] (Localization.Away fR) (X ^ (ℓ + 1))) = (x⁻¹) ^ (ℓ + 1) := by
    rw [IsLocalization.Away.lift_eq (S := Localization.Away fR)]; simp [tPoly]
  rw [Finset.sum_range_succ']
  simp only [cLoc, ↓reduceIte, Nat.succ_ne_zero, map_mul, hfInv_val, hloc_X, hloc_g, pow_zero,
    mul_one]
  rw [add_mul, Finset.sum_mul, Finset.sum_range_succ']
  have hterm0 : Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff 0) * y ^ 0 *
      ((x⁻¹) ^ (ℓ + 1) * (y⁻¹) ^ (ℓ + 1) *
        (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹) = (y⁻¹) ^ (ℓ + 1) := by
    have h0 := hgInt_eval 0 (Nat.zero_le ℓ)
    have hg0 : gInt 0 = modularInfUnitPoly ℓ hℓ := rfl
    rw [hg0] at h0
    rw [pow_zero, mul_one]
    calc Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff 0) *
          ((x⁻¹) ^ (ℓ + 1) * (y⁻¹) ^ (ℓ + 1) *
            (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹)
        = (Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff 0) * (x⁻¹) ^ (ℓ + 1)) *
            (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ * (y⁻¹) ^ (ℓ + 1) := by ring
      _ = Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ) *
            (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ * (y⁻¹) ^ (ℓ + 1) := by rw [← h0]
      _ = (y⁻¹) ^ (ℓ + 1) := by rw [mul_inv_cancel₀ hf, one_mul]
  have hterm_top : y ^ (ℓ + 1) * ((x⁻¹) ^ (ℓ + 1) * (y⁻¹) ^ (ℓ + 1) *
      (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹) =
      (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ * (x⁻¹) ^ (ℓ + 1) := by
    calc y ^ (ℓ + 1) * ((x⁻¹) ^ (ℓ + 1) * (y⁻¹) ^ (ℓ + 1) *
          (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹)
        = (y ^ (ℓ + 1) * (y⁻¹) ^ (ℓ + 1)) *
            ((Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ * (x⁻¹) ^ (ℓ + 1)) := by ring
      _ = (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ * (x⁻¹) ^ (ℓ + 1) := by
          rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hy), one_mul]
  rw [hterm0, hterm_top]
  have hsum_rev :
      ∑ j ∈ Finset.range ℓ,
          (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ *
            Polynomial.aeval x⁻¹ (gInt (ℓ + 1 - (j + 1))) * (y⁻¹) ^ (j + 1) =
        ∑ k ∈ Finset.range ℓ,
          Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff (k + 1)) * y ^ (k + 1) *
            ((x⁻¹) ^ (ℓ + 1) * (y⁻¹) ^ (ℓ + 1) *
              (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < ℓ := Finset.mem_range.mp hk
    have hidx : ℓ + 1 - (ℓ - 1 - k + 1) = k + 1 := by omega
    rw [hidx, hgInt_eval (k + 1) (by omega)]
    have hpow : (y⁻¹) ^ (ℓ + 1) = (y⁻¹) ^ (k + 1) * (y⁻¹) ^ (ℓ - 1 - k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    calc (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ *
          (Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff (k + 1)) * (x⁻¹) ^ (ℓ + 1)) *
          (y⁻¹) ^ (ℓ - 1 - k + 1)
        = (y ^ (k + 1) * (y⁻¹) ^ (k + 1)) *
            ((Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹ *
              (Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff (k + 1)) * (x⁻¹) ^ (ℓ + 1)) *
              (y⁻¹) ^ (ℓ - 1 - k + 1)) := by
          rw [← mul_pow, mul_inv_cancel₀ hy, one_pow, one_mul]
      _ = Polynomial.aeval x ((modularPolynomial ℓ hℓ).coeff (k + 1)) * y ^ (k + 1) *
            ((x⁻¹) ^ (ℓ + 1) * ((y⁻¹) ^ (k + 1) * (y⁻¹) ^ (ℓ - 1 - k + 1)) *
              (Polynomial.aeval x⁻¹ (modularInfUnitPoly ℓ hℓ))⁻¹) := by ring
  rw [hsum_rev]; ring

end ModularPolynomialConstruction

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
