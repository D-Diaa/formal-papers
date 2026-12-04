module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Swan Trace Vanishing, Hopf Trace Formula, Schanuel's Lemma, and Chain Comparison

This module provides algebraic trace and homological comparison infrastructure supporting the
Euler-characteristic vanishing argument in `SerreResolution.lean`: Swan's trace-vanishing theorem
for projective `ℤ[ℤ/p]`-summands, the rational Hopf trace formula for bounded chain complexes,
stable equivalence (`StEquiv`) and Schanuel's lemma, and projective chain-map lifting and
semilinear homotopy comparison.

## Main declarations

* `TauCeti.SurfaceGroup.Orientable.vecMulLin`, `vecMulLin_apply`, `exists_idempotent_matrix`:
  matrix representation of idempotent endomorphisms on finite free modules.
* `TauCeti.SurfaceGroup.Orientable.leftMulQ`,
  `TauCeti.SurfaceGroup.Orientable.trace_baseChange_eq_zero_of_summand`: Swan's trace vanishing
  for nontrivial prime-order group elements acting on a projective `ℤ[ℤ/p]`-summand.
* `TauCeti.SurfaceGroup.Orientable.hopf_trace_eq_of_homotopyEquiv`: Hopf trace equality between a
  finite-dimensional graded chain map and its induced map on homology across a chain homotopy
  equivalence.
* `TauCeti.SurfaceGroup.Orientable.StEquiv`, `stEquiv_of_equiv`, `stEquiv_step`,
  `projective_of_stEquiv`, `finite_of_stEquiv`: stable module equivalence and Schanuel's lemma.
* `TauCeti.SurfaceGroup.Orientable.chainMap_lift`,
  `TauCeti.SurfaceGroup.Orientable.semilinear_homotopy`: lifting of chain maps and semilinear
  homotopies between projective resolutions.
-/

namespace TauCeti.SurfaceGroup.Orientable

open scoped TensorProduct
open LinearMap (comp_apply comp_assoc id_comp comp_id range ker mem_range mem_ker mem_range_self
  trace)

private abbrev ZQ (p : ℕ) := Multiplicative (ZMod p)

section SwanTrace

/-- Right multiplication by `A` as a left `R`-linear map. -/
@[expose] public def vecMulLin {R m n : Type*} [Ring R] [Fintype m] (A : Matrix m n R) :
    (m → R) →ₗ[R] (n → R) where
  toFun v j := ∑ i : m, v i * A i j
  map_add' _ _ := funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Evaluation of `vecMulLin A`. -/
@[simp] public theorem vecMulLin_apply {R m n : Type*} [Ring R] [Fintype m]
    (A : Matrix m n R) (v : m → R) (j : n) : vecMulLin A v j = ∑ i : m, v i * A i j := rfl

/-- Every idempotent endomorphism of `Fin N → R` is represented by an idempotent matrix. -/
public theorem exists_idempotent_matrix {R : Type*} [Ring R] {N : ℕ}
    (e : (Fin N → R) →ₗ[R] (Fin N → R)) (he : e.comp e = e) :
    ∃ A : Matrix (Fin N) (Fin N) R, A * A = A ∧ vecMulLin A = e := by
  let A : Matrix (Fin N) (Fin N) R := Matrix.of fun i j ↦ e (Pi.single i 1) j
  have hA : vecMulLin A = e := LinearMap.ext fun v ↦ funext fun j ↦ by
    have hv : v = ∑ i, v i • Pi.single i (1 : R) := funext fun _ ↦ by
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp [A, Finset.sum_apply, smul_eq_mul]
  refine ⟨A, Matrix.ext fun i j ↦ ?_, hA⟩
  have hAA : (vecMulLin A).comp (vecMulLin A) = vecMulLin A := by rw [hA, he]
  simpa [Matrix.mul_apply, Pi.single_apply] using
    congrFun (LinearMap.congr_fun hAA (Pi.single i 1)) j

theorem eq_zero_of_idempotent_of_map_eq_zero {R F : Type*} [CommRing R] [Field F]
    (π : R →+* F) (hunit : ∀ x : R, π x ≠ 0 → IsUnit x) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (hA : A * A = A) (hmap : A.map π = 0) : A = 0 := by
  have h1 : (1 - A).map π = (1 : Matrix (Fin N) (Fin N) F) := by
    ext i j; have hij : π (A i j) = 0 := congrFun (congrFun hmap i) j
    by_cases h : i = j
    · subst h; simp [hij]
    · simp [h, hij]
  obtain ⟨u, hu⟩ := hunit (1 - A).det (by
    rw [RingHom.map_det]; change ((1 - A).map π).det ≠ 0
    rw [h1, Matrix.det_one]; exact one_ne_zero)
  have hmul : ((u⁻¹ : Rˣ) : R) • (Matrix.adjugate (1 - A) * (1 - A)) * A = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, sub_mul, one_mul, hA, sub_self, Matrix.mul_zero,
      smul_zero]
  rwa [Matrix.adjugate_mul, ← hu, smul_smul, Units.inv_mul, one_smul, Matrix.one_mul] at hmul

theorem exists_trace_eq_natCast_aux {R F : Type*} [CommRing R] [Field F]
    (π : R →+* F) (hunit : ∀ x : R, π x ≠ 0 → IsUnit x) {N : ℕ} :
    ∀ d : ℕ, ∀ A : Matrix (Fin N) (Fin N) R, A * A = A →
      Module.finrank F (range (A.map π).toLin') ≤ d → ∃ m : ℕ, A.trace = (m : R)
  | 0, A, hA, hd =>
      have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
      have hmap : A.map π = 0 := Matrix.ext fun i j ↦ by
        have hz : (A.map π).toLin' (Pi.single j 1) = 0 := by
          simpa [hbot] using mem_range_self (A.map π).toLin' (Pi.single j 1)
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hz i
      ⟨0, by rw [eq_zero_of_idempotent_of_map_eq_zero π hunit A hA hmap]; simp⟩
  | d + 1, A, hA, hd => by
      by_cases hmap : A.map π = 0
      · exact ⟨0, by rw [eq_zero_of_idempotent_of_map_eq_zero π hunit A hA hmap]; simp⟩
      · obtain ⟨i, j, hij⟩ : ∃ i j, π (A i j) ≠ 0 := by
          by_contra h; push Not at h; exact hmap (Matrix.ext h)
        obtain ⟨u, hu⟩ := hunit (A i j) hij
        let ui : R := ((u⁻¹ : Rˣ) : R)
        have hui : ui * A i j = 1 := by simp [ui, ← hu]
        let E : Matrix (Fin N) (Fin N) R := Matrix.of fun a b ↦ ui * A a j * A i b
        have hAA (a b) : ∑ k, A a k * A k b = A a b := congrFun (congrFun hA a) b
        have hAE : A * E = E := Matrix.ext fun a b ↦ by
          simp only [Matrix.mul_apply, E, Matrix.of_apply]
          rw [← hAA a j, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hEA : E * A = E := Matrix.ext fun a b ↦ by
          simp only [Matrix.mul_apply, E, Matrix.of_apply]
          rw [← hAA i b, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hEE : E * E = E := Matrix.ext fun a b ↦ by
          simp only [Matrix.mul_apply, E, Matrix.of_apply]
          rw [show ui * A a j * A i b = ui * A a j * (ui * ∑ k, A i k * A k j) * A i b by
            rw [hAA, hui, mul_one], Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hEtr : E.trace = 1 := by
          simp only [Matrix.trace, Matrix.diag, E, Matrix.of_apply]
          rw [← hui, ← hAA i j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        let B := A - E
        have hBB : B * B = B := by simp only [B, sub_mul, mul_sub, hA, hAE, hEA, hEE]; abel
        have hmul (X Y : Matrix (Fin N) (Fin N) R) :
            ((X * Y).map π).toLin' = (X.map π).toLin'.comp (Y.map π).toLin' := by
          rw [Matrix.map_mul, Matrix.toLin'_mul]
        have hlt : range (B.map π).toLin' < range (A.map π).toLin' := by
          refine lt_of_le_of_ne (fun _ ⟨w, hw⟩ ↦ ⟨(B.map π).toLin' w, by
            rw [← comp_apply, ← hmul, show A * B = B by simp [B, mul_sub, hA, hAE], hw]⟩)
            fun heq ↦ hij ?_
          obtain ⟨w, hw⟩ : (A.map π).toLin' (Pi.single j 1) ∈ range (B.map π).toLin' :=
            heq ▸ ⟨Pi.single j 1, rfl⟩
          have hkill : (E.map π).toLin' (Pi.single j 1) = 0 := by
            rw [← hEA, hmul, comp_apply, ← hw, ← comp_apply, ← hmul,
              show E * B = 0 by simp [B, mul_sub, hEA, hEE],
              Matrix.map_zero _ (map_zero π), map_zero, LinearMap.zero_apply]
          have hi := congrFun hkill i
          simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply,
            E, Matrix.of_apply, map_mul] at hi
          rwa [← map_mul, hui, map_one, one_mul] at hi
        have := Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨m, hm⟩ := exists_trace_eq_natCast_aux π hunit d B hBB (by omega)
        exact ⟨m + 1, by rw [show A = B + E by simp [B], Matrix.trace_add, hm, hEtr]; simp⟩

noncomputable def augMod (p k : ℕ) (hk : 1 ≤ k) :
    MonoidAlgebra (ZMod (p ^ k)) (ZQ p) →+* ZMod p :=
  (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).comp
    (MonoidAlgebra.augmentation (ZMod (p ^ k)) (ZQ p))

theorem isUnit_of_augMod_ne_zero {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    (x : MonoidAlgebra (ZMod (p ^ k)) (ZQ p)) (hx : augMod p k hk x ≠ 0) : IsUnit x := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  let Q := ZQ p; let Rk := MonoidAlgebra (ZMod (p ^ k)) Q
  let sc : ZMod (p ^ k) →+* Rk := MonoidAlgebra.singleOneRingHom
  let q₀ : Q := Multiplicative.ofAdd (1 : ZMod p)
  let t : Rk := MonoidAlgebra.of (ZMod (p ^ k)) Q q₀ - 1
  have hpk0 : (p : Rk) ^ k = 0 := by
    rw [← map_natCast sc, ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
  have ht_nil : IsNilpotent t := by
    have hbinom : (t + 1) ^ p = 1 := by
      rw [sub_add_cancel, ← map_pow, show q₀ ^ p = 1 from Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one, ZMod.natCast_self]), map_one]
    rw [add_pow, Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hp.pos] at hbinom
    simp only [Nat.sub_self, pow_zero, one_pow, mul_one, Nat.choose_self, Nat.choose_zero_right,
      Nat.cast_one] at hbinom
    have htp : t ^ p = -∑ m ∈ Finset.Ico 1 p, t ^ m * (p.choose m : Rk) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact add_left_cancel (a := (1 : Rk)) (by rw [add_zero, ← add_assoc]; exact hbinom)
    obtain ⟨c, hc⟩ : (p : Rk) ∣ t ^ p := htp ▸ dvd_neg.mpr (Finset.dvd_sum fun m hm ↦
      dvd_mul_of_dvd_right (Nat.cast_dvd_cast (hp.dvd_choose_self
        (by have := (Finset.mem_Ico.mp hm).1; omega) (Finset.mem_Ico.mp hm).2)) _)
    exact ⟨p * k, by rw [pow_mul, hc, mul_pow, hpk0, zero_mul]⟩
  have ht_of (q : Q) : t ∣ MonoidAlgebra.of (ZMod (p ^ k)) Q q - 1 := by
    rw [show q = q₀ ^ (Multiplicative.toAdd q).val from Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]), map_pow]
    exact ⟨∑ i ∈ Finset.range (Multiplicative.toAdd q).val,
      MonoidAlgebra.of (ZMod (p ^ k)) Q q₀ ^ i, by rw [mul_comm, geom_sum_mul]⟩
  let cx := MonoidAlgebra.single (1 : Q) ((augMod p k hk x)⁻¹.val : ZMod (p ^ k)) * x
  let y := 1 - cx
  have hy : augMod p k hk y = 0 := by
    rw [map_sub, map_one, map_mul, show augMod p k hk (MonoidAlgebra.single 1 _) =
      (augMod p k hk x)⁻¹ by simp [augMod], inv_mul_cancel₀ hx, sub_self]
  set s := MonoidAlgebra.augmentation (ZMod (p ^ k)) Q y
  obtain ⟨d, hd⟩ := (ZMod.natCast_eq_zero_iff s.val p).mp <| by
    have hcast : ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p) s = 0 := hy
    simpa [ZMod.natCast_zmod_val] using
      (map_natCast (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)) s.val).symm.trans
        (by rwa [ZMod.natCast_zmod_val])
  have hp_aug : (p : Rk) ∣ sc s := ⟨(d : Rk), by
    rw [← ZMod.natCast_zmod_val s, hd, Nat.cast_mul, map_mul, map_natCast, map_natCast]⟩
  have ht_sub (u : Rk) : t ∣ u - sc (MonoidAlgebra.augmentation (ZMod (p ^ k)) Q u) := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add h₁ h₂
    | single q a =>
        rw [MonoidAlgebra.augmentation_single,
          show MonoidAlgebra.single q a - sc a =
            sc a * (MonoidAlgebra.of (ZMod (p ^ k)) Q q - 1) by
            change MonoidAlgebra.single q a - MonoidAlgebra.single 1 a =
              MonoidAlgebra.single 1 a * (MonoidAlgebra.single q 1 - 1)
            rw [mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one, mul_one]]
        exact dvd_mul_of_dvd_right (ht_of q) _
  obtain ⟨a, ha⟩ := hp_aug; obtain ⟨b, hb⟩ := ht_sub y
  have hnil : IsNilpotent y := by
    rw [show y = (p : Rk) * a + t * b by rw [← ha, ← hb, add_sub_cancel]]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right ⟨k, hpk0⟩)
      ((Commute.all _ _).isNilpotent_mul_right ht_nil)
  exact isUnit_of_mul_isUnit_right (show IsUnit cx by simpa [y] using hnil.isUnit_one_sub)

theorem coeff_trace_eq_zero_of_idempotent {p : ℕ} (hp : p.Prime) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (MonoidAlgebra ℤ (ZQ p))) (hA : A * A = A)
    {q : ZQ p} (hq : q ≠ 1) : A.trace.coeff q = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd (k : ℕ) (hk : 1 ≤ k) : (p ^ k : ℤ) ∣ A.trace.coeff q := by
    let Q := ZQ p
    let ρ : MonoidAlgebra ℤ Q →+* MonoidAlgebra (ZMod (p ^ k)) Q :=
      MonoidAlgebra.liftNCRingHom (Int.castRingHom _) (MonoidAlgebra.of (ZMod (p ^ k)) Q)
        (fun _ _ ↦ Commute.all _ _)
    have hρ (x : MonoidAlgebra ℤ Q) (g : Q) : (ρ x).coeff g = (x.coeff g : ZMod (p ^ k)) := by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx hy =>
          rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
            Finsupp.add_apply, hx, hy, Int.cast_add]
      | single h c =>
          rw [MonoidAlgebra.liftNCRingHom_single,
            show (Int.castRingHom _) c = MonoidAlgebra.single (1 : Q) (c : ZMod (p ^ k)) from
              (map_intCast (MonoidAlgebra.singleOneRingHom (R := ZMod (p ^ k)) (M := Q)) c).symm,
            MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, mul_one]
          by_cases hhg : h = g <;> simp [hhg]
    obtain ⟨m, hm⟩ := exists_trace_eq_natCast_aux (augMod p k hk)
      (isUnit_of_augMod_ne_zero hp hk) _ (A.map ρ) (by rw [← Matrix.map_mul, hA]) le_rfl
    have hq0 : (ρ A.trace).coeff q = 0 := by
      rw [show ρ A.trace = (A.map ρ).trace by simp [Matrix.trace, Matrix.diag, map_sum], hm,
        ← map_natCast (MonoidAlgebra.singleOneRingHom (R := ZMod (p ^ k)) (M := Q))]
      change (MonoidAlgebra.single (1 : Q) (m : ZMod (p ^ k))).coeff q = 0; simp [hq.symm]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hρ _ _ ▸ hq0)
  by_contra hne
  let k := (A.trace.coeff q).natAbs + 1
  have hle : p ^ k ≤ (A.trace.coeff q).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
    (by simpa [Int.natAbs_pow] using Int.ofNat_dvd_left.mp (hdvd k (by omega)))
  have := lt_of_lt_of_le (lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self (n := k)))
    (Nat.pow_le_pow_left hp.two_le k)
  omega

/-- Coordinatewise left multiplication by `of q₀` on `Fin N → ℤ[Q]`. -/
@[expose] public noncomputable def leftMulQ {Q : Type*} [CommGroup Q] (N : ℕ) (q₀ : Q) :
    (Fin N → MonoidAlgebra ℤ Q) →ₗ[ℤ] (Fin N → MonoidAlgebra ℤ Q) where
  toFun v i := MonoidAlgebra.of ℤ Q q₀ * v i
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [zsmul_eq_mul, mul_left_comm]

/-- Swan trace vanishing for a `ℤ`-summand of `(ℤ[C_p])^N` with `q₀ ≠ 1`. -/
public theorem trace_baseChange_eq_zero_of_summand {p : ℕ} (hp : p.Prime) {N : ℕ}
    {q₀ : Multiplicative (ZMod p)} (hq₀ : q₀ ≠ 1) {M : Type*} [AddCommGroup M]
    (i : M →ₗ[ℤ] (Fin N → MonoidAlgebra ℤ (Multiplicative (ZMod p))))
    (s : (Fin N → MonoidAlgebra ℤ (Multiplicative (ZMod p))) →ₗ[ℤ] M) (hsi : s.comp i = .id)
    (A : Matrix (Fin N) (Fin N) (MonoidAlgebra ℤ (Multiplicative (ZMod p))))
    (hA : A * A = A) (his : i.comp s = (vecMulLin A).restrictScalars ℤ)
    (tM : M →ₗ[ℤ] M) (ht : i.comp tM = (leftMulQ N q₀).comp i) :
    LinearMap.trace ℚ (ℚ ⊗[ℤ] M) (tM.baseChange ℚ) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Q := ZQ p; let RQ := MonoidAlgebra ℤ Q
  let b : Module.Basis ((_ : Fin N) × Q) ℤ (Fin N → RQ) :=
    Pi.basis fun _ : Fin N ↦ Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv ℤ).symm
  have : Module.Free ℤ (Fin N → RQ) := Module.Free.of_basis b
  have : Module.Finite ℤ (Fin N → RQ) := Module.Finite.of_basis b
  have : Module.Finite ℚ (ℚ ⊗[ℤ] (Fin N → RQ)) := Module.Finite.of_basis (b.baseChange ℚ)
  have : Module.Finite ℚ (ℚ ⊗[ℤ] M) := Module.Finite.of_surjective (s.baseChange ℚ) fun x ↦
    ⟨i.baseChange ℚ x, by
      rw [← comp_apply, ← LinearMap.baseChange_comp, hsi, LinearMap.baseChange_id,
        LinearMap.id_apply]⟩
  have htr0 : trace ℤ (Fin N → RQ)
      ((leftMulQ N q₀).comp ((vecMulLin A).restrictScalars ℤ)) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℤ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, comp_apply,
      LinearMap.restrictScalars_apply, Fintype.sum_sigma]
    have hdiag (k : Fin N) (q : Q) :
        b.repr (leftMulQ N q₀ (vecMulLin A (b ⟨k, q⟩))) ⟨k, q⟩ = (A k k).coeff q₀⁻¹ := by
      have hb : b ⟨k, q⟩ = Pi.single k (MonoidAlgebra.single q (1 : ℤ)) := by
        simp only [b, Pi.basis_apply, Module.Basis.map_apply]; rfl
      have hrepr (v : Fin N → RQ) : b.repr v ⟨k, q⟩ = (v k).coeff q := by
        simp [b, Pi.basis_repr]; rfl
      rw [hrepr, hb]
      change (MonoidAlgebra.of ℤ Q q₀ *
        ∑ l, Pi.single (M := fun _ ↦ RQ) k (MonoidAlgebra.single q 1) l * A l k).coeff q = _
      simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [MonoidAlgebra.of_apply, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul,
        MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₁ := q) (m₂ := q₀⁻¹) (fun _ _ ↦ by
          rw [← eq_inv_mul_iff_mul_eq]; simp [mul_comm q₀, mul_assoc]), one_mul]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [show ∑ k : Fin N, (A k k).coeff q₀⁻¹ = A.trace.coeff q₀⁻¹ by
        simp [Matrix.trace, Matrix.diag, MonoidAlgebra.coeff_sum],
      coeff_trace_eq_zero_of_idempotent hp A hA (inv_ne_one.mpr hq₀), mul_zero]
  have h1 : tM.baseChange ℚ = (s.baseChange ℚ).comp ((i.baseChange ℚ).comp (tM.baseChange ℚ)) := by
    rw [← comp_assoc, ← LinearMap.baseChange_comp, hsi, LinearMap.baseChange_id, id_comp]
  rw [h1, LinearMap.trace_comp_comm', ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ht,
    comp_assoc, his, LinearMap.trace_baseChange, htr0, map_zero]

theorem exists_split_of_shortExact {R K X P : Type*} [Ring R]
    [AddCommGroup K] [Module R K] [AddCommGroup X] [Module R X]
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    (j : K →ₗ[R] X) (q : X →ₗ[R] P) (hj : Function.Injective j) (hq : Function.Surjective q)
    (hex : range j = ker q) :
    ∃ (r : X →ₗ[R] K) (s : P →ₗ[R] X),
      r.comp j = .id ∧ q.comp s = .id ∧ j.comp r + s.comp q = .id := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let r : X →ₗ[R] K := (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp <|
    (LinearMap.id - s.comp q).codRestrict (range j) fun x ↦ by
      rw [hex, mem_ker, LinearMap.sub_apply, LinearMap.id_apply, comp_apply,
        map_sub, ← comp_apply, hs, LinearMap.id_apply, sub_self]
  have hjr (x : X) : j (r x) = x - s (q x) := by
    change (LinearEquiv.ofInjective j hj ((LinearEquiv.ofInjective j hj).symm _)).1 = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  refine ⟨r, s, LinearMap.ext fun k ↦ hj ?_, hs, LinearMap.ext fun x ↦ by simp [hjr]⟩
  have hqj : q (j k) = 0 := mem_ker.mp (hex ▸ mem_range_self j k)
  rw [comp_apply, LinearMap.id_apply, hjr, hqj, map_zero, sub_zero]

end SwanTrace

section HopfTrace

variable {K : Type*} [Field K]

theorem trace_eq_add_of_shortExact {U V W : Type*} [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (i : U →ₗ[K] V) (g : V →ₗ[K] W) (hi : Function.Injective i)
    (hg : Function.Surjective g) (hex : range i = ker g) (fU : U →ₗ[K] U) (fV : V →ₗ[K] V)
    (fW : W →ₗ[K] W) (hfi : i.comp fU = fV.comp i) (hfg : g.comp fV = fW.comp g) :
    trace K V fV = trace K U fU + trace K W fW := by
  obtain ⟨r, s, hri, hs, hdec⟩ := exists_split_of_shortExact i g hi hg hex
  calc trace K V fV
      = trace K V (fV.comp (i.comp r + s.comp g)) := by rw [hdec, comp_id]
    _ = trace K V ((fV.comp i).comp r) + trace K V ((fV.comp s).comp g) := by
          rw [LinearMap.comp_add, map_add, comp_assoc, comp_assoc]
    _ = trace K U ((r.comp i).comp fU) + trace K W (fW.comp (g.comp s)) := by
          rw [← hfi, LinearMap.trace_comp_comm' r (i.comp fU),
            LinearMap.trace_comp_comm' g (fV.comp s), ← comp_assoc, ← comp_assoc, hfg]; congr 2
    _ = trace K U fU + trace K W fW := by rw [hri, hs, id_comp, comp_id]

def chainCycles {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (diff : ∀ n, C (n + 1) →ₗ[K] C n) : ∀ n, Submodule K (C n)
  | 0 => ⊤ | n + 1 => ker (diff n)

abbrev chainHomology {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (diff : ∀ n, C (n + 1) →ₗ[K] C n) (n : ℕ) : Type _ :=
  chainCycles diff n ⧸ (range (diff n)).comap (chainCycles diff n).subtype

def chainHomologyMap {C D : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module K (D n)]
    {dC : ∀ n, C (n + 1) →ₗ[K] C n} {dD : ∀ n, D (n + 1) →ₗ[K] D n}
    (φ : ∀ n, C n →ₗ[K] D n) (hφ : ∀ n, (dD n).comp (φ (n + 1)) = (φ n).comp (dC n)) (n : ℕ) :
    chainHomology dC n →ₗ[K] chainHomology dD n :=
  Submodule.mapQ _ _ ((φ n).restrict fun x hx ↦ match n with
    | 0 => trivial
    | k + 1 => by
        rw [chainCycles, mem_ker] at hx ⊢; rw [← comp_apply, hφ k, comp_apply, hx, map_zero])
    (fun ⟨_, _⟩ ⟨y, hy⟩ ↦ ⟨φ (n + 1) y, by
      rw [← comp_apply, hφ n, comp_apply]; exact congrArg _ hy⟩)

theorem hopf_trace_formula {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    [∀ n, Module.Finite K (C n)] (diff : ∀ n, C (n + 1) →ₗ[K] C n)
    (hdiff : ∀ n, (diff n).comp (diff (n + 1)) = 0)
    (f : ∀ n, C n →ₗ[K] C n) (hf : ∀ n, (diff n).comp (f (n + 1)) = (f n).comp (diff n))
    (d : ℕ) (hbound : diff d = 0) :
    ∑ n ∈ Finset.range (d + 1), (-1 : K) ^ n * trace K (C n) (f n) =
      ∑ n ∈ Finset.range (d + 1), (-1 : K) ^ n *
        trace K (chainHomology diff n) (chainHomologyMap f hf n) := by
  let fZ (n : ℕ) : chainCycles diff n →ₗ[K] chainCycles diff n :=
    (f n).restrict fun x hx ↦ match n with
      | 0 => trivial
      | k + 1 => by
          rw [chainCycles, mem_ker] at hx ⊢; rw [← comp_apply, hf k, comp_apply, hx, map_zero]
  let fB (n : ℕ) : range (diff n) →ₗ[K] range (diff n) :=
    (f n).restrict fun _ ⟨y, hy⟩ ↦ ⟨f (n + 1) y, by rw [← comp_apply, hf n, comp_apply, hy]⟩
  have hle (n : ℕ) : range (diff n) ≤ chainCycles diff n := match n with
    | 0 => le_top
    | k + 1 => fun _ ⟨x, hx⟩ ↦
        hx ▸ mem_ker.mpr (by rw [← comp_apply, hdiff k, LinearMap.zero_apply])
  have hZH (n : ℕ) : trace K (chainCycles diff n) (fZ n) =
      trace K (range (diff n)) (fB n) +
        trace K (chainHomology diff n) (chainHomologyMap f hf n) :=
    trace_eq_add_of_shortExact (Submodule.inclusion (hle n)) (Submodule.mkQ _)
      (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _)
      (by
        ext ⟨x, _⟩
        simp only [mem_range, mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.subtype_apply]
        exact ⟨fun ⟨⟨_, hy⟩, hxy⟩ ↦ by cases congrArg Subtype.val hxy; exact hy,
          fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩)
      (fB n) (fZ n) (chainHomologyMap f hf n) (by ext ⟨_, _⟩; rfl) (by ext ⟨_, _⟩; rfl)
  have hC0 : trace K (C 0) (f 0) = trace K (chainCycles diff 0) (fZ 0) := by
    let fZ0 : Module.End K (⊤ : Submodule K (C 0)) := fZ 0
    rw [show f 0 = (Submodule.topEquiv (R := K) (M := C 0)).conj fZ0 by ext _; rfl]
    exact LinearMap.trace_conj' fZ0 _
  have hCsucc (k : ℕ) : trace K (C (k + 1)) (f (k + 1)) =
      trace K (chainCycles diff (k + 1)) (fZ (k + 1)) + trace K (range (diff k)) (fB k) :=
    trace_eq_add_of_shortExact (chainCycles diff (k + 1)).subtype (diff k).rangeRestrict
      (Submodule.subtype_injective _) (fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩)
      (by
        ext x; exact ⟨fun ⟨⟨_, hy⟩, hxy⟩ ↦ hxy ▸ Subtype.ext (mem_ker.mp hy),
          fun hx ↦ ⟨⟨x, mem_ker.mpr (congrArg Subtype.val (mem_ker.mp hx))⟩, rfl⟩⟩)
      (fZ (k + 1)) (f (k + 1)) (fB k) (by ext ⟨_, _⟩; rfl)
      (LinearMap.ext fun x ↦ Subtype.ext <| by
        change diff k (f (k + 1) x) = _; rw [← comp_apply, hf k, comp_apply]; rfl)
  have htel (m : ℕ) :
      ∑ n ∈ Finset.range (m + 1), (-1 : K) ^ n * trace K (C n) (f n) =
        (∑ n ∈ Finset.range (m + 1), (-1 : K) ^ n *
          trace K (chainHomology diff n) (chainHomologyMap f hf n)) +
        (-1 : K) ^ m * trace K (range (diff m)) (fB m) := by
    induction m with
    | zero => rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero, one_mul, one_mul, one_mul,
        hC0, hZH 0, add_comm]
    | succ m ih => rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1), ih,
        hCsucc m, hZH (m + 1), pow_succ]; ring
  rw [htel d]
  have : Subsingleton (range (diff d)) := ⟨fun ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Subtype.ext <| by
    simp [← h1, ← h2, hbound]⟩
  rw [Subsingleton.elim (fB d) 0, map_zero, mul_zero, add_zero]

theorem chainHomologyMap_eq_of_homotopy {C D : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    [∀ n, Module K (C n)] [∀ n, AddCommGroup (D n)] [∀ n, Module K (D n)]
    {dC : ∀ n, C (n + 1) →ₗ[K] C n} {dD : ∀ n, D (n + 1) →ₗ[K] D n} {φ ψ : ∀ n, C n →ₗ[K] D n}
    (hφ : ∀ n, (dD n).comp (φ (n + 1)) = (φ n).comp (dC n))
    (hψ : ∀ n, (dD n).comp (ψ (n + 1)) = (ψ n).comp (dC n)) (s : ∀ n, C n →ₗ[K] D (n + 1))
    (hs0 : φ 0 - ψ 0 = (dD 0).comp (s 0))
    (hss : ∀ n, φ (n + 1) - ψ (n + 1) = (dD (n + 1)).comp (s (n + 1)) + (s n).comp (dC n))
    (n : ℕ) : chainHomologyMap φ hφ n = chainHomologyMap ψ hψ n :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]; refine ⟨s n x.1, ?_⟩
    cases n with
    | zero => simpa using (DFunLike.congr_fun hs0 x.1).symm
    | succ k => simpa [mem_ker.mp x.2] using (DFunLike.congr_fun (hss k) x.1).symm

theorem chainHomologyMap_id {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    (dX : ∀ n, X (n + 1) →ₗ[K] X n) (n : ℕ) :
    chainHomologyMap (dC := dX) (dD := dX) (fun _ ↦ .id) (fun _ ↦ by rw [comp_id, id_comp]) n =
      .id := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl

theorem chainHomologyMap_comp {X Y Z : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module K (Y n)] [∀ n, AddCommGroup (Z n)] [∀ n, Module K (Z n)]
    {dX : ∀ n, X (n + 1) →ₗ[K] X n} {dY : ∀ n, Y (n + 1) →ₗ[K] Y n} {dZ : ∀ n, Z (n + 1) →ₗ[K] Z n}
    {u : ∀ n, X n →ₗ[K] Y n} {v : ∀ n, Y n →ₗ[K] Z n}
    (hu : ∀ n, (dY n).comp (u (n + 1)) = (u n).comp (dX n))
    (hv : ∀ n, (dZ n).comp (v (n + 1)) = (v n).comp (dY n)) (n : ℕ) :
    (chainHomologyMap v hv n).comp (chainHomologyMap u hu n) =
      chainHomologyMap (fun k ↦ (v k).comp (u k)) (fun k ↦ by
        rw [← comp_assoc, hv k, comp_assoc, hu k, ← comp_assoc]) n :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl

/-- Homotopy-equivalent bounded chain complexes have equal alternating trace sums. -/
public theorem hopf_trace_eq_of_homotopyEquiv {A P : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)] [∀ n, Module.Finite K (A n)]
    [∀ n, AddCommGroup (P n)] [∀ n, Module K (P n)] [∀ n, Module.Finite K (P n)]
    {dA : ∀ n, A (n + 1) →ₗ[K] A n} (hdA : ∀ n, (dA n).comp (dA (n + 1)) = 0)
    {dP : ∀ n, P (n + 1) →ₗ[K] P n} (hdP : ∀ n, (dP n).comp (dP (n + 1)) = 0)
    {fA : ∀ n, A n →ₗ[K] A n} (hfA : ∀ n, (dA n).comp (fA (n + 1)) = (fA n).comp (dA n))
    {fP : ∀ n, P n →ₗ[K] P n} (hfP : ∀ n, (dP n).comp (fP (n + 1)) = (fP n).comp (dP n))
    {φ : ∀ n, A n →ₗ[K] P n} (hφ : ∀ n, (dP n).comp (φ (n + 1)) = (φ n).comp (dA n))
    {ψ : ∀ n, P n →ₗ[K] A n} (hψ : ∀ n, (dA n).comp (ψ (n + 1)) = (ψ n).comp (dP n))
    (sA : ∀ n, A n →ₗ[K] A (n + 1)) (hsA0 : (ψ 0).comp (φ 0) - .id = (dA 0).comp (sA 0))
    (hsAs : ∀ n, (ψ (n + 1)).comp (φ (n + 1)) - .id =
      (dA (n + 1)).comp (sA (n + 1)) + (sA n).comp (dA n))
    (sP : ∀ n, P n →ₗ[K] P (n + 1)) (hsP0 : (φ 0).comp (ψ 0) - .id = (dP 0).comp (sP 0))
    (hsPs : ∀ n, (φ (n + 1)).comp (ψ (n + 1)) - .id =
      (dP (n + 1)).comp (sP (n + 1)) + (sP n).comp (dP n))
    (tH : ∀ n, A n →ₗ[K] P (n + 1))
    (ht0 : (φ 0).comp (fA 0) - (fP 0).comp (φ 0) = (dP 0).comp (tH 0))
    (hts : ∀ n, (φ (n + 1)).comp (fA (n + 1)) - (fP (n + 1)).comp (φ (n + 1)) =
      (dP (n + 1)).comp (tH (n + 1)) + (tH n).comp (dA n))
    (bA bP : ℕ) (hb : bP ≤ bA) (hdAb : dA bA = 0) (hdPb : dP bP = 0)
    (hSubP : ∀ n, bP < n → Subsingleton (P n)) :
    ∑ n ∈ Finset.range (bP + 1), (-1 : K) ^ n * LinearMap.trace K (P n) (fP n) =
      ∑ n ∈ Finset.range (bA + 1), (-1 : K) ^ n * LinearMap.trace K (A n) (fA n) := by
  have hHomEq (n : ℕ) :
      trace K (chainHomology dA n) (chainHomologyMap fA hfA n) =
        trace K (chainHomology dP n) (chainHomologyMap fP hfP n) := by
    have hψφ : (chainHomologyMap ψ hψ n).comp (chainHomologyMap φ hφ n) = .id := by
      rw [chainHomologyMap_comp, ← chainHomologyMap_id dA n]
      exact chainHomologyMap_eq_of_homotopy _ _ sA hsA0 hsAs n
    have hφψ : (chainHomologyMap φ hφ n).comp (chainHomologyMap ψ hψ n) = .id := by
      rw [chainHomologyMap_comp, ← chainHomologyMap_id dP n]
      exact chainHomologyMap_eq_of_homotopy _ _ sP hsP0 hsPs n
    let e : chainHomology dA n ≃ₗ[K] chainHomology dP n :=
      { chainHomologyMap φ hφ n with
        invFun := chainHomologyMap ψ hψ n, left_inv := DFunLike.congr_fun hψφ,
        right_inv := DFunLike.congr_fun hφψ }
    have hcm : (chainHomologyMap φ hφ n).comp (chainHomologyMap fA hfA n) =
        (chainHomologyMap fP hfP n).comp (chainHomologyMap φ hφ n) := by
      rw [chainHomologyMap_comp, chainHomologyMap_comp]
      exact chainHomologyMap_eq_of_homotopy _ _ tH ht0 hts n
    rw [show chainHomologyMap fP hfP n = e.conj (chainHomologyMap fA hfA n) by
      change _ = ((chainHomologyMap φ hφ n).comp (chainHomologyMap fA hfA n)).comp
        (chainHomologyMap ψ hψ n)
      rw [hcm, comp_assoc, hφψ, comp_id], LinearMap.trace_conj']
  rw [hopf_trace_formula dP hdP fP hfP bP hdPb, hopf_trace_formula dA hdA fA hfA bA hdAb]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_).trans
    (Finset.sum_congr rfl fun n _ ↦ by rw [← hHomEq n])
  have hgt : bP < n := by simp only [Finset.mem_range, not_lt] at hn; omega
  have : Subsingleton (P n) := hSubP n hgt
  have : Subsingleton (chainHomology dP n) := (Submodule.Quotient.mk_surjective _).subsingleton
  rw [Subsingleton.elim (chainHomologyMap fP hfP n) 0, map_zero, mul_zero]

end HopfTrace

/-- Stable equivalence modulo projective (and, when `fin = true`, finite) `R`-modules. -/
public def StEquiv (R : Type) [Ring R] (fin : Bool) (A B : Type)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] : Prop :=
  ∃ (U V : Type) (_ : AddCommGroup U) (_ : Module R U) (_ : AddCommGroup V) (_ : Module R V),
    Module.Projective R U ∧ Module.Projective R V ∧
    (fin = true → Module.Finite R U ∧ Module.Finite R V) ∧ Nonempty ((A × U) ≃ₗ[R] (B × V))

section Schanuel

variable {R : Type} [Ring R]

theorem pullback_split_equiv {M K Q₁ Q₂ : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] [AddCommGroup Q₁] [Module R Q₁] [Module.Projective R Q₁]
    [AddCommGroup Q₂] [Module R Q₂] (j : K →ₗ[R] Q₂) (p1 : Q₁ →ₗ[R] M) (p2 : Q₂ →ₗ[R] M)
    (hj : Function.Injective j) (hp2 : Function.Surjective p2) (hex : range j = ker p2) :
    Nonempty (ker (p1.comp (.fst R Q₁ Q₂) - p2.comp (.snd R Q₁ Q₂)) ≃ₗ[R] (K × Q₁)) := by
  let X := ker (p1.comp (.fst R Q₁ Q₂) - p2.comp (.snd R Q₁ Q₂))
  have hX (z : Q₁ × Q₂) : z ∈ X ↔ p1 z.1 = p2 z.2 := by simp [X, sub_eq_zero]
  let iX : K →ₗ[R] X := ((LinearMap.inr R Q₁ Q₂).comp j).codRestrict X fun k ↦ by
    rw [hX]; simp [mem_ker.mp (hex ▸ mem_range_self j k)]
  let qX : X →ₗ[R] Q₁ := (LinearMap.fst R Q₁ Q₂).comp X.subtype
  have hiX : Function.Injective iX := fun _ _ h ↦ hj (congrArg (fun x : X ↦ x.1.2) h)
  have hexX : range iX = ker qX := by
    ext ⟨⟨q1, q2⟩, hq⟩; simp only [mem_range, mem_ker, comp_apply, Submodule.subtype_apply,
      LinearMap.fst_apply, Subtype.ext_iff, qX, iX, LinearMap.codRestrict_apply,
      LinearMap.inr_apply]
    exact ⟨fun ⟨k, hk⟩ ↦ (congrArg Prod.fst hk).symm, fun h1 ↦ by
      obtain ⟨k, hk⟩ := hex.symm ▸ mem_ker.mpr (by rw [← (hX _).mp hq, h1, map_zero])
      exact ⟨k, Prod.ext h1.symm hk⟩⟩
  obtain ⟨r, s, _, hs, hdec⟩ := exists_split_of_shortExact iX qX hiX
    (fun q1 ↦ let ⟨q2, hq2⟩ := hp2 (p1 q1); ⟨⟨(q1, q2), (hX _).mpr hq2.symm⟩, rfl⟩) hexX
  have hqi (k : K) : qX (iX k) = 0 := mem_ker.mp (hexX ▸ mem_range_self iX k)
  have hqs (p : Q₁) : qX (s p) = p := LinearMap.congr_fun hs p
  have hir (x : X) : iX (r x) + s (qX x) = x := DFunLike.congr_fun hdec x
  exact ⟨LinearEquiv.ofLinearMap (r.prod qX) (iX.coprod s)
    (LinearMap.ext fun ⟨k, p⟩ ↦ Prod.ext
      (hiX <| by
        have h1 := hir (iX k + s p); rw [map_add qX, hqi, hqs, zero_add] at h1
        exact add_right_cancel h1)
      (by change qX (iX k + s p) = p; rw [map_add, hqi, hqs, zero_add]))
    (LinearMap.ext hir)⟩

/-- Linearly equivalent modules are stably equivalent. -/
public theorem stEquiv_of_equiv {fin : Bool} {A B : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) :
    StEquiv R fin A B :=
  ⟨PUnit, PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun _ ↦ ⟨inferInstance, inferInstance⟩,
    ⟨LinearEquiv.prodCongr e (LinearEquiv.refl R _)⟩⟩

/-- Schanuel step for `StEquiv`. -/
public theorem stEquiv_step {fin : Bool} {M₁ M₂ K₁ K₂ P₁ P₂ : Type}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂]
    [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
    [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂]
    (hfinP : fin = true → Module.Finite R P₁ ∧ Module.Finite R P₂)
    (hM : StEquiv R fin M₁ M₂)
    (i₁ : K₁ →ₗ[R] P₁) (π₁ : P₁ →ₗ[R] M₁) (hi₁ : Function.Injective i₁)
    (hπ₁ : Function.Surjective π₁) (hex₁ : range i₁ = ker π₁)
    (i₂ : K₂ →ₗ[R] P₂) (π₂ : P₂ →ₗ[R] M₂) (hi₂ : Function.Injective i₂)
    (hπ₂ : Function.Surjective π₂) (hex₂ : range i₂ = ker π₂) : StEquiv R fin K₁ K₂ := by
  rcases hM with ⟨U, V, _, _, _, _, _, _, hUV, ⟨eM⟩⟩
  refine ⟨P₂ × V, P₁ × U, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    fun h ↦ let ⟨_, _⟩ := hfinP h; let ⟨_, _⟩ := hUV h; ⟨inferInstance, inferInstance⟩, ?_⟩
  have hrg {K P M W : Type} [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
      [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
      (i : K →ₗ[R] P) (π : P →ₗ[R] M) (hex : range i = ker π) :
      range ((LinearMap.inl R P W).comp i) = ker (π.prodMap .id) := by
    ext ⟨p, w⟩
    simp only [mem_range, mem_ker, comp_apply, LinearMap.inl_apply, LinearMap.prodMap_apply,
      LinearMap.id_apply, Prod.mk.injEq, Prod.mk_eq_zero]
    exact ⟨fun ⟨k, hk, hw⟩ ↦ ⟨hk ▸ mem_ker.mp (hex ▸ ⟨k, rfl⟩), hw.symm⟩,
      fun ⟨hp, hw⟩ ↦ let ⟨k, hk⟩ := hex.symm ▸ mem_ker.mpr hp; ⟨k, hk, hw.symm⟩⟩
  let p1 := π₁.prodMap (LinearMap.id : U →ₗ[R] U)
  let p2 := eM.symm.toLinearMap.comp (π₂.prodMap (LinearMap.id : V →ₗ[R] V))
  have hp1 : Function.Surjective p1 := fun ⟨m, u⟩ ↦ let ⟨q, hq⟩ := hπ₁ m; ⟨(q, u), Prod.ext hq rfl⟩
  have hp2 : Function.Surjective p2 := eM.symm.surjective.comp fun ⟨m, v⟩ ↦
    let ⟨q, hq⟩ := hπ₂ m; ⟨(q, v), Prod.ext hq rfl⟩
  obtain ⟨e2⟩ := pullback_split_equiv ((LinearMap.inl R P₂ V).comp i₂) p1 p2
    ((LinearMap.inl_injective (R := R)).comp hi₂) hp2
    ((hrg i₂ π₂ hex₂).trans (LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr eM.symm.injective)).symm)
  obtain ⟨e1⟩ := pullback_split_equiv ((LinearMap.inl R P₁ U).comp i₁) p2 p1
    ((LinearMap.inl_injective (R := R)).comp hi₁) hp1 (hrg i₁ π₁ hex₁)
  let sw : ker (p2.comp (.fst R (P₂ × V) (P₁ × U)) - p1.comp (.snd R (P₂ × V) (P₁ × U))) ≃ₗ[R]
      ker (p1.comp (.fst R (P₁ × U) (P₂ × V)) - p2.comp (.snd R (P₁ × U) (P₂ × V))) :=
    { toFun := fun ⟨⟨b, a⟩, h⟩ ↦ ⟨(a, b),
        mem_ker.mpr (sub_eq_zero.mpr (sub_eq_zero.mp (mem_ker.mp h)).symm)⟩
      invFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨(b, a),
        mem_ker.mpr (sub_eq_zero.mpr (sub_eq_zero.mp (mem_ker.mp h)).symm)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact ⟨e1.symm.trans (sw.trans e2)⟩

/-- Projectivity transfers backwards across `StEquiv`. -/
public theorem projective_of_stEquiv {fin : Bool} {K₁ K₂ : Type} [AddCommGroup K₁] [Module R K₁]
    [AddCommGroup K₂] [Module R K₂] (h : StEquiv R fin K₁ K₂) [Module.Projective R K₂] :
    Module.Projective R K₁ := by
  rcases h with ⟨U, V, _, _, _, _, _, _, _, ⟨e⟩⟩
  have : Module.Projective R (K₁ × U) := Module.Projective.of_equiv' e.symm
  exact Module.Projective.of_split (LinearMap.inl R K₁ U) (LinearMap.fst R K₁ U) (by ext _; rfl)

/-- Finiteness transfers backwards across `StEquiv R true`. -/
public theorem finite_of_stEquiv {K₁ K₂ : Type} [AddCommGroup K₁] [Module R K₁]
    [AddCommGroup K₂] [Module R K₂] (h : StEquiv R true K₁ K₂) [Module.Finite R K₂] :
    Module.Finite R K₁ := by
  rcases h with ⟨U, V, _, _, _, _, _, _, hUV, ⟨e⟩⟩; obtain ⟨_, _⟩ := hUV rfl
  have : Module.Finite R (K₁ × U) := Module.Finite.equiv e.symm
  exact Module.Finite.of_surjective (LinearMap.fst R K₁ U) Prod.fst_surjective

end Schanuel

section Comparison

variable {R : Type} [Ring R]

theorem semilinear_lift (σ : R →+* R) {P M N : Type} [AddCommGroup P] [Module R P]
    [Module.Projective R P] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (g : P →ₛₗ[σ] N) :
    ∃ h : P →ₛₗ[σ] M, f.comp h = g := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  let φ : (P →₀ R) →ₛₗ[σ] M :=
    { toFun := fun u ↦ u.sum fun p r ↦ σ r • Function.surjInv hf (g p)
      map_add' := fun _ _ ↦
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_smul])
      map_smul' := fun r u ↦ by
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add _ _ h₁ h₂ =>
            rw [smul_add, Finsupp.sum_add_index' (fun _ ↦ by simp)
              (fun _ _ _ ↦ by rw [map_add, add_smul]), Finsupp.sum_add_index' (fun _ ↦ by simp)
              (fun _ _ _ ↦ by rw [map_add, add_smul]), smul_add, h₁, h₂]
        | single p a =>
            rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), smul_eq_mul, map_mul, mul_smul] }
  refine ⟨φ.comp s, LinearMap.ext fun x ↦ ?_⟩
  have hcomp (u : P →₀ R) : f (φ u) = g (Finsupp.linearCombination R id u) := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | single p a =>
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.sum_single_index (by simp), Finsupp.linearCombination_single, id_eq,
          map_smul, Function.surjInv_eq hf, map_smulₛₗ]
  change f (φ (s x)) = g x; rw [hcomp (s x), hs x]

noncomputable def liftToRange (σ : R →+* R) {P M N : Type} [AddCommGroup P] [Module R P]
    [Module.Projective R P] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (g : P →ₛₗ[σ] N) (hg : ∀ x, g x ∈ range f) :
    { h : P →ₛₗ[σ] M // f.comp h = g } := by
  have hl := semilinear_lift σ f.rangeRestrict (fun ⟨_, b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩)
    { toFun := fun x ↦ ⟨g x, hg x⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add g _ _),
      map_smul' := fun _ _ ↦ Subtype.ext (map_smulₛₗ g _ _) }
  exact ⟨Classical.choose hl, LinearMap.ext fun x ↦
    congrArg Subtype.val (DFunLike.congr_fun (Classical.choose_spec hl) x)⟩

/-- Lift a module homomorphism to a chain map between projective resolutions. -/
public theorem chainMap_lift {A B : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, Module.Projective R (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    {MA MB : Type} [AddCommGroup MA] [Module R MA] [AddCommGroup MB] [Module R MB]
    (dA : ∀ n, A (n + 1) →ₗ[R] A n) (εA : A 0 →ₗ[R] MA)
    (hεAdA : εA.comp (dA 0) = 0) (hdA : ∀ n, (dA n).comp (dA (n + 1)) = 0)
    (dB : ∀ n, B (n + 1) →ₗ[R] B n) (εB : B 0 →ₗ[R] MB) (hεB : Function.Surjective εB)
    (hexB0 : range (dB 0) = ker εB) (hexBs : ∀ n, range (dB (n + 1)) = ker (dB n))
    (fM : MA →ₗ[R] MB) :
    ∃ f : ∀ n, A n →ₗ[R] B n,
      εB.comp (f 0) = fM.comp εA ∧ ∀ n, (dB n).comp (f (n + 1)) = (f n).comp (dA n) := by
  have step0 := semilinear_lift (RingHom.id R) εB hεB (fM.comp εA)
  let state : ∀ n : ℕ, { fn : A n →ₗ[R] B n // ∀ x, fn (dA n x) ∈ range (dB n) } :=
    Nat.rec
      ⟨Classical.choose step0, fun x ↦ hexB0.symm ▸ mem_ker.mpr (by
        rw [← comp_apply, Classical.choose_spec step0, comp_apply,
          ← comp_apply (f := εA), hεAdA, LinearMap.zero_apply, map_zero])⟩
      (fun n cur ↦ let next := liftToRange (RingHom.id R) (dB n) (cur.1.comp (dA n)) cur.2
        ⟨next.1, fun x ↦ hexBs n ▸ mem_ker.mpr (by
          rw [← comp_apply, next.2, comp_apply,
            ← comp_apply (f := dA n), hdA n, LinearMap.zero_apply, map_zero])⟩)
  exact ⟨fun n ↦ (state n).1, Classical.choose_spec step0,
    fun n ↦ (liftToRange (RingHom.id R) (dB n) ((state n).1.comp (dA n)) (state n).2).2⟩

/-- Any two `σ`-semilinear chain maps lifting the same map are chain homotopic. -/
public theorem semilinear_homotopy (σ : R →+* R) {A B : ℕ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, Module.Projective R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)] {MB : Type} [AddCommGroup MB] [Module R MB]
    (dA : ∀ n, A (n + 1) →ₗ[R] A n) (hdA : ∀ n, (dA n).comp (dA (n + 1)) = 0)
    (dB : ∀ n, B (n + 1) →ₗ[R] B n) (εB : B 0 →ₗ[R] MB)
    (hexB0 : range (dB 0) = ker εB) (hexBs : ∀ n, range (dB (n + 1)) = ker (dB n))
    (φ ψ : ∀ n, A n →ₛₗ[σ] B n)
    (hφ : ∀ n, (dB n).comp (φ (n + 1)) = (φ n).comp (dA n))
    (hψ : ∀ n, (dB n).comp (ψ (n + 1)) = (ψ n).comp (dA n)) (h0 : εB.comp (φ 0 - ψ 0) = 0) :
    ∃ s : ∀ n, A n →ₛₗ[σ] B (n + 1), φ 0 - ψ 0 = (dB 0).comp (s 0) ∧
      ∀ n, φ (n + 1) - ψ (n + 1) = (dB (n + 1)).comp (s (n + 1)) + (s n).comp (dA n) := by
  have hdiff (k : ℕ) (x : A (k + 1)) : dB k ((φ (k + 1) - ψ (k + 1)) x) = (φ k - ψ k) (dA k x) := by
    simp only [LinearMap.sub_apply, map_sub]; rw [← comp_apply, hφ k, ← comp_apply, hψ k]; rfl
  let s0 := liftToRange σ (dB 0) (φ 0 - ψ 0) fun x ↦
    hexB0.symm ▸ mem_ker.mpr (by rw [← comp_apply, h0, LinearMap.zero_apply])
  let state : ∀ n : ℕ, { sn : A n →ₛₗ[σ] B (n + 1) //
      ∀ x, ((φ (n + 1) - ψ (n + 1)) - sn.comp (dA n)) x ∈ range (dB (n + 1)) } :=
    Nat.rec
      ⟨s0.1, fun x ↦ hexBs 0 ▸ mem_ker.mpr (by
        change dB 0 ((φ 1 - ψ 1) x - s0.1 (dA 0 x)) = 0
        rw [map_sub, hdiff 0, ← comp_apply (f := dB 0), s0.2, sub_self])⟩
      (fun n cur ↦
        let next := liftToRange σ (dB (n + 1)) ((φ (n + 1) - ψ (n + 1)) - cur.1.comp (dA n)) cur.2
        ⟨next.1, fun x ↦ hexBs (n + 1) ▸ mem_ker.mpr (by
          change dB (n + 1) ((φ (n + 2) - ψ (n + 2)) x - next.1 (dA (n + 1) x)) = 0
          rw [map_sub, hdiff (n + 1), ← comp_apply (f := dB (n + 1)), next.2]
          change _ - (_ - cur.1 (dA n (dA (n + 1) x))) = 0
          rw [← comp_apply (f := dA n), hdA n, LinearMap.zero_apply, map_zero,
            sub_zero, sub_self])⟩)
  exact ⟨fun n ↦ (state n).1, s0.2.symm, fun n ↦ LinearMap.ext fun x ↦
    eq_add_of_sub_eq (DFunLike.congr_fun
      (liftToRange σ (dB (n + 1)) ((φ (n + 1) - ψ (n + 1)) - (state n).1.comp (dA n))
        (state n).2).2 x).symm⟩

end Comparison

end TauCeti.SurfaceGroup.Orientable
