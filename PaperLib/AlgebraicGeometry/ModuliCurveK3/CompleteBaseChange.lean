module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import TauCeti.RingTheory.PowerSeries.Hensel
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainGenus

/-!
# Complete DVR Embeddings and Twisted Chain Base Change

This file develops the complete-DVR embedding of finite extensions of `K⸨X⸩` (over an
algebraically closed field `K` of arbitrary characteristic) and the twisted `A_{e-1}` plumbing
algebra `u v = u₀(T) T ^ e` used for base-changing the smoothed elliptic chain `F₁ / K⸨π⸩`.

## Main Results

* `AlgebraicGeometry.exists_laurentSeries_embedding_of_finite`: for any algebraically closed
  field `K` and any finite extension `M / K⸨X⸩`, there exist `e ≥ 1`, a unit `u₀ : K⟦X⟧ˣ`, and a
  ring embedding `ψ : M →+* K⸨X⸩` fixing `K` and sending `X` to `u₀ * X ^ e`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section DVREmbedding

/-- Given a discrete valuation ring `O` containing an algebraically closed field `K` via a ring
homomorphism `kO : K →+* O` whose induced map into `IsLocalRing.ResidueField O` is surjective,
there is an injective ring homomorphism `ι : O →+* K⟦X⟧` sending `kO c ↦ C c` and a chosen
uniformizer `ϖ ↦ X`. -/
private theorem exists_dvr_toPowerSeries_ringHom {K O : Type u} [Field K]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (kO : K →+* O)
    (hsurj : Function.Surjective ((IsLocalRing.residue O).comp kO))
    {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ ι : O →+* PowerSeries K,
      Function.Injective ι ∧ (∀ c : K, ι (kO c) = PowerSeries.C c) ∧ ι ϖ = PowerSeries.X := by
  classical
  have hKbij : Function.Bijective ((IsLocalRing.residue O).comp kO) :=
    ⟨((IsLocalRing.residue O).comp kO).injective, hsurj⟩
  let resEquiv : K ≃+* IsLocalRing.ResidueField O := RingEquiv.ofBijective _ hKbij
  let res : O →+* K := resEquiv.symm.toRingHom.comp (IsLocalRing.residue O)
  have hres_kO : ∀ c : K, res (kO c) = c := fun c ↦ resEquiv.symm_apply_apply c
  have hres_ker : ∀ a : O, res a = 0 ↔ ϖ ∣ a := by
    intro a
    rw [show res a = 0 ↔ IsLocalRing.residue O a = 0 by simp [res]]
    rw [IsLocalRing.residue_eq_zero_iff,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton]
  let step : ℕ → O → O := fun n ↦ Nat.rec id (fun _ prev a ↦
    let x := prev a
    Classical.choose ((hres_ker (x - kO (res x))).mp (by simp [map_sub, hres_kO]))) n
  have hstep_zero : ∀ a : O, step 0 a = a := fun _ ↦ rfl
  have hstep_succ : ∀ n (a : O), step n a = kO (res (step n a)) + ϖ * step (n + 1) a := by
    intro n a
    have hspec : step n a - kO (res (step n a)) = ϖ * step (n + 1) a :=
      Classical.choose_spec ((hres_ker (step n a - kO (res (step n a)))).mp
        (by simp [map_sub, hres_kO]))
    exact eq_add_of_sub_eq' hspec
  have hexpand : ∀ N (a : O),
      a = (∑ k ∈ Finset.range N, kO (res (step k a)) * ϖ ^ k) + ϖ ^ N * step N a := by
    intro N a
    induction N with
    | zero => simp [hstep_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      calc
        a = (∑ k ∈ Finset.range N, kO (res (step k a)) * ϖ ^ k) + ϖ ^ N * step N a := ih
        _ = (∑ k ∈ Finset.range N, kO (res (step k a)) * ϖ ^ k) +
            ϖ ^ N * (kO (res (step N a)) + ϖ * step (N + 1) a) := by
          rw [← hstep_succ N a]
        _ = (∑ k ∈ Finset.range N, kO (res (step k a)) * ϖ ^ k) +
            (kO (res (step N a)) * ϖ ^ N + ϖ ^ (N + 1) * step (N + 1) a) := by
          ring
  have huniq : ∀ N (c d : ℕ → K) (r s : O),
      (∑ k ∈ Finset.range N, kO (c k) * ϖ ^ k) + ϖ ^ N * r =
      (∑ k ∈ Finset.range N, kO (d k) * ϖ ^ k) + ϖ ^ N * s →
      ∀ k < N, c k = d k := by
    intro N
    induction N with
    | zero => intro _ _ _ _ _ k hk; omega
    | succ N ih =>
      intro c d r s heq k hk
      have h0 : c 0 = d 0 := by
        have hres_eq := congrArg res heq
        have hsum0 : ∀ f : ℕ → K,
            res (∑ j ∈ Finset.range (N + 1), kO (f j) * ϖ ^ j) = f 0 := by
          intro f
          rw [Finset.sum_range_succ', map_add, pow_zero, mul_one, hres_kO, map_sum]
          have hzero : ∀ j ∈ Finset.range N, res (kO (f (j + 1)) * ϖ ^ (j + 1)) = 0 := by
            intro j _
            rw [map_mul, pow_succ', map_mul, (hres_ker ϖ).mpr dvd_rfl, zero_mul, mul_zero]
          rw [Finset.sum_eq_zero hzero, zero_add]
        have hrem : ∀ x : O, res (ϖ ^ (N + 1) * x) = 0 := by
          intro x
          rw [map_mul, pow_succ', map_mul, (hres_ker ϖ).mpr dvd_rfl, zero_mul, zero_mul]
        simpa [map_add, hsum0, hrem] using hres_eq
      rcases k with _ | k
      · exact h0
      · have hcancel :
            ϖ * ((∑ j ∈ Finset.range N, kO (c (j + 1)) * ϖ ^ j) + ϖ ^ N * r) =
            ϖ * ((∑ j ∈ Finset.range N, kO (d (j + 1)) * ϖ ^ j) + ϖ ^ N * s) := by
          have h1 : ∀ f : ℕ → K, ∀ x : O,
              (∑ j ∈ Finset.range (N + 1), kO (f j) * ϖ ^ j) + ϖ ^ (N + 1) * x =
              kO (f 0) + ϖ * ((∑ j ∈ Finset.range N, kO (f (j + 1)) * ϖ ^ j) + ϖ ^ N * x) := by
            intro f x
            rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm (∑ j ∈ Finset.range N, _),
              add_assoc, mul_add, Finset.mul_sum, ← mul_assoc, pow_succ']
            congr 2
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [h1 c r, h1 d s, h0] at heq
          exact add_left_cancel heq
        exact ih (fun j ↦ c (j + 1)) (fun j ↦ d (j + 1)) r s
          (mul_left_cancel₀ hϖ.ne_zero hcancel) k (Nat.lt_of_succ_lt_succ hk)
  let toPSFun : O → PowerSeries K := fun a ↦ PowerSeries.mk fun n ↦ res (step n a)
  have hcoeff_eq : ∀ (a : O) (N : ℕ) (c : ℕ → K) (r : O),
      a = (∑ k ∈ Finset.range N, kO (c k) * ϖ ^ k) + ϖ ^ N * r →
      ∀ k < N, PowerSeries.coeff k (toPSFun a) = c k := by
    intro a N c r ha k hk
    rw [PowerSeries.coeff_mk]
    exact huniq N (fun j ↦ res (step j a)) c (step N a) r ((hexpand N a).symm.trans ha) k hk
  let ι : O →+* PowerSeries K :=
    { toFun := toPSFun
      map_one' := by
        ext n
        have h1 : (1 : O) = (∑ k ∈ Finset.range (n + 1),
            kO (PowerSeries.coeff k (1 : PowerSeries K)) * ϖ ^ k) + ϖ ^ (n + 1) * 0 := by
          rw [Finset.sum_range_succ', mul_zero, add_zero, pow_zero, mul_one,
            PowerSeries.coeff_zero_eq_constantCoeff, map_one, map_one]
          have h0 : ∀ j ∈ Finset.range n,
              kO (PowerSeries.coeff (j + 1) (1 : PowerSeries K)) * ϖ ^ (j + 1) = 0 := by
            intro j _; simp [PowerSeries.coeff_one]
          rw [Finset.sum_eq_zero h0, zero_add]
        exact hcoeff_eq 1 (n + 1) (fun k ↦ PowerSeries.coeff k 1) 0 h1 n (Nat.lt_succ_self n)
      map_zero' := by
        ext n
        have h0 : (0 : O) = (∑ k ∈ Finset.range (n + 1), kO (0 : K) * ϖ ^ k) +
            ϖ ^ (n + 1) * 0 := by simp
        simpa using hcoeff_eq 0 (n + 1) (fun _ ↦ 0) 0 h0 n (Nat.lt_succ_self n)
      map_add' := fun a b ↦ by
        ext n
        have hab : a + b = (∑ k ∈ Finset.range (n + 1),
            kO (PowerSeries.coeff k (toPSFun a) + PowerSeries.coeff k (toPSFun b)) * ϖ ^ k) +
            ϖ ^ (n + 1) * (step (n + 1) a + step (n + 1) b) := by
          have hsum :
              (∑ k ∈ Finset.range (n + 1), kO (res (step k a)) * ϖ ^ k) +
              (∑ k ∈ Finset.range (n + 1), kO (res (step k b)) * ϖ ^ k) =
              ∑ k ∈ Finset.range (n + 1),
                kO (PowerSeries.coeff k (toPSFun a) + PowerSeries.coeff k (toPSFun b)) * ϖ ^ k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [toPSFun, PowerSeries.coeff_mk, map_add, add_mul]
          calc
            a + b = ((∑ k ∈ Finset.range (n + 1), kO (res (step k a)) * ϖ ^ k) +
                  ϖ ^ (n + 1) * step (n + 1) a) +
                ((∑ k ∈ Finset.range (n + 1), kO (res (step k b)) * ϖ ^ k) +
                  ϖ ^ (n + 1) * step (n + 1) b) := by
              rw [← hexpand (n + 1) a, ← hexpand (n + 1) b]
            _ = ((∑ k ∈ Finset.range (n + 1), kO (res (step k a)) * ϖ ^ k) +
                  (∑ k ∈ Finset.range (n + 1), kO (res (step k b)) * ϖ ^ k)) +
                ϖ ^ (n + 1) * (step (n + 1) a + step (n + 1) b) := by ring
            _ = _ := by rw [hsum]
        rw [map_add]
        exact hcoeff_eq (a + b) (n + 1) _ _ hab n (Nat.lt_succ_self n)
      map_mul' := fun a b ↦ by
        ext n
        let N := n + 1
        let A := ∑ i ∈ Finset.range N, kO (PowerSeries.coeff i (toPSFun a)) * ϖ ^ i
        let B := ∑ j ∈ Finset.range N, kO (PowerSeries.coeff j (toPSFun b)) * ϖ ^ j
        have ha : a = A + ϖ ^ N * step N a := by simpa [A, toPSFun] using hexpand N a
        have hb : b = B + ϖ ^ N * step N b := by simpa [B, toPSFun] using hexpand N b
        have hAB : ∃ r' : O,
            A * B = (∑ k ∈ Finset.range N,
              kO (PowerSeries.coeff k (toPSFun a * toPSFun b)) * ϖ ^ k) + ϖ ^ N * r' := by
          have hprod : A * B = ∑ x ∈ Finset.range N ×ˢ Finset.range N,
              kO (PowerSeries.coeff x.1 (toPSFun a) * PowerSeries.coeff x.2 (toPSFun b)) *
                ϖ ^ (x.1 + x.2) := by
            rw [Finset.sum_mul_sum, Finset.sum_product]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, pow_add]; ring
          rw [hprod]
          let S_lo := (Finset.range N ×ˢ Finset.range N).filter (fun x : ℕ × ℕ ↦ x.1 + x.2 < N)
          let S_hi := (Finset.range N ×ˢ Finset.range N).filter (fun x : ℕ × ℕ ↦ ¬ (x.1 + x.2 < N))
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
            (fun x : ℕ × ℕ ↦ x.1 + x.2 < N)]
          have hlo : ∑ x ∈ S_lo,
              kO (PowerSeries.coeff x.1 (toPSFun a) * PowerSeries.coeff x.2 (toPSFun b)) *
                ϖ ^ (x.1 + x.2) =
              ∑ k ∈ Finset.range N, kO (PowerSeries.coeff k (toPSFun a * toPSFun b)) * ϖ ^ k := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ ↦ x.1 + x.2)
              (t := Finset.range N) (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
            refine Finset.sum_nbij id ?_ ?_ ?_ ?_
            · intro x hx
              exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
            · intro _ _ _ _ h; exact h
            · intro x hx
              have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
              have hk' : k < N := Finset.mem_range.mp hk
              refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                  Finset.mem_range.mpr (by omega)⟩, by omega⟩, hsum⟩, rfl⟩
            · intro x hx
              dsimp only [id]
              rw [(Finset.mem_filter.mp hx).2]
          have hhi : ∃ r' : O, ∑ x ∈ S_hi,
              kO (PowerSeries.coeff x.1 (toPSFun a) * PowerSeries.coeff x.2 (toPSFun b)) *
                ϖ ^ (x.1 + x.2) = ϖ ^ N * r' := by
            refine ⟨∑ x ∈ S_hi, kO (PowerSeries.coeff x.1 (toPSFun a) *
              PowerSeries.coeff x.2 (toPSFun b)) * ϖ ^ (x.1 + x.2 - N), ?_⟩
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hge : N ≤ x.1 + x.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
            rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le hge]
          obtain ⟨r', hr'⟩ := hhi
          exact ⟨r', by rw [hlo, hr']⟩
        obtain ⟨r', hr'⟩ := hAB
        have hab : a * b = (∑ k ∈ Finset.range N,
            kO (PowerSeries.coeff k (toPSFun a * toPSFun b)) * ϖ ^ k) +
            ϖ ^ N * (r' + A * step N b + B * step N a + ϖ ^ N * step N a * step N b) := by
          calc
            a * b = (A + ϖ ^ N * step N a) * (B + ϖ ^ N * step N b) := by rw [← ha, ← hb]
            _ = A * B + ϖ ^ N *
                  (A * step N b + B * step N a + ϖ ^ N * step N a * step N b) := by ring
            _ = _ := by rw [hr']; ring
        exact hcoeff_eq (a * b) N _ _ hab n (Nat.lt_succ_self n) }
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hdvd : ∀ N : ℕ, ϖ ^ N ∣ a := by
      intro N
      have h0 : ∀ k ∈ Finset.range N, res (step k a) = 0 := fun k _ ↦ by
        have hk := congrArg (PowerSeries.coeff k) ha
        simpa [ι, toPSFun] using hk
      have heq := hexpand N a
      have hsum0 : ∑ k ∈ Finset.range N, kO (res (step k a)) * ϖ ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [h0 k hk, map_zero, zero_mul]
      rw [hsum0, zero_add] at heq
      exact ⟨step N a, heq⟩
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    have hpow : ϖ ^ (m + 1) ∣ ϖ ^ m := by
      have h1 := hdvd (m + 1)
      rw [hu] at h1
      exact (Units.isUnit u).dvd_mul_left.mp h1
    obtain ⟨q, hq⟩ := hpow
    have h1 : ϖ ^ m * 1 = ϖ ^ m * (ϖ * q) := by
      calc ϖ ^ m * 1 = ϖ ^ m := mul_one _
        _ = ϖ ^ (m + 1) * q := hq
        _ = ϖ ^ m * (ϖ * q) := by rw [pow_succ]; ring
    have hunit : IsUnit ϖ :=
      isUnit_iff_exists_inv.mpr ⟨q, (mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero) h1).symm⟩
    exact hϖ.not_isUnit hunit
  have hι_kO : ∀ c : K, ι (kO c) = PowerSeries.C c := fun c ↦ by
    ext n
    have hc : kO c = (∑ k ∈ Finset.range (n + 1),
        kO (PowerSeries.coeff k (PowerSeries.C c)) * ϖ ^ k) + ϖ ^ (n + 1) * 0 := by
      rw [Finset.sum_range_succ', mul_zero, add_zero, pow_zero, mul_one,
        PowerSeries.coeff_zero_C]
      have h0 : ∀ j ∈ Finset.range n,
          kO (PowerSeries.coeff (j + 1) (PowerSeries.C c)) * ϖ ^ (j + 1) = 0 := by
        intro j _; simp
      rw [Finset.sum_eq_zero h0, zero_add]
    exact hcoeff_eq (kO c) (n + 1) _ 0 hc n (Nat.lt_succ_self n)
  have hι_ϖ : ι ϖ = PowerSeries.X := by
    ext n
    have hX : ϖ = (∑ k ∈ Finset.range (n + 2),
        kO (PowerSeries.coeff k (PowerSeries.X : PowerSeries K)) * ϖ ^ k) + ϖ ^ (n + 2) * 0 := by
      rw [mul_zero, add_zero, Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : ∀ j ∈ Finset.range n,
          kO (PowerSeries.coeff (j + 2) (PowerSeries.X : PowerSeries K)) * ϖ ^ (j + 2) = 0 := by
        intro j _; simp [PowerSeries.coeff_X]
      rw [Finset.sum_eq_zero h0, zero_add]
      simp [PowerSeries.coeff_X]
    exact hcoeff_eq ϖ (n + 2) _ 0 hX n (by omega)
  exact ⟨ι, hι_inj, hι_kO, hι_ϖ⟩

/-- If `f : K →+* F` is a homomorphism from an algebraically closed field `K` to a field `F`
whose image has finite codimension (`F` is finite-dimensional over `K`), then `f` is surjective. -/
private theorem surjective_of_finite_algClosed {K F : Type u} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] [FiniteDimensional K F] : Function.Surjective (algebraMap K F) := by
  intro y
  have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  let p := minpoly K y
  have hdeg : p.degree ≠ 0 := by
    have hpos := minpoly.natDegree_pos hy
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hy)]
    exact_mod_cast hpos.ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hdeg
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
  have hnotu : ¬ IsUnit (Polynomial.X - Polynomial.C c) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 := Polynomial.natDegree_X_sub_C c
    omega
  have hqu : IsUnit q := ((minpoly.irreducible hy).isUnit_or_isUnit hq).resolve_left hnotu
  have hq0 : Polynomial.aeval y q ≠ 0 := by
    intro h0
    obtain ⟨u, rfl⟩ := hqu
    have : (Polynomial.aeval y (u : Polynomial K)) *
        (Polynomial.aeval y ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have heval : (y - algebraMap K F c) * Polynomial.aeval y q = 0 := by
    have h0 : Polynomial.aeval y p = 0 := minpoly.aeval K y
    rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    exact h0
  exact ⟨c, (sub_eq_zero.mp ((mul_eq_zero.mp heval).resolve_right hq0)).symm⟩

/-- Helper: if `O` is a finite `PowerSeries K`-algebra and a local ring whose maximal ideal
contracts to `(X)`, then `K → ResidueField O` is surjective when `K` is algebraically closed. -/
private theorem residue_surjective_of_finite_powerSeries {K O : Type u} [Field K] [IsAlgClosed K]
    [CommRing O] [IsLocalRing O] [Algebra (PowerSeries K) O] [Module.Finite (PowerSeries K) O]
    (hXmem : algebraMap (PowerSeries K) O PowerSeries.X ∈ IsLocalRing.maximalIdeal O) :
    Function.Surjective
      ((IsLocalRing.residue O).comp ((algebraMap (PowerSeries K) O).comp PowerSeries.C)) := by
  classical
  let kO : K →+* O := (algebraMap (PowerSeries K) O).comp PowerSeries.C
  let _ : Algebra K (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp kO).toAlgebra
  have _ : FiniteDimensional K (IsLocalRing.ResidueField O) := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := PowerSeries K) (M := O)
    refine Module.Finite.of_fg_top ⟨S.image (IsLocalRing.residue O), ?_⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hx : x ∈ Submodule.span (PowerSeries K) (S : Set O) := by rw [hS]; trivial
    refine Submodule.span_induction (p := fun z _ ↦ IsLocalRing.residue O z ∈
        Submodule.span K ((S.image (IsLocalRing.residue O) : Finset _) : Set _)) ?_ ?_ ?_ ?_ hx
    · intro s hs
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro r z _ hz
      have hrc : IsLocalRing.residue O (algebraMap (PowerSeries K) O r) =
          algebraMap K (IsLocalRing.ResidueField O) (PowerSeries.constantCoeff r) := by
        rw [← sub_eq_zero]
        have hC : algebraMap K (IsLocalRing.ResidueField O) (PowerSeries.constantCoeff r) =
            IsLocalRing.residue O (algebraMap (PowerSeries K) O
              (PowerSeries.C (PowerSeries.constantCoeff r))) := rfl
        rw [hC, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        obtain ⟨s, hs⟩ : PowerSeries.X ∣ (r - PowerSeries.C (PowerSeries.constantCoeff r)) := by
          rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
        rw [← map_sub, hs, map_mul]
        exact Ideal.mul_mem_right _ (IsLocalRing.maximalIdeal O) hXmem
      have hsmul : IsLocalRing.residue O (r • z) =
          (PowerSeries.constantCoeff r) • IsLocalRing.residue O z := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hrc]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hz
  exact surjective_of_finite_algClosed (K := K) (F := IsLocalRing.ResidueField O)

/-- Helper: if `O` is a Dedekind domain and a local ring whose maximal ideal is nonzero, then `O`
is a discrete valuation ring. -/
private theorem isDiscreteValuationRing_of_dedekind_local {O : Type u} [CommRing O]
    [IsDedekindDomain O] [IsLocalRing O] (h𝔪 : IsLocalRing.maximalIdeal O ≠ ⊥) :
    IsDiscreteValuationRing O := by
  let 𝔪 := IsLocalRing.maximalIdeal O
  let locEquiv : Localization.AtPrime 𝔪 ≃+* O :=
    (IsLocalization.atUnits O 𝔪.primeCompl (S := Localization.AtPrime 𝔪)
      (fun s hs ↦ IsLocalRing.notMem_maximalIdeal.mp hs)).toRingEquiv.symm
  have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔪) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O h𝔪 _
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing locEquiv

/-- Helper: evaluating a polynomial over `PowerSeries K` at `a` modulo a maximal ideal `𝔪` of `O`
containing `X` and `a - kO c`. -/
private theorem eval_map_constantCoeff_eq_zero_of_sub_mem {K O : Type u} [Field K] [CommRing O]
    [Algebra (PowerSeries K) O] {𝔪 : Ideal O} (h𝔪 : 𝔪.IsMaximal)
    (hXmem : algebraMap (PowerSeries K) O PowerSeries.X ∈ 𝔪)
    {p₀ : Polynomial (PowerSeries K)} (hp₀_monic : p₀.Monic)
    {a : O} (hp₀_evalO : Polynomial.eval₂ (algebraMap (PowerSeries K) O) a p₀ = 0)
    {c : K} (hmem : a - algebraMap (PowerSeries K) O (PowerSeries.C c) ∈ 𝔪) :
    (p₀.map PowerSeries.constantCoeff).eval c = 0 := by
  let kO : K →+* O := (algebraMap (PowerSeries K) O).comp PowerSeries.C
  let qmap : O →+* O ⧸ 𝔪 := Ideal.Quotient.mk 𝔪
  have _ : Nontrivial (O ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.mpr h𝔪.ne_top
  have hfactor : ∀ r : PowerSeries K, qmap (algebraMap (PowerSeries K) O r) =
      qmap (kO (PowerSeries.constantCoeff r)) := by
    intro r
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨s, hs⟩ : PowerSeries.X ∣ (r - PowerSeries.C (PowerSeries.constantCoeff r)) := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    have hsub : algebraMap (PowerSeries K) O r - kO (PowerSeries.constantCoeff r) =
        algebraMap (PowerSeries K) O PowerSeries.X * algebraMap (PowerSeries K) O s := by
      change algebraMap (PowerSeries K) O r -
          algebraMap (PowerSeries K) O (PowerSeries.C (PowerSeries.constantCoeff r)) = _
      rw [← map_sub, hs, map_mul]
    rw [hsub]
    exact Ideal.mul_mem_right _ 𝔪 hXmem
  have ha_eq : qmap a = qmap (kO c) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have h0 : qmap (Polynomial.eval₂ (algebraMap (PowerSeries K) O) a p₀) = 0 := by
    rw [hp₀_evalO, map_zero]
  have hcomp : qmap (Polynomial.eval₂ (algebraMap (PowerSeries K) O) a p₀) =
      (qmap.comp kO) ((p₀.map PowerSeries.constantCoeff).eval c) := by
    rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range, map_sum]
    have hdeg : (p₀.map PowerSeries.constantCoeff).natDegree = p₀.natDegree :=
      hp₀_monic.natDegree_map _
    rw [hdeg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, ha_eq, hfactor, Polynomial.coeff_map]
    simp [RingHom.comp_apply, map_mul, map_pow]
  rw [hcomp] at h0
  exact (qmap.comp kO).injective (by rw [h0, map_zero])

/-- **Embedding of a finite separable extension of `K⸨X⸩` into `K⸨X⸩`**:
when `K` is algebraically closed and `M / K⸨X⸩` is finite separable, `M` embeds over `K` into
`K⸨X⸩` sending `X` to `u₀ * X ^ e` for some `e ≥ 1` and `u₀ : K⟦X⟧ˣ`. -/
private theorem exists_laurentSeries_embedding_of_separable {K M : Type u} [Field K] [IsAlgClosed K]
    [Field M] [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M]
    [Algebra.IsSeparable (LaurentSeries K) M] :
    ∃ (e : ℕ) (_ : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (ψ : M →+* LaurentSeries K),
      (∀ c : K, ψ (algebraMap (LaurentSeries K) M (HahnSeries.C c)) = HahnSeries.C c) ∧
      ψ (algebraMap (LaurentSeries K) M (HahnSeries.single 1 1)) =
        HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e) := by
  classical
  let _ : Algebra (PowerSeries K) M :=
    RingHom.toAlgebra ((algebraMap (LaurentSeries K) M).comp
      (algebraMap (PowerSeries K) (LaurentSeries K)))
  have _ : IsScalarTower (PowerSeries K) (LaurentSeries K) M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let O := integralClosure (PowerSeries K) M
  have _ : Module.Finite (PowerSeries K) O :=
    IsIntegralClosure.finite (PowerSeries K) (LaurentSeries K) M O
  have _ : IsDedekindDomain O :=
    IsIntegralClosure.isDedekindDomain (PowerSeries K) (LaurentSeries K) M O
  have hfracO : IsFractionRing O M :=
    IsIntegralClosure.isFractionRing_of_finite_extension (PowerSeries K) (LaurentSeries K) M O
  have hRL_inj : Function.Injective (algebraMap (PowerSeries K) (LaurentSeries K)) := by
    rw [LaurentSeries.coe_algebraMap]
    exact HahnSeries.ofPowerSeries_injective
  have hRM_inj : Function.Injective (algebraMap (PowerSeries K) M) :=
    (algebraMap (LaurentSeries K) M).injective.comp hRL_inj
  have hRO_inj : Function.Injective (algebraMap (PowerSeries K) O) := fun a b hab ↦
    hRM_inj (congrArg Subtype.val hab)
  have _ : FaithfulSMul (PowerSeries K) O := (faithfulSMul_iff_algebraMap_injective _ _).mpr hRO_inj
  have _ : Algebra.IsIntegral (PowerSeries K) O :=
    Algebra.isIntegral_def.mpr fun x ↦
      (isIntegral_algebraMap_iff (A := O) (B := M)).mp x.2
  have hX_not_unit_R : ¬ IsUnit (PowerSeries.X : PowerSeries K) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have hX_not_unit_O : ¬ IsUnit (algebraMap (PowerSeries K) O PowerSeries.X) := by
    intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    have hXne : algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X ≠ 0 := fun h0 ↦
      PowerSeries.X_ne_zero (hRL_inj (by rw [h0, map_zero]))
    have hinv_int : IsIntegral (PowerSeries K)
        (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X)⁻¹ := by
      have hyeq : (y : M) = algebraMap (LaurentSeries K) M
          (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X)⁻¹ := by
        have h1 : algebraMap (LaurentSeries K) M
            (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X) * (y : M) = 1 := by
          have := congrArg (algebraMap O M) hy
          change algebraMap (PowerSeries K) M PowerSeries.X * (y : M) = 1 at this
          exact this
        have hXneM : algebraMap (LaurentSeries K) M
            (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X) ≠ 0 :=
          (map_ne_zero (algebraMap (LaurentSeries K) M)).mpr hXne
        calc
          (y : M) = (algebraMap (LaurentSeries K) M
              (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X))⁻¹ *
              (algebraMap (LaurentSeries K) M
                (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X) * (y : M)) := by
            rw [inv_mul_cancel_left₀ hXneM]
          _ = (algebraMap (LaurentSeries K) M
              (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X))⁻¹ := by
            rw [h1, mul_one]
          _ = algebraMap (LaurentSeries K) M
              (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X)⁻¹ :=
            (map_inv₀ _ _).symm
      exact (isIntegral_algebraMap_iff (A := LaurentSeries K) (B := M)).mp (hyeq ▸ y.2)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hinv_int
    have hXr : PowerSeries.X * r = 1 := by
      apply hRL_inj
      rw [map_mul, map_one, hr, mul_inv_cancel₀ hXne]
    exact hX_not_unit_R (isUnit_iff_exists_inv.mpr ⟨r, hXr⟩)
  have hXO_ne : algebraMap (PowerSeries K) O PowerSeries.X ≠ 0 := fun h0 ↦
    PowerSeries.X_ne_zero (hRO_inj (by rw [h0, map_zero]))
  have hX_mem_maxR :
      (PowerSeries.X : PowerSeries K) ∈ IsLocalRing.maximalIdeal (PowerSeries K) := by
    rw [IsLocalRing.mem_maximalIdeal]
    exact hX_not_unit_R
  have hcomap_X : ∀ 𝔪 : Ideal O, 𝔪.IsMaximal →
      𝔪.comap (algebraMap (PowerSeries K) O) = IsLocalRing.maximalIdeal (PowerSeries K) := by
    intro 𝔪 h𝔪
    have hprime : (𝔪.comap (algebraMap (PowerSeries K) O)).IsPrime := Ideal.IsPrime.comap _
    have hne0 : 𝔪.comap (algebraMap (PowerSeries K) O) ≠ ⊥ := by
      intro hbot
      have h𝔪0 : 𝔪 = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := PowerSeries K) hbot
      have hbot_max : (⊥ : Ideal O).IsMaximal := h𝔪0 ▸ h𝔪
      have hspan_ne : Ideal.span {algebraMap (PowerSeries K) O PowerSeries.X} ≠ ⊥ := by
        intro h0
        have hmem : algebraMap (PowerSeries K) O PowerSeries.X ∈ (⊥ : Ideal O) :=
          h0 ▸ Ideal.subset_span (Set.mem_singleton _)
        exact hXO_ne (Ideal.mem_bot.mp hmem)
      have hspan_top : Ideal.span {algebraMap (PowerSeries K) O PowerSeries.X} = ⊤ :=
        hbot_max.1.2 _ (bot_lt_iff_ne_bot.mpr hspan_ne)
      have h1mem : (1 : O) ∈ Ideal.span {algebraMap (PowerSeries K) O PowerSeries.X} := by
        rw [hspan_top]; trivial
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h1mem
      exact hX_not_unit_O (isUnit_iff_exists_inv.mpr ⟨y, hy.symm⟩)
    exact IsLocalRing.eq_maximalIdeal (hprime.isMaximal hne0)
  let kO : K →+* O := (algebraMap (PowerSeries K) O).comp PowerSeries.C
  have huniq_max : ∀ 𝔪₁ 𝔪₂ : Ideal O, 𝔪₁.IsMaximal → 𝔪₂.IsMaximal → 𝔪₁ = 𝔪₂ := by
    intro 𝔪₁ 𝔪₂ h₁ h₂
    by_contra hne
    have hcop : 𝔪₁ ⊔ 𝔪₂ = ⊤ := h₁.coprime_of_ne h₂ hne
    have h1mem : (1 : O) ∈ 𝔪₁ ⊔ 𝔪₂ := by rw [hcop]; trivial
    obtain ⟨a, ha₁, b, hb₂, hab⟩ := Submodule.mem_sup.mp h1mem
    have ha_int : IsIntegral (PowerSeries K) (a : M) := a.2
    let p₀ : Polynomial (PowerSeries K) := minpoly (PowerSeries K) (a : M)
    have hp₀_monic : p₀.Monic := minpoly.monic ha_int
    have hp₀_eq : p₀.map (algebraMap (PowerSeries K) (LaurentSeries K)) =
        minpoly (LaurentSeries K) (a : M) :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' (LaurentSeries K) ha_int).symm
    have hp₀_irr : Irreducible (p₀.map (algebraMap (PowerSeries K) (LaurentSeries K))) := by
      rw [hp₀_eq]
      exact minpoly.irreducible ha_int.tower_top
    have hp₀_evalO : Polynomial.eval₂ (algebraMap (PowerSeries K) O) a p₀ = 0 := by
      apply Subtype.val_injective
      change (algebraMap O M) (Polynomial.eval₂ (algebraMap (PowerSeries K) O) a p₀) = 0
      rw [Polynomial.hom_eval₂]
      exact minpoly.aeval (PowerSeries K) (a : M)
    let pbar : Polynomial K := p₀.map PowerSeries.constantCoeff
    have hpbar_monic : pbar.Monic := hp₀_monic.map _
    have hX₁ : algebraMap (PowerSeries K) O PowerSeries.X ∈ 𝔪₁ := by
      have : PowerSeries.X ∈ 𝔪₁.comap (algebraMap (PowerSeries K) O) := by
        rw [hcomap_X 𝔪₁ h₁]; exact hX_mem_maxR
      exact this
    have hX₂ : algebraMap (PowerSeries K) O PowerSeries.X ∈ 𝔪₂ := by
      have : PowerSeries.X ∈ 𝔪₂.comap (algebraMap (PowerSeries K) O) := by
        rw [hcomap_X 𝔪₂ h₂]; exact hX_mem_maxR
      exact this
    have hroot0 : pbar.eval 0 = 0 :=
      eval_map_constantCoeff_eq_zero_of_sub_mem h₁ hX₁ hp₀_monic hp₀_evalO (by simpa using ha₁)
    have hroot1 : pbar.eval 1 = 0 :=
      eval_map_constantCoeff_eq_zero_of_sub_mem h₂ hX₂ hp₀_monic hp₀_evalO (by
        have hsub : a - algebraMap (PowerSeries K) O (PowerSeries.C 1) = -b := by
          rw [map_one, map_one]; linear_combination hab
        rw [hsub]
        exact 𝔪₂.neg_mem hb₂)
    have hpbar_ne : pbar ≠ 0 := hpbar_monic.ne_zero
    obtain ⟨q, hq_eq, hq_ndvd⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pbar hpbar_ne (0 : K)
    let r : ℕ := pbar.rootMultiplicity 0
    have hr_pos : 1 ≤ r := (Polynomial.rootMultiplicity_pos hpbar_ne).mpr hroot0
    have hXr_eq : (Polynomial.X - Polynomial.C (0 : K)) ^ r = Polynomial.X ^ r := by simp
    rw [hXr_eq] at hq_eq
    have hq_monic : q.Monic :=
      (Polynomial.monic_X_pow r).of_mul_monic_left (hq_eq ▸ hpbar_monic)
    have hq_eval1 : q.eval 1 = 0 := by
      have h1 := congrArg (Polynomial.eval (1 : K)) hq_eq
      simp only [hroot1, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
        one_mul] at h1
      exact h1.symm
    have hq_deg : 1 ≤ q.natDegree := by
      by_contra hlt
      have h0 : q.natDegree = 0 := by omega
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic h0
      rw [hq1, Polynomial.eval_one] at hq_eval1
      exact one_ne_zero hq_eval1
    have hcop_pq : IsCoprime (Polynomial.X ^ r : Polynomial K) q :=
      IsCoprime.pow_left ((Polynomial.prime_X.coprime_iff_not_dvd).mpr (by simpa using hq_ndvd))
    obtain ⟨G, H, hG_monic, hH_monic, hG_map, hH_map, hGH⟩ :=
      Polynomial.Monic.exists_monic_mul_eq_of_isCoprime hp₀_monic
        (Polynomial.monic_X_pow r) hcop_pq hq_eq
    have hG_deg : (G.map (algebraMap (PowerSeries K) (LaurentSeries K))).natDegree = r := by
      rw [hG_monic.natDegree_map, ← hG_monic.natDegree_map PowerSeries.constantCoeff, hG_map,
        Polynomial.natDegree_X_pow]
    have hH_deg :
        (H.map (algebraMap (PowerSeries K) (LaurentSeries K))).natDegree = q.natDegree := by
      rw [hH_monic.natDegree_map, ← hH_monic.natDegree_map PowerSeries.constantCoeff, hH_map]
    have hfact : p₀.map (algebraMap (PowerSeries K) (LaurentSeries K)) =
        G.map (algebraMap (PowerSeries K) (LaurentSeries K)) *
          H.map (algebraMap (PowerSeries K) (LaurentSeries K)) := by
      rw [← hGH, Polynomial.map_mul]
    rcases hp₀_irr.isUnit_or_isUnit hfact with hGu | hHu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hGu; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hHu; omega
  obtain ⟨𝔪₀, h𝔪₀⟩ := Ideal.exists_maximal O
  have _ : IsLocalRing O :=
    IsLocalRing.of_unique_max_ideal ⟨𝔪₀, h𝔪₀, fun J hJ ↦ huniq_max J 𝔪₀ hJ h𝔪₀⟩
  have hXmem : algebraMap (PowerSeries K) O PowerSeries.X ∈ IsLocalRing.maximalIdeal O := by
    have : PowerSeries.X ∈
        (IsLocalRing.maximalIdeal O).comap (algebraMap (PowerSeries K) O) := by
      rw [hcomap_X (IsLocalRing.maximalIdeal O) (IsLocalRing.maximalIdeal.isMaximal O)]
      exact hX_mem_maxR
    exact this
  have h𝔪_ne_bot : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h0
    have hmem := hXmem
    rw [h0, Ideal.mem_bot] at hmem
    exact hXO_ne hmem
  have _ : IsDiscreteValuationRing O := isDiscreteValuationRing_of_dedekind_local h𝔪_ne_bot
  have hres_surj : Function.Surjective ((IsLocalRing.residue O).comp kO) :=
    residue_surjective_of_finite_powerSeries hXmem
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨ι, hι_inj, hι_kO, hι_ϖ⟩ := exists_dvr_toPowerSeries_ringHom kO hres_surj hϖ
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hXO_ne hϖ
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, mul_one] at hu
    exact hX_not_unit_O (hu ▸ u.isUnit)
  let u₀ : (PowerSeries K)ˣ := Units.map ι.toMonoidHom u
  let ιL : O →+* LaurentSeries K := (HahnSeries.ofPowerSeries ℤ K).comp ι
  have hιL_inj : Function.Injective ιL :=
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp hι_inj
  have _ : IsFractionRing O M := hfracO
  let ψ : M →+* LaurentSeries K := IsLocalization.lift (M := nonZeroDivisors O) (g := ιL) fun s ↦
    isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors ιL hιL_inj s.2)
  refine ⟨e, he_pos, u₀, ψ, ?_, ?_⟩
  · intro c
    have hc : algebraMap (LaurentSeries K) M (HahnSeries.C c) = algebraMap O M (kO c) := by
      have hCeq : (HahnSeries.C c : LaurentSeries K) =
          algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c) := by
        rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]
      rw [hCeq]
      change algebraMap (LaurentSeries K) M (algebraMap (PowerSeries K) (LaurentSeries K)
        (PowerSeries.C c)) = algebraMap O M (algebraMap (PowerSeries K) O (PowerSeries.C c))
      rw [← IsScalarTower.algebraMap_apply (PowerSeries K) (LaurentSeries K) M,
        ← IsScalarTower.algebraMap_apply (PowerSeries K) O M]
    rw [hc, IsLocalization.lift_eq]
    change HahnSeries.ofPowerSeries ℤ K (ι (kO c)) = HahnSeries.C c
    rw [hι_kO]
    exact HahnSeries.ofPowerSeries_C c
  · have hXeq : algebraMap (LaurentSeries K) M (HahnSeries.single 1 1) =
        algebraMap O M (algebraMap (PowerSeries K) O PowerSeries.X) := by
      have h1 : (HahnSeries.single 1 (1 : K) : LaurentSeries K) =
          algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X := by
        rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
      rw [h1, ← IsScalarTower.algebraMap_apply (PowerSeries K) (LaurentSeries K) M,
        ← IsScalarTower.algebraMap_apply (PowerSeries K) O M]
    rw [hXeq, IsLocalization.lift_eq]
    change HahnSeries.ofPowerSeries ℤ K (ι (algebraMap (PowerSeries K) O PowerSeries.X)) =
      HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e)
    rw [hu, map_mul, map_pow, hι_ϖ]
    rfl

/-- **Embedding of any finite extension of `K⸨X⸩` into `K⸨X⸩`**:
for any algebraically closed field `K` (of arbitrary characteristic) and any finite field
extension `M / K⸨X⸩`, there exist `e ≥ 1`, a unit `u₀ : K⟦X⟧ˣ`, and a ring homomorphism
`ψ : M →+* K⸨X⸩` fixing `K` and sending `X` to `u₀ * X ^ e`. -/
theorem exists_laurentSeries_embedding_of_finite {K M : Type u} [Field K] [IsAlgClosed K]
    [Field M] [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M] :
    ∃ (e : ℕ) (_ : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (ψ : M →+* LaurentSeries K),
      (∀ c : K, ψ (algebraMap (LaurentSeries K) M (HahnSeries.C c)) = HahnSeries.C c) ∧
      ψ (algebraMap (LaurentSeries K) M (HahnSeries.single 1 1)) =
        HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e) := by
  classical
  let Msep := separableClosure (LaurentSeries K) M
  have _ : FiniteDimensional (LaurentSeries K) Msep :=
    Submodule.finiteDimensional_of_le (le_top : Msep.toSubmodule ≤ ⊤)
  have _ : Algebra.IsSeparable (LaurentSeries K) Msep :=
    separableClosure.isSeparable (LaurentSeries K) M
  obtain ⟨e₁, he₁, u₁, ψ₁, hψ₁_K, hψ₁_X⟩ :=
    exists_laurentSeries_embedding_of_separable (K := K) (M := Msep)
  by_cases hchar : ringChar K = 0
  · have _ : CharP K 0 := hchar ▸ ringChar.charP K
    have _ : CharZero K := CharP.charP_to_charZero K
    have hKL_inj : Function.Injective (HahnSeries.C : K →+* LaurentSeries K) :=
      RingHom.injective _
    have _ : CharZero (LaurentSeries K) := charZero_of_injective_ringHom hKL_inj
    have _ : Algebra.IsSeparable (LaurentSeries K) M := inferInstance
    have htop : Msep = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact Algebra.IsSeparable.isSeparable (LaurentSeries K) x
    let eEquiv : M ≃+* Msep :=
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm)).toRingEquiv
    refine ⟨e₁, he₁, u₁, ψ₁.comp eEquiv.toRingHom, ?_, ?_⟩
    · intro c
      have h1 : eEquiv (algebraMap (LaurentSeries K) M (HahnSeries.C c)) =
          algebraMap (LaurentSeries K) Msep (HahnSeries.C c) := Subtype.ext rfl
      change ψ₁ (eEquiv (algebraMap (LaurentSeries K) M (HahnSeries.C c))) = HahnSeries.C c
      rw [h1]
      exact hψ₁_K c
    · have h1 : eEquiv (algebraMap (LaurentSeries K) M (HahnSeries.single 1 1)) =
          algebraMap (LaurentSeries K) Msep (HahnSeries.single 1 1) := Subtype.ext rfl
      change ψ₁ (eEquiv (algebraMap (LaurentSeries K) M (HahnSeries.single 1 1))) = _
      rw [h1]
      exact hψ₁_X
  · let p := ringChar K
    have _ : CharP K p := ringChar.charP K
    have _ : NeZero p := ⟨hchar⟩
    have hp_prime : p.Prime := (CharP.char_is_prime_of_pos K p).out
    have _ : Fact p.Prime := ⟨hp_prime⟩
    have _ : CharP (LaurentSeries K) p :=
      charP_of_injective_ringHom (HahnSeries.C : K →+* LaurentSeries K).injective p
    have _ : CharP M p :=
      charP_of_injective_ringHom (algebraMap (LaurentSeries K) M).injective p
    have _ : CharP Msep p :=
      charP_of_injective_ringHom (algebraMap (LaurentSeries K) Msep).injective p
    have _ : ExpChar Msep p := ExpChar.prime hp_prime
    have _ : IsPurelyInseparable Msep M :=
      separableClosure.isPurelyInseparable (LaurentSeries K) M
    have _ : FiniteDimensional Msep M :=
      Module.Finite.of_restrictScalars_finite (LaurentSeries K) Msep M
    let b := Module.finBasis Msep M
    have hex_pow : ∀ i, ∃ r : ℕ, (b i) ^ (p ^ r) ∈ Msep := fun i ↦ by
      obtain ⟨r, c, hc⟩ := IsPurelyInseparable.pow_mem Msep p (b i)
      exact ⟨r, hc ▸ c.2⟩
    let r : ℕ := Finset.univ.sup fun i ↦ Classical.choose (hex_pow i)
    let q : ℕ := p ^ r
    have hq_pos : 1 ≤ q := Nat.one_le_pow r p hp_prime.pos
    have hpow_mem : ∀ x : M, x ^ q ∈ Msep := by
      intro x
      have hrepr := b.sum_repr x
      rw [← hrepr]
      have hsum : (∑ i, (b.repr x i) • b i) ^ q = ∑ i, ((b.repr x i) • b i) ^ q := by
        have h := map_sum (iterateFrobenius M p r) (fun i ↦ (b.repr x i) • b i) Finset.univ
        simpa only [iterateFrobenius_def, q] using h
      rw [hsum]
      refine Msep.sum_mem fun i _ ↦ ?_
      change ((b.repr x i : M) * b i) ^ q ∈ Msep
      rw [mul_pow]
      refine Msep.mul_mem (pow_mem (b.repr x i).2 q) ?_
      have hle : Classical.choose (hex_pow i) ≤ r :=
        Finset.le_sup (f := fun j ↦ Classical.choose (hex_pow j)) (Finset.mem_univ i)
      have hbi : (b i) ^ (p ^ Classical.choose (hex_pow i)) ∈ Msep :=
        Classical.choose_spec (hex_pow i)
      have hsplit : q = p ^ Classical.choose (hex_pow i) *
          p ^ (r - Classical.choose (hex_pow i)) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hsplit, pow_mul]
      exact pow_mem hbi _
    let frobK : K →+* K := iterateFrobenius K p r
    have hfrobK_apply : ∀ c : K, frobK c = c ^ q := fun c ↦ rfl
    have hfrob_bij : Function.Bijective frobK := by
      refine ⟨frobK.injective, fun c ↦ ?_⟩
      let f : Polynomial K := Polynomial.X ^ q - Polynomial.C c
      have hdeg : f.degree ≠ 0 := by
        have hnat : f.natDegree = q := by
          have h1 : (Polynomial.X ^ q : Polynomial K).natDegree = q := Polynomial.natDegree_X_pow q
          have h2 : (Polynomial.C c : Polynomial K).natDegree < q := by
            rw [Polynomial.natDegree_C]; omega
          rw [show f = Polynomial.X ^ q - Polynomial.C c from rfl,
            Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
        have hfne : f ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hnat
          omega
        rw [Polynomial.degree_eq_natDegree hfne, hnat]
        exact_mod_cast (show q ≠ 0 by omega)
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hdeg
      refine ⟨a, ?_⟩
      have h1 : a ^ q - c = 0 := by simpa [f] using ha
      rw [hfrobK_apply]
      exact sub_eq_zero.mp h1
    let σ : K ≃+* K := (RingEquiv.ofBijective frobK hfrob_bij).symm
    have hσ_pow : ∀ c : K, σ (c ^ q) = c := fun c ↦ by
      rw [← hfrobK_apply c]
      exact (RingEquiv.ofBijective frobK hfrob_bij).symm_apply_apply c
    let mapσ : LaurentSeries K →+* LaurentSeries K := laurentMap σ.toRingHom
    let powM : M →+* Msep :=
      { toFun := fun x ↦ ⟨x ^ q, hpow_mem x⟩
        map_one' := Subtype.ext (one_pow q)
        map_zero' := Subtype.ext (zero_pow (by omega))
        map_mul' := fun x y ↦ Subtype.ext (mul_pow x y q)
        map_add' := fun x y ↦ Subtype.ext (by
          change (x + y) ^ q = x ^ q + y ^ q
          have h := (iterateFrobenius M p r).map_add x y
          simpa only [iterateFrobenius_def, q] using h) }
    let ψ : M →+* LaurentSeries K := mapσ.comp (ψ₁.comp powM)
    let u₀ : (PowerSeries K)ˣ := Units.map (PowerSeries.map σ.toRingHom).toMonoidHom (u₁ ^ q)
    refine ⟨e₁ * q, Nat.mul_le_mul he₁ hq_pos, u₀, ψ, ?_, ?_⟩
    · intro c
      have hpowC : powM (algebraMap (LaurentSeries K) M (HahnSeries.C c)) =
          algebraMap (LaurentSeries K) Msep (HahnSeries.C (c ^ q)) := by
        apply Subtype.ext
        change (algebraMap (LaurentSeries K) M (HahnSeries.C c)) ^ q =
          algebraMap (LaurentSeries K) M (HahnSeries.C (c ^ q))
        rw [← map_pow, ← map_pow]
      simp only [ψ, RingHom.comp_apply, hpowC, hψ₁_K]
      ext n
      by_cases hn : n = 0
      · subst hn; simp [mapσ, HahnSeries.C, hσ_pow]
      · simp [mapσ, HahnSeries.C, hn]
    · have hpowX : powM (algebraMap (LaurentSeries K) M (HahnSeries.single 1 1)) =
          (algebraMap (LaurentSeries K) Msep (HahnSeries.single 1 1)) ^ q := Subtype.ext rfl
      simp only [ψ, RingHom.comp_apply, hpowX, map_pow, hψ₁_X]
      rw [← map_pow mapσ, ← map_pow (HahnSeries.ofPowerSeries ℤ K), mul_pow, ← pow_mul]
      rw [show mapσ = laurentMap σ.toRingHom from rfl, laurentMap_ofPowerSeries]
      congr 1
      rw [map_mul, map_pow, map_pow, PowerSeries.map_X]
      simp [u₀]

end DVREmbedding

section TwistedNode

variable {K : Type u} [Field K]

/-- A finite union of partially well-ordered subsets of `ℤ` is partially well-ordered. -/
private theorem isPWO_biUnion_finset {ι : Type*} (s : Finset ι) (f : ι → Set ℤ)
    (hf : ∀ i ∈ s, (f i).IsPWO) : (⋃ i ∈ (s : Set ι), f i).IsPWO := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Set.isPWO_empty]
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ (insert a s : Finset ι), f i) = f a ∪ ⋃ i ∈ (s : Set ι), f i := by
      ext x; simp
    simpa only [Finset.mem_coe] using
      (show (⋃ i ∈ (insert a s : Finset ι), f i).IsPWO from
        hunion ▸ (hf a (Finset.mem_insert_self a s)).union
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- For a unit `u₀ : (PowerSeries K)ˣ` and `f : (K⸨v⸩)⟦T⟧`, the `T^n`-coefficient of the
twisted series sending `v^m ↦ (u₀(T)⁻¹)^m * v^m` while fixing `T`. -/
noncomputable def twistSeriesCoeff (u₀ : (PowerSeries K)ˣ)
    (f : PowerSeries (LaurentSeries K)) (n : ℕ) : LaurentSeries K where
  coeff m :=
    ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
        (PowerSeries.coeff jj.2 f).coeff m
  isPWO_support' := by
    have hsub :
        (Function.support fun m : ℤ ↦
          ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
            PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
              (PowerSeries.coeff jj.2 f).coeff m) ⊆
        ⋃ jj ∈ (Finset.HasAntidiagonal.antidiagonal n : Set (ℕ × ℕ)),
          (PowerSeries.coeff jj.2 f).support := by
      intro m hm
      simp only [Function.mem_support, ne_eq] at hm
      by_contra hnot
      apply hm
      refine Finset.sum_eq_zero fun jj hjj ↦ ?_
      have h0 : (PowerSeries.coeff jj.2 f).coeff m = 0 := by
        by_contra hne
        exact hnot (Set.mem_biUnion (Finset.mem_coe.mpr hjj) hne)
      rw [h0, mul_zero]
    exact (isPWO_biUnion_finset _ _ fun jj _ ↦ (PowerSeries.coeff jj.2 f).isPWO_support').mono hsub

/-- Ring homomorphism `(K⸨v⸩)⟦T⟧ →+* (K⸨v⸩)⟦T⟧` sending `v^m ↦ (u₀(T)⁻¹)^m * v^m` and
fixing `K⟦T⟧`. -/
noncomputable def twistSeriesHom (u₀ : (PowerSeries K)ˣ) :
    PowerSeries (LaurentSeries K) →+* PowerSeries (LaurentSeries K) where
  toFun f := PowerSeries.mk fun n ↦ twistSeriesCoeff u₀ f n
  map_zero' := by
    ext n m
    simp [twistSeriesCoeff]
  map_one' := by
    ext n m
    simp only [PowerSeries.coeff_mk, twistSeriesCoeff, PowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      simp only [zpow_zero, Units.val_one, PowerSeries.coeff_one]
      have hterm : ∀ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
          (if jj.1 = 0 then (1 : K) else 0) *
              (if jj.2 = 0 then (1 : LaurentSeries K) else 0).coeff 0 =
            if jj = (0, 0) then 1 else 0 := by
        intro ⟨j₁, j₂⟩ _
        by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0 <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hterm]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte, HahnSeries.coeff_zero]
        refine Finset.sum_eq_zero fun ⟨j₁, j₂⟩ hjj ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
        have : (j₁, j₂) ≠ (0, 0) := by intro h; cases h; omega
        simp [this]
    · have h0 : (if n = 0 then (1 : LaurentSeries K) else 0).coeff m = 0 := by
        split_ifs <;> simp [HahnSeries.coeff_one, hm]
      rw [h0]
      refine Finset.sum_eq_zero fun ⟨j₁, j₂⟩ _ ↦ ?_
      have : (if j₂ = 0 then (1 : LaurentSeries K) else 0).coeff m = 0 := by
        split_ifs <;> simp [HahnSeries.coeff_one, hm]
      rw [this, mul_zero]
  map_add' f g := by
    ext n m
    simp only [PowerSeries.coeff_mk, map_add, HahnSeries.coeff_add, twistSeriesCoeff,
      mul_add, Finset.sum_add_distrib]
  map_mul' f g := by
    classical
    ext n m
    simp only [PowerSeries.coeff_mk, twistSeriesCoeff, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    change ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal jj.2,
            (PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g).coeff m) =
      ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal n,
        (twistSeriesCoeff u₀ f cd.1 * twistSeriesCoeff u₀ g cd.2).coeff m
    let S : Set ℤ := ⋃ j ∈ (Finset.range (n + 1) : Set ℕ), (PowerSeries.coeff j f).support
    let T : Set ℤ := ⋃ j ∈ (Finset.range (n + 1) : Set ℕ), (PowerSeries.coeff j g).support
    have hSpwo : S.IsPWO :=
      isPWO_biUnion_finset _ _ fun j _ ↦ (PowerSeries.coeff j f).isPWO_support'
    have hTpwo : T.IsPWO :=
      isPWO_biUnion_finset _ _ fun j _ ↦ (PowerSeries.coeff j g).isPWO_support'
    let Mset := Finset.antidiagonal hSpwo hTpwo m
    have hcoeff_sum_R : ∀ cd ∈ Finset.HasAntidiagonal.antidiagonal n,
        (twistSeriesCoeff u₀ f cd.1 * twistSeriesCoeff u₀ g cd.2).coeff m =
          ∑ mm ∈ Mset,
            (∑ p₁ ∈ Finset.HasAntidiagonal.antidiagonal cd.1,
              PowerSeries.coeff p₁.1 ((u₀⁻¹ ^ mm.1 : (PowerSeries K)ˣ) : PowerSeries K) *
                (PowerSeries.coeff p₁.2 f).coeff mm.1) *
            (∑ p₂ ∈ Finset.HasAntidiagonal.antidiagonal cd.2,
              PowerSeries.coeff p₂.1 ((u₀⁻¹ ^ mm.2 : (PowerSeries K)ˣ) : PowerSeries K) *
                (PowerSeries.coeff p₂.2 g).coeff mm.2) := by
      intro ⟨c, d⟩ hcd
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hcd
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_subset ?_ ?_
      · intro mm hmm
        rw [Finset.mem_antidiagonal] at hmm ⊢
        refine ⟨?_, ?_, hmm.2.2⟩
        · have h1 : (twistSeriesCoeff u₀ f c).coeff mm.1 ≠ 0 := hmm.1
          by_contra hnot
          apply h1
          change ∑ p₁ ∈ Finset.HasAntidiagonal.antidiagonal c, _ = 0
          refine Finset.sum_eq_zero fun p₁ hp₁ ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp₁
          have h0 : (PowerSeries.coeff p₁.2 f).coeff mm.1 = 0 := by
            by_contra hne
            exact hnot (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hne)
          rw [h0, mul_zero]
        · have h2 : (twistSeriesCoeff u₀ g d).coeff mm.2 ≠ 0 := hmm.2.1
          by_contra hnot
          apply h2
          change ∑ p₂ ∈ Finset.HasAntidiagonal.antidiagonal d, _ = 0
          refine Finset.sum_eq_zero fun p₂ hp₂ ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp₂
          have h0 : (PowerSeries.coeff p₂.2 g).coeff mm.2 = 0 := by
            by_contra hne
            exact hnot (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hne)
          rw [h0, mul_zero]
      · intro mm hmm hnot
        rw [Finset.mem_antidiagonal] at hmm hnot
        by_cases h1 : mm.1 ∈ (twistSeriesCoeff u₀ f c).support
        · have h2 : mm.2 ∉ (twistSeriesCoeff u₀ g d).support := fun h2 ↦
            hnot ⟨h1, h2, hmm.2.2⟩
          have h2' : (twistSeriesCoeff u₀ g d).coeff mm.2 = 0 := by
            by_contra hne; exact h2 hne
          change _ * (twistSeriesCoeff u₀ g d).coeff mm.2 = 0
          rw [h2', mul_zero]
        · have h1' : (twistSeriesCoeff u₀ f c).coeff mm.1 = 0 := by
            by_contra hne; exact h1 hne
          change (twistSeriesCoeff u₀ f c).coeff mm.1 * _ = 0
          rw [h1', zero_mul]
    have hcoeff_sum_L : ∀ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal jj.2,
          (PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g).coeff m =
            ∑ mm ∈ Mset,
              (PowerSeries.coeff ab.1 f).coeff mm.1 * (PowerSeries.coeff ab.2 g).coeff mm.2 := by
      intro jj hjj ab hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj hab
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_subset ?_ ?_
      · intro mm hmm
        rw [Finset.mem_antidiagonal] at hmm ⊢
        exact ⟨Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hmm.1,
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hmm.2.1,
          hmm.2.2⟩
      · intro mm hmm hnot
        rw [Finset.mem_antidiagonal] at hmm hnot
        by_cases h1 : mm.1 ∈ (PowerSeries.coeff ab.1 f).support
        · have h2 : mm.2 ∉ (PowerSeries.coeff ab.2 g).support := fun h2 ↦
            hnot ⟨h1, h2, hmm.2.2⟩
          have h2' : (PowerSeries.coeff ab.2 g).coeff mm.2 = 0 := by
            by_contra hne; exact h2 hne
          rw [h2', mul_zero]
        · have h1' : (PowerSeries.coeff ab.1 f).coeff mm.1 = 0 := by
            by_contra hne; exact h1 hne
          rw [h1', zero_mul]
    have hRHS :
        ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal n,
          (twistSeriesCoeff u₀ f cd.1 * twistSeriesCoeff u₀ g cd.2).coeff m =
        ∑ mm ∈ Mset,
          PowerSeries.coeff n
            ((((u₀⁻¹ ^ mm.1 : (PowerSeries K)ˣ) : PowerSeries K) *
                PowerSeries.mk fun a ↦ (PowerSeries.coeff a f).coeff mm.1) *
              (((u₀⁻¹ ^ mm.2 : (PowerSeries K)ˣ) : PowerSeries K) *
                PowerSeries.mk fun b ↦ (PowerSeries.coeff b g).coeff mm.2)) := by
      rw [Finset.sum_congr rfl hcoeff_sum_R, Finset.sum_comm]
      refine Finset.sum_congr rfl fun mm _ ↦ ?_
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun cd _ ↦ ?_
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
    have hLHS :
        ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
            (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal jj.2,
              (PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g).coeff m) =
        ∑ mm ∈ Mset,
          PowerSeries.coeff n
            (((((u₀⁻¹ ^ mm.1 : (PowerSeries K)ˣ) : PowerSeries K) *
                ((u₀⁻¹ ^ mm.2 : (PowerSeries K)ˣ) : PowerSeries K)) *
              ((PowerSeries.mk fun a ↦ (PowerSeries.coeff a f).coeff mm.1) *
                (PowerSeries.mk fun b ↦ (PowerSeries.coeff b g).coeff mm.2)))) := by
      have hstep :
          ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
            PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
              (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal jj.2,
                (PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g).coeff m) =
          ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ mm ∈ Mset,
              PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
                (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal jj.2,
                  (PowerSeries.coeff ab.1 f).coeff mm.1 *
                    (PowerSeries.coeff ab.2 g).coeff mm.2) := by
        refine Finset.sum_congr rfl fun jj hjj ↦ ?_
        rw [Finset.sum_congr rfl (hcoeff_sum_L jj hjj), Finset.sum_comm, Finset.mul_sum]
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun mm hmm ↦ ?_
      rw [Finset.mem_antidiagonal] at hmm
      have hpow : ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) =
          ((u₀⁻¹ ^ mm.1 : (PowerSeries K)ˣ) : PowerSeries K) *
            ((u₀⁻¹ ^ mm.2 : (PowerSeries K)ˣ) : PowerSeries K) := by
        rw [← hmm.2.2, zpow_add, Units.val_mul]
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun jj _ ↦ ?_
      rw [hpow]
      congr 1
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun mm _ ↦ ?_
    congr 1
    ring

/-- The twisting ring automorphism `(K⸨v⸩)⟦T⟧ ≃+* (K⸨v⸩)⟦T⟧` sending `v^m ↦ (u₀(T)⁻¹)^m * v^m`
and fixing `K⟦T⟧`. -/
noncomputable def twistSeries (u₀ : (PowerSeries K)ˣ) :
    PowerSeries (LaurentSeries K) ≃+* PowerSeries (LaurentSeries K) where
  toFun := twistSeriesHom u₀
  invFun := twistSeriesHom u₀⁻¹
  map_mul' := (twistSeriesHom u₀).map_mul
  map_add' := (twistSeriesHom u₀).map_add
  left_inv f := by
    ext n m
    have hcoeff : ∀ (v₀ : (PowerSeries K)ˣ) (g : PowerSeries (LaurentSeries K)) (k : ℕ),
        (PowerSeries.coeff k (twistSeriesHom v₀ g)).coeff m =
          PowerSeries.coeff k (((v₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
            PowerSeries.mk fun j ↦ (PowerSeries.coeff j g).coeff m) := fun v₀ g k ↦ by
      rw [PowerSeries.coeff_mul]
      simp only [twistSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        PowerSeries.coeff_mk, twistSeriesCoeff]
    rw [hcoeff u₀⁻¹ (twistSeriesHom u₀ f) n]
    have hmk : (PowerSeries.mk fun j ↦ (PowerSeries.coeff j (twistSeriesHom u₀ f)).coeff m) =
        ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
          PowerSeries.mk fun j ↦ (PowerSeries.coeff j f).coeff m := by
      ext j
      rw [PowerSeries.coeff_mk, hcoeff u₀ f j]
    rw [hmk, ← mul_assoc, ← Units.val_mul, inv_inv, ← mul_zpow, mul_inv_cancel, one_zpow,
      Units.val_one, one_mul, PowerSeries.coeff_mk]
  right_inv f := by
    ext n m
    have hcoeff : ∀ (v₀ : (PowerSeries K)ˣ) (g : PowerSeries (LaurentSeries K)) (k : ℕ),
        (PowerSeries.coeff k (twistSeriesHom v₀ g)).coeff m =
          PowerSeries.coeff k (((v₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
            PowerSeries.mk fun j ↦ (PowerSeries.coeff j g).coeff m) := fun v₀ g k ↦ by
      rw [PowerSeries.coeff_mul]
      simp only [twistSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        PowerSeries.coeff_mk, twistSeriesCoeff]
    rw [hcoeff u₀ (twistSeriesHom u₀⁻¹ f) n]
    have hmk : (PowerSeries.mk fun j ↦ (PowerSeries.coeff j (twistSeriesHom u₀⁻¹ f)).coeff m) =
        ((u₀⁻¹⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
          PowerSeries.mk fun j ↦ (PowerSeries.coeff j f).coeff m := by
      ext j
      rw [PowerSeries.coeff_mk, hcoeff u₀⁻¹ f j]
    rw [hmk, ← mul_assoc, ← Units.val_mul, inv_inv, ← mul_zpow, inv_mul_cancel, one_zpow,
      Units.val_one, one_mul, PowerSeries.coeff_mk]

/-- Coefficient formula for `twistSeries u₀`. -/
@[simp]
theorem coeff_coeff_twistSeries (u₀ : (PowerSeries K)ˣ) (f : PowerSeries (LaurentSeries K))
    (n : ℕ) (m : ℤ) :
    (PowerSeries.coeff n (twistSeries u₀ f)).coeff m =
      ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
          (PowerSeries.coeff jj.2 f).coeff m := by
  simp [twistSeries, twistSeriesHom, twistSeriesCoeff]

/-- `twistSeries u₀` fixes `K⟦T⟧` embedded via `PowerSeries.map HahnSeries.C`. -/
@[simp]
theorem twistSeries_map_C (u₀ : (PowerSeries K)ˣ) (p : PowerSeries K) :
    twistSeries u₀ (PowerSeries.map HahnSeries.C p) = PowerSeries.map HahnSeries.C p := by
  ext n m
  rw [coeff_coeff_twistSeries, PowerSeries.coeff_map]
  by_cases hm : m = 0
  · subst hm
    simp only [zpow_zero, Units.val_one, PowerSeries.coeff_one, PowerSeries.coeff_map,
      HahnSeries.C_apply, HahnSeries.coeff_single_same]
    have hterm : ∀ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
        (if jj.1 = 0 then (1 : K) else 0) * PowerSeries.coeff jj.2 p =
          if jj = (0, n) then PowerSeries.coeff n p else 0 := by
      intro ⟨j₁, j₂⟩ hjj
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
      by_cases h1 : j₁ = 0
      · subst h1
        have h2 : j₂ = n := by omega
        subst h2; simp
      · have hne : (j₁, j₂) ≠ (0, n) := by intro h; cases h; exact h1 rfl
        simp [h1, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.HasAntidiagonal.mem_antidiagonal]
  · simp only [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm]
    refine Finset.sum_eq_zero fun jj _ ↦ ?_
    simp [PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm]

/-- `twistSeries u₀` fixes `PowerSeries.X`. -/
@[simp]
theorem twistSeries_X (u₀ : (PowerSeries K)ˣ) :
    twistSeries u₀ (PowerSeries.X : PowerSeries (LaurentSeries K)) = PowerSeries.X := by
  have h := twistSeries_map_C u₀ (PowerSeries.X : PowerSeries K)
  simpa [PowerSeries.map_X] using h

/-- The `T^0`-coefficient of `twistSeries u₀ f` scales `v^m` by `(constantCoeff (u₀⁻¹ ^ m))`. -/
theorem twistSeries_constantCoeff_coeff (u₀ : (PowerSeries K)ˣ)
    (f : PowerSeries (LaurentSeries K)) (m : ℤ) :
    (PowerSeries.constantCoeff (twistSeries u₀ f)).coeff m =
      PowerSeries.constantCoeff ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
        (PowerSeries.constantCoeff f).coeff m := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_twistSeries]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- `twistSeries u₀` preserves `T`-order. -/
theorem twistSeries_order (u₀ : (PowerSeries K)ˣ) (f : PowerSeries (LaurentSeries K)) :
    (twistSeries u₀ f).order = f.order := by
  have hle : ∀ (v₀ : (PowerSeries K)ˣ) (g : PowerSeries (LaurentSeries K)),
      g.order ≤ (twistSeries v₀ g).order := by
    intro v₀ g
    by_cases hg : g = 0
    · subst hg; simp
    have hfin : g.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hg
    set N := g.order.toNat
    have hN : g.order = (N : ℕ∞) := (ENat.natCast_toNat_eq_self.mpr hfin).symm
    rw [hN]
    refine PowerSeries.le_order _ N fun k hk ↦ ?_
    ext m
    rw [coeff_coeff_twistSeries, HahnSeries.coeff_zero]
    refine Finset.sum_eq_zero fun jj hjj ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    have hlt : (jj.2 : ℕ∞) < g.order := by
      rw [hN]
      have hk' : k < N := Nat.cast_lt.mp hk
      exact_mod_cast (by omega : jj.2 < N)
    rw [PowerSeries.coeff_of_lt_order jj.2 hlt, HahnSeries.coeff_zero, mul_zero]
  refine le_antisymm ?_ (hle u₀ f)
  have h2 := hle u₀⁻¹ (twistSeries u₀ f)
  have hinv : twistSeries u₀⁻¹ (twistSeries u₀ f) = f := (twistSeries u₀).left_inv f
  rwa [hinv] at h2

/-- `twistSeries u₀` preserves the `v`-order of the leading `T`-coefficient of any nonzero
series. -/
theorem twistSeries_leading_order (u₀ : (PowerSeries K)ˣ) {f : PowerSeries (LaurentSeries K)}
    (hf : f ≠ 0) :
    (PowerSeries.coeff (twistSeries u₀ f).order.toNat (twistSeries u₀ f)).order =
      (PowerSeries.coeff f.order.toNat f).order := by
  rw [twistSeries_order]
  set N := f.order.toNat
  have hN : f.order = (N : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hf)).symm
  have hcoeff : ∀ m : ℤ,
      (PowerSeries.coeff N (twistSeries u₀ f)).coeff m =
        PowerSeries.constantCoeff ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
          (PowerSeries.coeff N f).coeff m := by
    intro m
    rw [coeff_coeff_twistSeries]
    have hterm : ∀ jj ∈ Finset.HasAntidiagonal.antidiagonal N,
        PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
          (PowerSeries.coeff jj.2 f).coeff m =
        if jj = (0, N) then
          PowerSeries.constantCoeff ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
            (PowerSeries.coeff N f).coeff m
        else 0 := by
      intro ⟨j₁, j₂⟩ hjj
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
      by_cases h1 : j₁ = 0
      · subst h1
        have h2 : j₂ = N := by omega
        subst h2
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      · have hne : (j₁, j₂) ≠ (0, N) := by intro h; cases h; exact h1 rfl
        have hlt : (j₂ : ℕ∞) < f.order := by rw [hN]; exact_mod_cast (by omega : j₂ < N)
        simp [hne, PowerSeries.coeff_of_lt_order j₂ hlt]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.HasAntidiagonal.mem_antidiagonal]
  have hcu_ne : ∀ m : ℤ,
      PowerSeries.constantCoeff ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) ≠ 0 := fun m ↦ by
    have hu : IsUnit ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) := Units.isUnit _
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
  have hlead_ne : PowerSeries.coeff N f ≠ 0 := PowerSeries.coeff_order hf
  have hlead_tw_ne : PowerSeries.coeff N (twistSeries u₀ f) ≠ 0 := by
    intro h0
    have := congrArg (fun s : LaurentSeries K ↦ s.coeff (PowerSeries.coeff N f).order) h0
    rw [hcoeff, HahnSeries.coeff_zero] at this
    exact (mul_ne_zero (hcu_ne _) (HahnSeries.coeff_order_eq_zero.not.mpr hlead_ne)) this
  apply le_antisymm
  · refine HahnSeries.order_le_of_coeff_ne_zero ?_
    rw [hcoeff]
    exact mul_ne_zero (hcu_ne _) (HahnSeries.coeff_order_eq_zero.not.mpr hlead_ne)
  · refine HahnSeries.order_le_of_coeff_ne_zero ?_
    intro h0
    have h1 := HahnSeries.coeff_order_eq_zero.not.mpr hlead_tw_ne
    rw [hcoeff, h0, mul_zero] at h1
    exact h1 rfl

end TwistedNode

/-- The twisted left branch embedding `nodeSubring K e →+* (K⸨u⸩)⟦T⟧` (identical to
`nodeToLeft K he`). -/
noncomputable def twistedNodeToLeft (K : Type u) [Field K] {e : ℕ} (he : 1 ≤ e)
    (_u₀ : (PowerSeries K)ˣ) : nodeSubring K e →+* PowerSeries (LaurentSeries K) :=
  nodeToLeft K he

/-- Definitional equation for `twistedNodeToLeft`. -/
theorem twistedNodeToLeft_def (K : Type u) [Field K] {e : ℕ} (he : 1 ≤ e)
    (u₀ : (PowerSeries K)ˣ) :
    twistedNodeToLeft K he u₀ = nodeToLeft K he :=
  rfl

/-- The twisted right branch embedding `nodeSubring K e →+* (K⸨v⸩)⟦T⟧`, obtained by composing
`nodeToRight K he` with `twistSeries u₀`. -/
noncomputable def twistedNodeToRight (K : Type u) [Field K] {e : ℕ} (he : 1 ≤ e)
    (u₀ : (PowerSeries K)ˣ) : nodeSubring K e →+* PowerSeries (LaurentSeries K) :=
  (twistSeries u₀).toRingHom.comp (nodeToRight K he)

section TwistedNode

variable {K : Type u} [Field K]

/-- `twistedNodeToLeft` is injective. -/
theorem injective_twistedNodeToLeft {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    Function.Injective (twistedNodeToLeft K he u₀) :=
  injective_nodeToLeft K he

/-- `twistedNodeToRight` is injective. -/
theorem injective_twistedNodeToRight {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    Function.Injective (twistedNodeToRight K he u₀) :=
  (twistSeries u₀).injective.comp (injective_nodeToRight K he)

/-- Mod `T`, the left branch of a twisted node element has no negative `u`-powers. -/
theorem twistedNodeToLeft_constantCoeff_neg {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (h : nodeSubring K e) {m : ℤ} (hm : m < 0) :
    (PowerSeries.constantCoeff (twistedNodeToLeft K he u₀ h)).coeff m = 0 :=
  nodeToLeft_constantCoeff_neg K he h hm

/-- Mod `T`, the right branch of a twisted node element has no negative `v`-powers. -/
theorem twistedNodeToRight_constantCoeff_neg {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (h : nodeSubring K e) {m : ℤ} (hm : m < 0) :
    (PowerSeries.constantCoeff (twistedNodeToRight K he u₀ h)).coeff m = 0 := by
  change (PowerSeries.constantCoeff (twistSeries u₀ (nodeToRight K he h))).coeff m = 0
  rw [twistSeries_constantCoeff_coeff, nodeToRight_constantCoeff_neg K he h hm, mul_zero]

/-- Mod `T`, the left and right constant terms of a twisted node element coincide. -/
theorem twistedNodeToLeft_constantCoeff_eq_twistedNodeToRight {e : ℕ} (he : 1 ≤ e)
    (u₀ : (PowerSeries K)ˣ) (h : nodeSubring K e) :
    (PowerSeries.constantCoeff (twistedNodeToLeft K he u₀ h)).coeff 0 =
      (PowerSeries.constantCoeff (twistedNodeToRight K he u₀ h)).coeff 0 := by
  change (PowerSeries.constantCoeff (nodeToLeft K he h)).coeff 0 =
    (PowerSeries.constantCoeff (twistSeries u₀ (nodeToRight K he h))).coeff 0
  rw [twistSeries_constantCoeff_coeff, zpow_zero, Units.val_one, map_one, one_mul]
  exact nodeToLeft_constantCoeff_eq_nodeToRight K he h

/-- Left slope bound at a twisted `A_{e-1}` node: `vR ≤ e * ordL + vL`. -/
theorem twistedNode_left_slope_bound {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {h : nodeSubring K e} (hh : h ≠ 0) :
    let vL : ℕ := (twistedNodeToLeft K he u₀ h).order.toNat
    let vR : ℕ := (twistedNodeToRight K he u₀ h).order.toNat
    let ordL : ℤ := (PowerSeries.coeff vL (twistedNodeToLeft K he u₀ h)).order
    (vR : ℤ) ≤ (e : ℤ) * ordL + (vL : ℤ) := by
  dsimp only [twistedNodeToLeft, twistedNodeToRight, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [twistSeries_order]
  exact node_left_slope_bound K he hh

/-- Right slope bound at a twisted `A_{e-1}` node: `vL ≤ e * ordR + vR`. -/
theorem twistedNode_right_slope_bound {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {h : nodeSubring K e} (hh : h ≠ 0) :
    let vL : ℕ := (twistedNodeToLeft K he u₀ h).order.toNat
    let vR : ℕ := (twistedNodeToRight K he u₀ h).order.toNat
    let ordR : ℤ := (PowerSeries.coeff vR (twistedNodeToRight K he u₀ h)).order
    (vL : ℤ) ≤ (e : ℤ) * ordR + (vR : ℤ) := by
  dsimp only [twistedNodeToLeft, twistedNodeToRight, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  have hR_ne : nodeToRight K he h ≠ 0 := fun h0 ↦
    hh (injective_nodeToRight K he (h0.trans (map_zero _).symm))
  rw [twistSeries_leading_order u₀ hR_ne, twistSeries_order]
  exact node_right_slope_bound K he hh

/-- Integral closure gluing criterion for twisted `A_{e-1}` nodes. -/
theorem twistedNode_glue_of_isIntegral {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {a b : nodeSubring K e} (hb : b ≠ 0)
    {wL wR : PowerSeries (LaurentSeries K)}
    (hL : twistedNodeToLeft K he u₀ b * wL = twistedNodeToLeft K he u₀ a)
    (hR : twistedNodeToRight K he u₀ b * wR = twistedNodeToRight K he u₀ a)
    {P : Polynomial (nodeSubring K e)} (hP : P.Monic)
    (hPeval : Polynomial.eval₂ (twistedNodeToLeft K he u₀) wL P = 0) :
    ∃ h : nodeSubring K e,
      twistedNodeToLeft K he u₀ h = wL ∧ twistedNodeToRight K he u₀ h = wR := by
  have hR' : nodeToRight K he b * (twistSeries u₀).symm wR = nodeToRight K he a := by
    apply (twistSeries u₀).injective
    rw [map_mul, (twistSeries u₀).apply_symm_apply]
    exact hR
  obtain ⟨h, hhL, hhR⟩ := node_glue_of_isIntegral he hb hL hR' hP hPeval
  refine ⟨h, hhL, ?_⟩
  change twistSeries u₀ (nodeToRight K he h) = wR
  rw [hhR, (twistSeries u₀).apply_symm_apply]

end TwistedNode

end AlgebraicGeometry
