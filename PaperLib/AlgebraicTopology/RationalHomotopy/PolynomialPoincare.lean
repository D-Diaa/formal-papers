module

public import PaperLib.AlgebraicTopology.RationalHomotopy.PolynomialDeRham

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import TauCeti.Algebra.CharP.Invertible
import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Prod.Basic

/-!
# Polynomial Poincaré Lemma for Simplicial Polynomial de Rham Forms $(A_{\mathrm{PL}})_n$

This module proves the **Polynomial Poincaré Lemma** (`RationalHomotopy.aplSimplex_poincare`) over
any field `K` of characteristic zero under standard Lean axioms, following Sullivan (*Publ. Math.
IHÉS* 47 (1977), §7) and Félix–Halperin–Thomas (*Rational Homotopy Theory*, GTM 205, 2001, §10(c),
Lemma 10.4):

1. On the $1$-simplex $(A_{\mathrm{PL}})_1 \cong K[t] \oplus K[t]\,dt$ (modeled algebraically via
   `TrivSqZeroExt K[X] K[X]`), formal polynomial integration $h(t^r\,dt) = \frac{1}{r+1} t^{r+1}$
   satisfies $d h + h d = \mathrm{id} - \eta \circ \mathrm{ev}_0$.
2. Inductively tensoring cochain contractions across
   $(A_{\mathrm{PL}})_{n+1} \cong (A_{\mathrm{PL}})_1 \mathbin{\widehat{\otimes}}_K
   (A_{\mathrm{PL}})_n$ via `TauCeti.SignedSym.ofProd` and `TauCeti.SignedSym.toProd` yields a
   global degree-`(-1)` cochain homotopy $d H_n + H_n d = \mathrm{id} - \eta \circ \varepsilon_0$
   on $(A_{\mathrm{PL}})_n$ for every $n \ge 0$.
3. Consequently, both the unit inclusion `groundToCdga (aplSimplex K n) : groundCdga K →
   aplSimplex K n` (`RationalHomotopy.aplSimplex_poincare`) and the origin evaluation augmentation
   `aplOriginAug K n : aplSimplex K n → groundCdga K` (`RationalHomotopy.aplOriginAug_isQuasiIso`)
   are CDGA quasi-isomorphisms.

## Main declarations

* `RationalHomotopy.aplOriginAug`: origin vertex augmentation $\varepsilon_0 :
  (A_{\mathrm{PL}})_n \to K$ sending $t_1, \dots, t_n, dt_1, \dots, dt_n \mapsto 0$.
* `RationalHomotopy.aplOriginAug_comp_groundToCdga`: retraction identity
  $\varepsilon_0 \circ \eta = \mathrm{id}_K$.
* `RationalHomotopy.aplSimplex_poincare`, `RationalHomotopy.aplOriginAug_isQuasiIso`,
  `RationalHomotopy.aplSimplex_quasiIso_ground`: the Polynomial Poincaré Lemma for
  $(A_{\mathrm{PL}})_n$.
-/

@[expose] public section

noncomputable section

open scoped DirectSum Polynomial TensorProduct

namespace RationalHomotopy

universe u

private theorem eq_zero_of_mem_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} (hS : S = ⊥) {x : M} (hx : x ∈ S) : x = 0 :=
  (Submodule.eq_bot_iff S).mp hS x hx

/-! ### 1. Origin Augmentation and Cochain-Contractible CDGA Criterion -/

theorem aplOriginAug_comm_d (K : Type u) [CommRing K] (n : ℕ) (z : aplCoordGen K n) :
    (groundCdga K).d ((0 : aplCoordGen K n →ₗ[K] (groundCdga K).Carrier) z) =
      cdgaGradedLift (aplCoordGrading K n) (groundCdga K) 0
        (TauCeti.LinearMap.isHomogeneous_zero _ _ 0) (aplGenDiff K n z) := by
  rw [LinearMap.zero_apply, map_zero, aplGenDiff_apply, cdgaGradedLift_generator,
    LinearMap.zero_apply]

/-- Origin vertex augmentation $\varepsilon_0 : (A_{\mathrm{PL}})_n \to K$ annihilating all affine
coordinates $t_1, \dots, t_n$ and differentials $dt_1, \dots, dt_n$ (evaluating forms at vertex $0$
where $t_0 = 1, t_1 = \dots = t_n = 0$). -/
def aplOriginAug (K : Type u) [CommRing K] (n : ℕ) :
    (aplSimplex K n).Hom (groundCdga K) :=
  cdgaDGLift (isDGAlgebra_aplGenDiff K n) (groundCdga K) 0
    (TauCeti.LinearMap.isHomogeneous_zero _ _ 0) (aplOriginAug_comm_d K n)

@[simp]
theorem aplOriginAug_comp_groundToCdga (K : Type u) [CommRing K] (n : ℕ) :
    (aplOriginAug K n).comp (groundToCdga (aplSimplex K n)) =
      TauCeti.DGAlgHom.id (groundCdga K).isDG :=
  TauCeti.DGAlgHom.ext fun r ↦ by
    rw [TauCeti.DGAlgHom.comp_apply, TauCeti.DGAlgHom.id_apply]
    exact (aplOriginAug K n).toGradedAlgHom.toAlgHom.commutes r

private structure CochainContraction {K : Type u} [CommRing K] (A : CochainCDGA K) where
  aug : A.Hom (groundCdga K)
  homotopy : A.Carrier →ₗ[K] A.Carrier
  homotopy_mem : ∀ ⦃p : ℤ⦄ ⦃x : A.Carrier⦄, x ∈ A.piece p → homotopy x ∈ A.piece (p - 1)
  aug_algebraMap : ∀ r : K, aug (algebraMap K A.Carrier r) = r
  d_homotopy_add : ∀ x : A.Carrier,
    A.d (homotopy x) + homotopy (A.d x) = x - algebraMap K A.Carrier (aug x)

private theorem isQuasiIso_groundToCdga_of_contractible {K : Type u} [CommRing K]
    {A : CochainCDGA K} (C : CochainContraction A) :
    IsQuasiIso (groundToCdga A) := fun n ↦ by
  have haug_pos : ∀ ⦃p : ℤ⦄, 1 ≤ p → ∀ x ∈ A.piece p, C.aug x = 0 := fun p hp x hx ↦ by
    have hmem : C.aug x ∈ (groundCdga K).piece p := C.aug.toGradedAlgHom.map_mem hx
    rcases (TauCeti.mem_trivialGrading_iff K K).mp hmem with _ | h0
    · omega
    · exact h0
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hcomp : C.aug.comp (groundToCdga A) = TauCeti.DGAlgHom.id (groundCdga K).isDG :=
      TauCeti.DGAlgHom.ext fun r ↦ by
        rw [TauCeti.DGAlgHom.comp_apply, TauCeti.DGAlgHom.id_apply]
        exact C.aug_algebraMap r
    refine ⟨Function.LeftInverse.injective (g := cohomologyLinearMap C.aug 0) fun c ↦ by
        rw [← LinearMap.comp_apply, ← cohomologyLinearMap_comp, hcomp, cohomologyLinearMap_id]
        rfl,
      fun c ↦ ?_⟩
    obtain ⟨z, hz, hdz, rfl⟩ := exists_rep_cohomology A c
    have hhz0 : C.homotopy z = 0 :=
      eq_zero_of_mem_bot (A.piece_neg (by omega : (0 : ℤ) - 1 < 0)) (C.homotopy_mem hz)
    have hkey := C.d_homotopy_add z
    rw [hhz0, hdz, map_zero, map_zero, add_zero] at hkey
    have hz_eq : z = groundToCdga A (C.aug z) := eq_of_sub_eq_zero hkey.symm
    let c₀ : (groundCdga K).Carrier := C.aug z
    have hc₀_mem : c₀ ∈ (groundCdga K).piece 0 :=
      (TauCeti.mem_trivialGrading_iff K K).mpr (Or.inl rfl)
    have hc₀_d : (groundCdga K).d c₀ = 0 := rfl
    refine ⟨mkCohomologyClass (groundCdga K) c₀ hc₀_mem hc₀_d, ?_⟩
    rw [cohomologyLinearMap_mk]
    congr 1
    exact hz_eq.symm
  · have : Subsingleton (cohomology (groundCdga K) n) :=
      (groundCdga_cohomology (K := K)).2 n hn_pos
    refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun c ↦ ⟨0, ?_⟩⟩
    rw [map_zero]; symm
    obtain ⟨z, hz, hdz, rfl⟩ := exists_rep_cohomology A c
    have hkey := C.d_homotopy_add z
    have haug_z : C.aug z = 0 := haug_pos (by omega : 1 ≤ (n : ℤ)) z hz
    have halg0 : algebraMap K A.Carrier (C.aug z) = 0 := by
      let r₀ : K := C.aug z
      have hr₀ : r₀ = (0 : K) := haug_z
      change algebraMap K A.Carrier r₀ = 0
      rw [hr₀, map_zero]
    rw [hdz, map_zero, add_zero, halg0, sub_zero] at hkey
    exact (mkCohomologyClass_eq_zero_iff A _ _).mpr ⟨C.homotopy z, C.homotopy_mem hz, hkey⟩

/-! ### 2. Base Cases $n = 0$ and $n = 1$ via Polynomial Integration on `TrivSqZeroExt` -/

private def aplZeroContractible (K : Type u) [CommRing K] :
    CochainContraction (aplSimplex K 0) :=
  let S₀ := TauCeti.SignedSym (aplCoordGrading K 0)
  let aug₀ : S₀ →ₐ[K] K := (aplOriginAug K 0).toGradedAlgHom.toAlgHom
  have hd_zero : ∀ a : S₀, (0 : S₀) = a - algebraMap K S₀ (aug₀ a) := fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn
        (TauCeti.signedSymPiece (aplCoordGrading K 0)) with
    | zero => rw [map_zero, map_zero, sub_zero]
    | @homogeneous p u =>
      refine TauCeti.SignedSym.homogeneous_induction (aplCoordGrading K 0)
        (P := fun _ x ↦ (0 : S₀) = x - algebraMap K S₀ (aug₀ x))
        (by rw [map_one, map_one, sub_self])
        (fun _ ⟨v, w⟩ _ ↦ by
          have hvw0 : (v, w) = 0 := Subsingleton.elim _ _
          rw [hvw0, map_zero, map_zero, map_zero, sub_zero])
        (fun _ _ x y hx hy ↦ by
          have hx' : x = algebraMap K S₀ (aug₀ x) := eq_of_sub_eq_zero hx.symm
          have hy' : y = algebraMap K S₀ (aug₀ y) := eq_of_sub_eq_zero hy.symm
          conv_rhs => rw [hx', hy']
          rw [← map_mul (algebraMap K S₀), aug₀.commutes, Algebra.algebraMap_self,
            RingHom.id_apply, sub_self])
        (fun _ ↦ by rw [map_zero, map_zero, sub_zero])
        (fun _ x y hx hy ↦ by
          have hx' : x = algebraMap K S₀ (aug₀ x) := eq_of_sub_eq_zero hx.symm
          have hy' : y = algebraMap K S₀ (aug₀ y) := eq_of_sub_eq_zero hy.symm
          rw [map_add aug₀, map_add (algebraMap K S₀), ← hx', ← hy', sub_self])
        (fun _ r x hx ↦ by
          have hx' : x = algebraMap K S₀ (aug₀ x) := eq_of_sub_eq_zero hx.symm
          conv_rhs => rw [hx']
          rw [Algebra.smul_def, ← map_mul, aug₀.commutes, Algebra.algebraMap_self,
            RingHom.id_apply]
          exact (sub_self _).symm)
        u.2
    | add x y hx hy =>
      have hx' : x = algebraMap K S₀ (aug₀ x) := eq_of_sub_eq_zero hx.symm
      have hy' : y = algebraMap K S₀ (aug₀ y) := eq_of_sub_eq_zero hy.symm
      rw [map_add aug₀, map_add (algebraMap K S₀), ← hx', ← hy', sub_self]
  { aug := aplOriginAug K 0
    homotopy := 0
    homotopy_mem := fun {_ _} _ ↦ zero_mem _
    aug_algebraMap := fun r ↦ aug₀.commutes r
    d_homotopy_add := fun a ↦ by
      simp only [LinearMap.zero_apply, map_zero, add_zero]
      exact hd_zero a }

private def polyIntegrate (K : Type u) [Field K] : K[X] →ₗ[K] K[X] where
  toFun p := ∑ n ∈ Finset.range (p.natDegree + 1),
    (p.coeff n * ((n + 1 : K)⁻¹)) • (Polynomial.X : K[X]) ^ (n + 1)
  map_add' p q := by
    let N := max p.natDegree q.natDegree
    have hext : ∀ f : K[X], f.natDegree ≤ N →
        (∑ n ∈ Finset.range (f.natDegree + 1),
          (f.coeff n * ((n + 1 : K)⁻¹)) • (Polynomial.X : K[X]) ^ (n + 1)) =
        ∑ n ∈ Finset.range (N + 1),
          (f.coeff n * ((n + 1 : K)⁻¹)) • (Polynomial.X : K[X]) ^ (n + 1) := fun f hfN ↦
      Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot ↦ by
        rw [Finset.mem_range] at hnot
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_smul]
    rw [hext p (le_max_left _ _), hext q (le_max_right _ _),
      hext (p + q) (Polynomial.natDegree_add_le p q), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_add, add_mul, add_smul]
  map_smul' r p := by
    dsimp only [RingHom.id_apply]
    by_cases hr : r = 0
    · subst hr; simp
    · have hdeg : (r • p).natDegree = p.natDegree := by
        rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hr]
      rw [hdeg, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc, smul_smul]

private theorem derivative_comp_polyIntegrate {K : Type u} [Field K] [CharZero K] (p : K[X]) :
    Polynomial.derivative (polyIntegrate K p) = p := by
  have hcomp : Polynomial.derivative.comp (polyIntegrate K) = LinearMap.id :=
    Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, polyIntegrate, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, Polynomial.derivative_smul, Polynomial.derivative_X_pow_succ]
      by_cases hc : c = 0
      · simp [hc]
      · rw [Polynomial.natDegree_monomial_eq n hc, Finset.sum_eq_single n]
        · have hn_ne : (n + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          rw [Polynomial.coeff_monomial_same, Polynomial.smul_eq_C_mul, ← mul_assoc,
            ← Polynomial.C.map_mul, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one,
            Polynomial.C_mul_X_pow_eq_monomial]
        · intro m _ hmn
          simp [Polynomial.coeff_monomial, Ne.symm hmn]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  exact LinearMap.congr_fun hcomp p

private theorem polyIntegrate_comp_derivative {K : Type u} [Field K] [CharZero K] (p : K[X]) :
    polyIntegrate K (Polynomial.derivative p) = p - Polynomial.C (p.coeff 0) := by
  let evC : K[X] →ₗ[K] K[X] := (Algebra.linearMap K K[X]).comp (Polynomial.lcoeff K 0)
  have hcomp : (polyIntegrate K).comp Polynomial.derivative = LinearMap.id - evC :=
    Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, evC,
        Algebra.linearMap_apply, Polynomial.algebraMap_eq, Polynomial.lcoeff_apply]
      rcases n with _ | m
      · simp [Polynomial.monomial_zero_left]
      · have hder : Polynomial.derivative (Polynomial.monomial (m + 1) c) =
            Polynomial.monomial m (c * ((m : K) + 1)) := by
          rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Nat.cast_succ]
        rw [hder, Polynomial.coeff_monomial_succ, map_zero, sub_zero]
        ext r
        rcases r with _ | r
        · simp [polyIntegrate]
        · have hcoeff := congrArg (fun f : K[X] ↦ f.coeff r)
            (derivative_comp_polyIntegrate (Polynomial.monomial m (c * ((m : K) + 1))))
          rw [Polynomial.coeff_derivative] at hcoeff
          have hrhs : (Polynomial.monomial m (c * ((m : K) + 1))).coeff r =
              (Polynomial.monomial (m + 1) c).coeff (r + 1) * ((r : K) + 1) := by
            rw [← hder, Polynomial.coeff_derivative]
          rw [hrhs] at hcoeff
          have hr_ne : ((r : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
          exact mul_right_cancel₀ hr_ne hcoeff
  have hval := LinearMap.congr_fun hcomp p
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at hval
  simpa [evC, Polynomial.algebraMap_eq] using hval

private def aplOneGenToTsze (K : Type u) [CommRing K] :
    aplCoordGen K 1 →ₗ[K] TrivSqZeroExt K[X] K[X] :=
  LinearMap.coprod
    (Finsupp.linearCombination K fun _ : Fin 1 ↦ TrivSqZeroExt.inl (Polynomial.X : K[X]))
    (Finsupp.linearCombination K fun _ : Fin 1 ↦ TrivSqZeroExt.inr (1 : K[X]))

private theorem aplOneGenToTsze_apply (K : Type u) [CommRing K] (u w : Fin 1 →₀ K) :
    aplOneGenToTsze K (u, w) =
      TrivSqZeroExt.inl (u 0 • Polynomial.X) + TrivSqZeroExt.inr (w 0 • (1 : K[X])) := by
  have hu : u = Finsupp.single 0 (u 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  have hw : w = Finsupp.single 0 (w 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  conv_lhs => rw [hu, hw]
  simp [aplOneGenToTsze]

private def aplOneToTsze (K : Type u) [CommRing K] :
    TauCeti.SignedSym (aplCoordGrading K 1) →ₐ[K] TrivSqZeroExt K[X] K[X] :=
  TauCeti.SignedSym.lift (aplCoordGrading K 1) (aplOneGenToTsze K)
    fun p q ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ h₁ h₂ ↦ by
      rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at h₁ h₂
      rcases eq_or_ne (w₁ 0) 0 with hw₁0 | hw₁0
      · rw [aplOneGenToTsze_apply, aplOneGenToTsze_apply, hw₁0, zero_smul, TrivSqZeroExt.inr_zero,
          add_zero]
        rcases eq_or_ne (v₁ 0) 0 with hv₁0 | hv₁0
        · simp [hv₁0]
        · have hp0 : (0 : ℤ) = p :=
            (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp h₁.1) 0 hv₁0
          subst hp0
          rw [zero_mul, uzpow_zero, one_smul, mul_comm]
      · rcases eq_or_ne (w₂ 0) 0 with hw₂0 | hw₂0
        · rw [aplOneGenToTsze_apply, aplOneGenToTsze_apply, hw₂0, zero_smul, TrivSqZeroExt.inr_zero,
            add_zero]
          rcases eq_or_ne (v₂ 0) 0 with hv₂0 | hv₂0
          · simp [hv₂0]
          · have hq0 : (0 : ℤ) = q :=
              (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp h₂.1) 0 hv₂0
            subst hq0
            rw [mul_zero, uzpow_zero, one_smul, mul_comm]
        · have hp1 : (1 : ℤ) = p :=
            (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp h₁.2) 0 hw₁0
          have hq1 : (1 : ℤ) = q :=
            (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp h₂.2) 0 hw₂0
          subst hp1 hq1
          have hv₁0 : v₁ 0 = 0 := by
            by_contra hne
            have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp h₁.1) 0 hne
            omega
          have hv₂0 : v₂ 0 = 0 := by
            by_contra hne
            have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp h₂.1) 0 hne
            omega
          rw [aplOneGenToTsze_apply, aplOneGenToTsze_apply, hv₁0, hv₂0, zero_smul,
            TrivSqZeroExt.inl_zero, zero_add, zero_add, TrivSqZeroExt.inr_mul_inr,
            TrivSqZeroExt.inr_mul_inr, smul_zero]

private theorem aplOneToTsze_generator (K : Type u) [CommRing K] (u w : Fin 1 →₀ K) :
    aplOneToTsze K (TauCeti.SignedSym.generator (aplCoordGrading K 1) (u, w)) =
      TrivSqZeroExt.inl (u 0 • Polynomial.X) + TrivSqZeroExt.inr (w 0 • (1 : K[X])) := by
  change TauCeti.SignedSym.lift (aplCoordGrading K 1) (aplOneGenToTsze K) _
    (TauCeti.SignedSym.generator _ (u, w)) = _
  rw [TauCeti.SignedSym.lift_generator, aplOneGenToTsze_apply]

private def tszeToAplOne (K : Type u) [Field K] [CharZero K] :
    TrivSqZeroExt K[X] K[X] →ₐ[K] TauCeti.SignedSym (aplCoordGrading K 1) :=
  let t : TauCeti.SignedSym (aplCoordGrading K 1) := aplAffineCoord K 1 0
  let dt : TauCeti.SignedSym (aplCoordGrading K 1) := aplAffineDiff K 1 0
  have ht_mem : t ∈ TauCeti.signedSymPiece (aplCoordGrading K 1) 0 := aplAffineCoord_mem K 1 0
  have hdt_mem : dt ∈ TauCeti.signedSymPiece (aplCoordGrading K 1) 1 := aplAffineDiff_mem K 1 0
  have hdt_sq : dt * dt = 0 := by
    have : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
    rw [← pow_two]
    exact TauCeti.sq_eq_zero_of_odd_of_invertible_two odd_one hdt_mem
  have ht_comm : ∀ f : K[X], Polynomial.aeval t f * dt = dt * Polynomial.aeval t f := fun f ↦ by
    have hmem_f : Polynomial.aeval t f ∈ TauCeti.signedSymPiece (aplCoordGrading K 1) 0 := by
      refine Polynomial.induction_on' f
        (fun p q hp hq ↦ by rw [map_add]; exact add_mem hp hq)
        (fun n c ↦ ?_)
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      refine Submodule.smul_mem _ c ?_
      have hpow : t ^ n ∈ TauCeti.signedSymPiece (aplCoordGrading K 1) (n • (0 : ℤ)) :=
        SetLike.pow_mem_graded n ht_mem
      rwa [nsmul_zero] at hpow
    have hkosz := (instIsGradedCommutativeSignedSymPiece (aplCoordGrading K 1)).mul_comm_koszul
      hmem_f hdt_mem
    simpa using hkosz
  { toFun := fun z ↦ Polynomial.aeval t z.fst + Polynomial.aeval t z.snd * dt
    map_one' := by simp
    map_mul' := fun z₁ z₂ ↦ by
      have h1 : (Polynomial.aeval t z₁.snd * dt) * Polynomial.aeval t z₂.fst =
          Polynomial.aeval t (z₂.fst * z₁.snd) * dt := by
        rw [mul_assoc, ← ht_comm z₂.fst, ← mul_assoc, ← map_mul, mul_comm z₂.fst z₁.snd]
      have h2 : (Polynomial.aeval t z₁.snd * dt) * (Polynomial.aeval t z₂.snd * dt) = 0 := by
        rw [mul_assoc, ← mul_assoc dt, ← ht_comm z₂.snd, mul_assoc _ dt dt, hdt_sq,
          mul_zero, mul_zero]
      change Polynomial.aeval t (z₁.fst * z₂.fst) +
          Polynomial.aeval t (z₁.fst • z₂.snd + MulOpposite.op z₂.fst • z₁.snd) * dt = _
      have hr : MulOpposite.op z₂.fst • z₁.snd = z₂.fst * z₁.snd := mul_comm z₁.snd z₂.fst
      have hl : z₁.fst • z₂.snd = z₁.fst * z₂.snd := smul_eq_mul z₁.fst z₂.snd
      rw [hr, hl, map_add, map_mul, map_mul, map_mul, add_mul]
      conv_rhs => rw [mul_add, add_mul, add_mul, ← mul_assoc (Polynomial.aeval t z₁.fst), h1,
        map_mul, h2, add_zero]
      abel_nf
    map_zero' := by simp
    map_add' := fun z₁ z₂ ↦ by simp [map_add, add_mul]; abel
    commutes' := fun r ↦ by
      change Polynomial.aeval t (algebraMap K K[X] r) + Polynomial.aeval t 0 * dt = _
      rw [map_zero, zero_mul, add_zero]
      exact (Polynomial.aeval t).commutes r }

private theorem tszeToAplOne_comp_aplOneToTsze {K : Type u} [Field K] [CharZero K] :
    (tszeToAplOne K).comp (aplOneToTsze K) =
      AlgHom.id K (TauCeti.SignedSym (aplCoordGrading K 1)) := by
  refine TauCeti.SignedSym.hom_ext (aplCoordGrading K 1) fun ⟨v, w⟩ ↦ ?_
  have hv : v = Finsupp.single 0 (v 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  have hw : w = Finsupp.single 0 (w 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  have hsplit : (v, w) = v 0 • (Finsupp.single 0 1, 0) + w 0 • (0, Finsupp.single 0 1) := by
    conv_lhs => rw [hv, hw]
    exact Prod.ext (Finsupp.ext fun i ↦ by fin_cases i; simp)
      (Finsupp.ext fun i ↦ by fin_cases i; simp)
  rw [AlgHom.comp_apply, AlgHom.id_apply, hsplit, map_add, map_smul, map_smul, map_add, map_smul,
    map_smul, map_add, map_smul, map_smul]
  congr 2
  · let t : TauCeti.SignedSym (aplCoordGrading K 1) := aplAffineCoord K 1 0
    let dt : TauCeti.SignedSym (aplCoordGrading K 1) := aplAffineDiff K 1 0
    change tszeToAplOne K
      (aplOneToTsze K (TauCeti.SignedSym.generator (aplCoordGrading K 1) (Finsupp.single 0 1, 0))) =
      t
    rw [aplOneToTsze_generator, Finsupp.single_eq_same, one_smul, Finsupp.coe_zero, Pi.zero_apply,
      zero_smul, TrivSqZeroExt.inr_zero, add_zero]
    let zX : TrivSqZeroExt K[X] K[X] := TrivSqZeroExt.inl Polynomial.X
    change Polynomial.aeval t zX.fst + Polynomial.aeval t zX.snd * dt = t
    rw [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, Polynomial.aeval_X, map_zero, zero_mul,
      add_zero]
  · let t : TauCeti.SignedSym (aplCoordGrading K 1) := aplAffineCoord K 1 0
    let dt : TauCeti.SignedSym (aplCoordGrading K 1) := aplAffineDiff K 1 0
    change tszeToAplOne K
      (aplOneToTsze K (TauCeti.SignedSym.generator (aplCoordGrading K 1) (0, Finsupp.single 0 1))) =
      dt
    rw [aplOneToTsze_generator, Finsupp.coe_zero, Pi.zero_apply, zero_smul, TrivSqZeroExt.inl_zero,
      zero_add, Finsupp.single_eq_same, one_smul]
    change Polynomial.aeval t (TrivSqZeroExt.inr (1 : K[X]) : TrivSqZeroExt K[X] K[X]).fst +
      Polynomial.aeval t (TrivSqZeroExt.inr (1 : K[X]) : TrivSqZeroExt K[X] K[X]).snd * dt = dt
    rw [TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, zero_add, map_one, one_mul]

private theorem aplOneToTsze_piece {K : Type u} [CommRing K] {q : ℤ}
    {c : TauCeti.SignedSym (aplCoordGrading K 1)}
    (hc : c ∈ TauCeti.signedSymPiece (aplCoordGrading K 1) q) :
    (q = 0 → (aplOneToTsze K c).snd = 0) ∧
      (q ≠ 0 → (aplOneToTsze K c).fst = 0) ∧
      (2 ≤ q → aplOneToTsze K c = 0) := by
  refine (TauCeti.SignedSym.homogeneous_induction (aplCoordGrading K 1)
    (P := fun r b ↦ b ∈ TauCeti.signedSymPiece (aplCoordGrading K 1) r ∧
      (r = 0 → (aplOneToTsze K b).snd = 0) ∧
      (r ≠ 0 → (aplOneToTsze K b).fst = 0) ∧
      (2 ≤ r → aplOneToTsze K b = 0))
    ⟨SetLike.GradedOne.one_mem, ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h, fun h ↦ by omega⟩⟩
    (fun r ⟨v, w⟩ hvw ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hvw, ?_⟩)
    (fun r₁ r₂ b₁ b₂ hb₁ hb₂ ↦ ⟨SetLike.mul_mem_graded hb₁.1 hb₂.1, ?_⟩)
    (fun _ ↦ ⟨zero_mem _, ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩)
    (fun _ _ _ hb₁ hb₂ ↦ ⟨add_mem hb₁.1 hb₂.1,
      ⟨fun hr0 ↦ by rw [map_add, TrivSqZeroExt.snd_add, hb₁.2.1 hr0, hb₂.2.1 hr0, add_zero],
       fun hrne ↦ by rw [map_add, TrivSqZeroExt.fst_add, hb₁.2.2.1 hrne, hb₂.2.2.1 hrne, add_zero],
       fun hr2 ↦ by rw [map_add, hb₁.2.2.2 hr2, hb₂.2.2.2 hr2, add_zero]⟩⟩)
    (fun _ s _ hb ↦ ⟨Submodule.smul_mem _ s hb.1,
      ⟨fun hr0 ↦ by rw [map_smul, TrivSqZeroExt.snd_smul, hb.2.1 hr0, smul_zero],
       fun hrne ↦ by rw [map_smul, TrivSqZeroExt.fst_smul, hb.2.2.1 hrne, smul_zero],
       fun hr2 ↦ by rw [map_smul, hb.2.2.2 hr2, smul_zero]⟩⟩)
    hc).2
  · rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hvw
    rw [aplOneToTsze_generator]
    refine ⟨fun hr0 ↦ ?_, fun hrne ↦ ?_, fun hr2 ↦ ?_⟩
    · subst hr0
      have hw0 : w 0 = 0 := by
        by_contra hne
        have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hvw.2) 0 hne
        omega
      simp [hw0]
    · have hv0 : v 0 = 0 := by
        by_contra hne
        exact hrne ((TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hvw.1) 0 hne).symm
      simp [hv0]
    · have hv0 : v 0 = 0 := by
        by_contra hne
        have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hvw.1) 0 hne
        omega
      have hw0 : w 0 = 0 := by
        by_contra hne
        have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hvw.2) 0 hne
        omega
      simp [hv0, hw0]
  · rcases lt_or_ge r₁ 0 with hr₁_neg | hr₁_nn
    · have hb₁0 := eq_zero_of_mem_bot (aplSimplex_piece_neg K 1 hr₁_neg) hb₁.1
      simp [hb₁0]
    · rcases lt_or_ge r₂ 0 with hr₂_neg | hr₂_nn
      · have hb₂0 := eq_zero_of_mem_bot (aplSimplex_piece_neg K 1 hr₂_neg) hb₂.1
        simp [hb₂0]
      · refine ⟨fun hsum0 ↦ ?_, fun hsum_ne ↦ ?_, fun hsum2 ↦ ?_⟩
        · have h1 : r₁ = 0 := by omega
          have h2 : r₂ = 0 := by omega
          rw [map_mul, TrivSqZeroExt.snd_mul, hb₁.2.1 h1, hb₂.2.1 h2, smul_zero, smul_zero,
            add_zero]
        · rw [map_mul, TrivSqZeroExt.fst_mul]
          by_cases h1 : r₁ = 0
          · rw [hb₂.2.2.1 (by omega), mul_zero]
          · rw [hb₁.2.2.1 h1, zero_mul]
        · rw [map_mul]
          by_cases h1 : 2 ≤ r₁
          · rw [hb₁.2.2.2 h1, zero_mul]
          · by_cases h2 : 2 ≤ r₂
            · rw [hb₂.2.2.2 h2, mul_zero]
            · have hz₁ : aplOneToTsze K b₁ = TrivSqZeroExt.inr (aplOneToTsze K b₁).snd := by
                ext <;> simp [hb₁.2.2.1 (by omega)]
              have hz₂ : aplOneToTsze K b₂ = TrivSqZeroExt.inr (aplOneToTsze K b₂).snd := by
                ext <;> simp [hb₂.2.2.1 (by omega)]
              rw [hz₁, hz₂, TrivSqZeroExt.inr_mul_inr]

private theorem aplOneToTsze_d {K : Type u} [Field K]
    (a : TauCeti.SignedSym (aplCoordGrading K 1)) :
    aplOneToTsze K
      (TauCeti.SignedSym.liftDerivation (aplGenDiff K 1)
        (isHomogeneous_aplGenDiff K 1) (uzpow_one (-1)) a) =
      TrivSqZeroExt.inr (Polynomial.derivative (aplOneToTsze K a).fst) := by
  let d₁ := TauCeti.SignedSym.liftDerivation (aplGenDiff K 1)
    (isHomogeneous_aplGenDiff K 1) (uzpow_one (-1))
  change aplOneToTsze K (d₁ a) = _
  induction a using DirectSum.Decomposition.inductionOn
      (TauCeti.signedSymPiece (aplCoordGrading K 1)) with
  | zero => simp
  | @homogeneous p u =>
    refine (TauCeti.SignedSym.homogeneous_induction (aplCoordGrading K 1)
      (P := fun q c ↦ c ∈ TauCeti.signedSymPiece (aplCoordGrading K 1) q ∧
        aplOneToTsze K (d₁ c) =
          TrivSqZeroExt.inr (Polynomial.derivative (aplOneToTsze K c).fst))
      ⟨SetLike.GradedOne.one_mem, by
        have hleib := (isDGAlgebra_aplGenDiff K 1).leibniz
          (SetLike.GradedOne.one_mem (A := TauCeti.signedSymPiece (aplCoordGrading K 1))) 1
        simp only [mul_one, one_mul, Int.negOnePow_zero, one_smul] at hleib
        have hd1 : d₁ 1 = 0 := by
          have h := congrArg (· - d₁ 1) hleib
          rwa [sub_self, add_sub_cancel_right, eq_comm] at h
        rw [hd1, map_zero, map_one]; simp⟩
      (fun _ ⟨v, w⟩ hvw ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hvw, by
        dsimp only [d₁]
        rw [TauCeti.SignedSym.liftDerivation_generator, aplGenDiff_apply,
          aplOneToTsze_generator, aplOneToTsze_generator]
        ext <;> simp⟩)
      (fun q r x y hx hy ↦ ⟨SetLike.mul_mem_graded hx.1 hy.1, by
        rw [(isDGAlgebra_aplGenDiff K 1).leibniz hx.1, map_add, map_mul, Units.smul_def,
          map_zsmul, map_mul, hx.2, hy.2, map_mul, TrivSqZeroExt.fst_mul,
          Polynomial.derivative_mul, TrivSqZeroExt.inr_add]
        rcases eq_or_ne q 0 with rfl | hq0
        · rw [Int.negOnePow_zero, Units.val_one, one_zsmul]
          refine TrivSqZeroExt.ext (by simp) ?_
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_inr, zero_smul, MulOpposite.op_zero, add_zero,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
          ring
        · have hxfst := (aplOneToTsze_piece hx.1).2.1 hq0
          have hx_inr : aplOneToTsze K x = TrivSqZeroExt.inr (aplOneToTsze K x).snd :=
            TrivSqZeroExt.ext hxfst rfl
          rw [hxfst, Polynomial.derivative_zero, zero_mul, zero_mul, TrivSqZeroExt.inr_zero,
            zero_mul, zero_add, add_zero, hx_inr, TrivSqZeroExt.inr_mul_inr, zsmul_zero]⟩)
      (fun _ ↦ ⟨zero_mem _, by simp⟩)
      (fun _ _ _ hx hy ↦ ⟨add_mem hx.1 hy.1, by
        rw [map_add, map_add, map_add, hx.2, hy.2, TrivSqZeroExt.fst_add,
          Polynomial.derivative_add, TrivSqZeroExt.inr_add]⟩)
      (fun _ r _ hx ↦ ⟨Submodule.smul_mem _ r hx.1, by
        rw [map_smul, map_smul, map_smul, hx.2, TrivSqZeroExt.fst_smul,
          Polynomial.derivative_smul, TrivSqZeroExt.inr_smul]⟩)
      u.2).2
  | add _ _ hx hy =>
    rw [map_add, map_add, map_add, hx, hy, TrivSqZeroExt.fst_add, Polynomial.derivative_add,
      TrivSqZeroExt.inr_add]

private theorem aplOneToTsze_tszeToAplOne {K : Type u} [Field K] [CharZero K]
    (z : TrivSqZeroExt K[X] K[X]) :
    aplOneToTsze K (tszeToAplOne K z) = z := by
  let t : TauCeti.SignedSym (aplCoordGrading K 1) := aplAffineCoord K 1 0
  let dt : TauCeti.SignedSym (aplCoordGrading K 1) := aplAffineDiff K 1 0
  have ht : aplOneToTsze K t = TrivSqZeroExt.inl Polynomial.X := by
    change aplOneToTsze K
      (TauCeti.SignedSym.generator (aplCoordGrading K 1) (Finsupp.single 0 1, 0)) = _
    rw [aplOneToTsze_generator]; simp
  have hdt : aplOneToTsze K dt = TrivSqZeroExt.inr 1 := by
    change aplOneToTsze K
      (TauCeti.SignedSym.generator (aplCoordGrading K 1) (0, Finsupp.single 0 1)) = _
    rw [aplOneToTsze_generator]; simp
  have haeval : ∀ f : K[X],
      aplOneToTsze K (Polynomial.aeval t f) = TrivSqZeroExt.inl f := fun f ↦ by
    refine Polynomial.induction_on' f
      (fun p q hp hq ↦ by rw [map_add, map_add, hp, hq, TrivSqZeroExt.inl_add])
      (fun n c ↦ ?_)
    rw [Polynomial.aeval_monomial, map_mul, map_pow, (aplOneToTsze K).commutes]
    have halg_c : (algebraMap K (TrivSqZeroExt K[X] K[X]) c) =
        TrivSqZeroExt.inl (Polynomial.C c) := rfl
    have hinl_pow : ∀ m : ℕ,
        (TrivSqZeroExt.inl (Polynomial.X : K[X]) : TrivSqZeroExt K[X] K[X]) ^ m =
          TrivSqZeroExt.inl (Polynomial.X ^ m) := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ, pow_succ, ihm, ← TrivSqZeroExt.inl_mul]
    rw [ht, halg_c, hinl_pow, ← TrivSqZeroExt.inl_mul, Polynomial.C_mul_X_pow_eq_monomial]
  change aplOneToTsze K
    (Polynomial.aeval t z.fst + Polynomial.aeval t z.snd * dt) = z
  rw [map_add, map_mul, haeval, haeval, hdt, TrivSqZeroExt.inl_mul_inr]
  ext <;> simp

private def aplOneContractible (K : Type u) [Field K] [CharZero K] :
    CochainContraction (aplSimplex K 1) :=
  let S₁ := TauCeti.SignedSym (aplCoordGrading K 1)
  let aug1 := aplOriginAug K 1
  let aug1Alg : S₁ →ₐ[K] K := aug1.toGradedAlgHom.toAlgHom
  let h1 : S₁ →ₗ[K] S₁ :=
    { toFun := fun a ↦ tszeToAplOne K (TrivSqZeroExt.inl (polyIntegrate K (aplOneToTsze K a).snd))
      map_add' := fun a b ↦ by
        simp only [map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.inl_add]
      map_smul' := fun r a ↦ by
        simp only [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply]
        have hinl_smul : ∀ (c : K) (p : K[X]),
            (TrivSqZeroExt.inl (c • p) : TrivSqZeroExt K[X] K[X]) =
              c • TrivSqZeroExt.inl p := fun _ _ ↦ by ext <;> simp
        rw [hinl_smul, map_smul] }
  have hinj_tsze : Function.Injective (aplOneToTsze K) :=
    Function.LeftInverse.injective (g := tszeToAplOne K) fun a ↦ by
      have h := AlgHom.congr_fun tszeToAplOne_comp_aplOneToTsze a
      simpa using h
  have haeval_mem : ∀ f : K[X],
      tszeToAplOne K (TrivSqZeroExt.inl f) ∈
        TauCeti.signedSymPiece (aplCoordGrading K 1) 0 := fun f ↦ by
    let t : S₁ := aplAffineCoord K 1 0
    let dt : S₁ := aplAffineDiff K 1 0
    change Polynomial.aeval t f + Polynomial.aeval t 0 * dt ∈ _
    rw [map_zero, zero_mul, add_zero]
    refine Polynomial.induction_on' f
      (fun p q hp hq ↦ by rw [map_add]; exact add_mem hp hq)
      (fun n c ↦ ?_)
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    refine Submodule.smul_mem _ c ?_
    have ht_mem : t ∈ TauCeti.signedSymPiece (aplCoordGrading K 1) 0 := aplAffineCoord_mem K 1 0
    have hpow := SetLike.pow_mem_graded n ht_mem
    rwa [nsmul_zero] at hpow
  have haug1_eq : ∀ a : S₁,
      aug1Alg a = ((aplOneToTsze K a).fst).coeff 0 := fun a ↦ by
    let fstAlg : TrivSqZeroExt K[X] K[X] →ₐ[K] K[X] :=
      { toFun := TrivSqZeroExt.fst
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    let fstEvalAlg : TrivSqZeroExt K[X] K[X] →ₐ[K] K :=
      (Polynomial.aeval (0 : K)).comp fstAlg
    have halg : aug1Alg = fstEvalAlg.comp (aplOneToTsze K) := by
      refine TauCeti.SignedSym.hom_ext (aplCoordGrading K 1) fun ⟨v, w⟩ ↦ ?_
      rw [AlgHom.comp_apply]
      change cdgaGradedLift _ (groundCdga K) 0 _ (TauCeti.SignedSym.generator _ (v, w)) =
        Polynomial.aeval (0 : K)
          ((aplOneToTsze K (TauCeti.SignedSym.generator _ (v, w))).fst)
      rw [cdgaGradedLift_generator, LinearMap.zero_apply, aplOneToTsze_generator]
      simp
      rfl
    have hval := AlgHom.congr_fun halg a
    change aug1Alg a = Polynomial.aeval (0 : K) (aplOneToTsze K a).fst at hval
    rw [hval, Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hd_one : ∀ a : S₁,
      TauCeti.SignedSym.liftDerivation (aplGenDiff K 1)
        (isHomogeneous_aplGenDiff K 1) (uzpow_one (-1)) (h1 a) +
        h1 (TauCeti.SignedSym.liftDerivation (aplGenDiff K 1)
          (isHomogeneous_aplGenDiff K 1) (uzpow_one (-1)) a) =
        a - algebraMap K S₁ (aug1Alg a) := fun a ↦ hinj_tsze <| by
    rw [map_add, map_sub, (aplOneToTsze K).commutes, haug1_eq a, aplOneToTsze_d (h1 a)]
    change TrivSqZeroExt.inr
        (Polynomial.derivative
          (aplOneToTsze K
            (tszeToAplOne K
              (TrivSqZeroExt.inl (polyIntegrate K (aplOneToTsze K a).snd)))).fst) +
      aplOneToTsze K
        (tszeToAplOne K
          (TrivSqZeroExt.inl
            (polyIntegrate K
              (aplOneToTsze K
                (TauCeti.SignedSym.liftDerivation (aplGenDiff K 1)
                  (isHomogeneous_aplGenDiff K 1) (uzpow_one (-1)) a)).snd))) = _
    rw [aplOneToTsze_tszeToAplOne, aplOneToTsze_tszeToAplOne, aplOneToTsze_d a,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr, derivative_comp_polyIntegrate,
      polyIntegrate_comp_derivative]
    have halg_c : algebraMap K (TrivSqZeroExt K[X] K[X]) (((aplOneToTsze K a).fst).coeff 0) =
        TrivSqZeroExt.inl (Polynomial.C (((aplOneToTsze K a).fst).coeff 0)) := rfl
    rw [halg_c]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  { aug := aug1
    homotopy := h1
    homotopy_mem := fun {p a} ha ↦ by
      rcases eq_or_ne p 1 with rfl | hp1
      · rw [sub_self]; exact haeval_mem _
      · have hsnd0 : (aplOneToTsze K a).snd = 0 := by
          rcases lt_or_ge p 0 with hp_neg | hp_nn
          · rw [eq_zero_of_mem_bot (aplSimplex_piece_neg K 1 hp_neg) ha, map_zero]
            rfl
          · rcases eq_or_ne p 0 with rfl | hp0
            · exact (aplOneToTsze_piece ha).1 rfl
            · rw [(aplOneToTsze_piece ha).2.2 (by omega)]; rfl
        change tszeToAplOne K (TrivSqZeroExt.inl (polyIntegrate K (aplOneToTsze K a).snd)) ∈ _
        rw [hsnd0, map_zero, TrivSqZeroExt.inl_zero, map_zero]
        exact zero_mem _
    aug_algebraMap := fun r ↦ aug1.toGradedAlgHom.toAlgHom.commutes r
    d_homotopy_add := fun a ↦ hd_one a }

/-! ### 3. Graded Tensor Induction on $(A_{\mathrm{PL}})_{n+1}$ and Main Theorem -/

private theorem aplProdCdga_piece_neg (K : Type u) [CommRing K] (n : ℕ) {p : ℤ} (hp : p < 0) :
    TauCeti.signedSymPiece ((aplCoordGrading K 1).prod (aplCoordGrading K n)) p = ⊥ :=
  signedSymPiece_eq_bot_of_generator_neg _
    (fun _ _ ↦ by
      rw [TauCeti.InternalGrading.prod_piece,
        aplCoordGrading_piece_of_ne K 1 (by omega) (by omega),
        aplCoordGrading_piece_of_ne K n (by omega) (by omega), Submodule.prod_bot]) hp

private abbrev aplProdCdga (K : Type u) [CommRing K] (n : ℕ) : CochainCDGA K where
  Carrier := TauCeti.SignedSym ((aplCoordGrading K 1).prod (aplCoordGrading K n))
  piece := TauCeti.signedSymPiece ((aplCoordGrading K 1).prod (aplCoordGrading K n))
  d := TauCeti.SignedSym.liftDerivation
    (TauCeti.SignedSym.prodDifferential (aplCoordGrading K 1) (aplCoordGrading K n)
      (aplGenDiff K 1) (aplGenDiff K n))
    (TauCeti.SignedSym.isHomogeneous_prodDifferential
      (isHomogeneous_aplGenDiff K 1) (isHomogeneous_aplGenDiff K n))
    (uzpow_one (-1))
  isCommDG :=
    ⟨TauCeti.SignedSym.isDGAlgebra_prodDifferential
       (isDGAlgebra_aplGenDiff K 1) (isDGAlgebra_aplGenDiff K n),
     instIsGradedCommutativeSignedSymPiece _⟩
  piece_neg _ hp := aplProdCdga_piece_neg K n hp

private theorem cochainContraction_d_homotopy_of_aug_zero {K : Type u} [CommRing K]
    {A : CochainCDGA K} (C : CochainContraction A) {b : A.Carrier} (hb : C.aug b = 0) :
    A.d (C.homotopy b) + C.homotopy (A.d b) = b := by
  have hk := C.d_homotopy_add b
  have hr0 : algebraMap K A.Carrier (C.aug b) = 0 := by
    let r₀ : K := C.aug b
    have h0 : r₀ = (0 : K) := hb
    change algebraMap K A.Carrier r₀ = 0
    rw [h0, map_zero]
  rwa [hr0, sub_zero] at hk

private theorem sub_algebraMap_zero_mul {K R : Type*} [CommRing K] [Ring R] [Algebra K R]
    (x : R) (y : K) : x - algebraMap K R (0 * y) = x := by
  rw [zero_mul, map_zero, sub_zero]

private theorem add_sub_add_eq_sub_aux {M : Type*} [AddCommGroup M] (u v w z t : M)
    (h : u + z = w - t) : u + (v - w + z) = v - t := by
  have h1 : u + (v - w + z) = v - w + (u + z) := by abel
  rw [h1, h]
  abel

private theorem add_cancel_sign_aux {R : Type*} [Ring R] (x₁ x₂ y s₁ s₂ : R)
    (h : s₁ + s₂ = 0) : (x₁ * y + s₁) + (x₂ * y + s₂) = (x₁ + x₂) * y := by
  rw [add_add_add_comm, h, add_zero, add_mul]

private theorem aplProdHomotopy_mem {K : Type u} [CommRing K] {n : ℕ}
    (C₁ : CochainContraction (aplSimplex K 1))
    (Cₙ : CochainContraction (aplSimplex K n))
    (hP : TauCeti.SignedSym ((aplCoordGrading K 1).prod (aplCoordGrading K n)) →ₗ[K]
      TauCeti.SignedSym ((aplCoordGrading K 1).prod (aplCoordGrading K n)))
    (hhP_mul : ∀ (b : TauCeti.SignedSym (aplCoordGrading K 1))
      (a : TauCeti.SignedSym (aplCoordGrading K n)),
      hP (TauCeti.SignedSym.inl (aplCoordGrading K 1) (aplCoordGrading K n) b *
        TauCeti.SignedSym.inr (aplCoordGrading K 1) (aplCoordGrading K n) a) =
        TauCeti.SignedSym.inl (aplCoordGrading K 1) (aplCoordGrading K n)
          ((C₁.homotopy : TauCeti.SignedSym (aplCoordGrading K 1) →ₗ[K]
            TauCeti.SignedSym (aplCoordGrading K 1)) b) *
          TauCeti.SignedSym.inr (aplCoordGrading K 1) (aplCoordGrading K n) a +
        @id K (C₁.aug b) • TauCeti.SignedSym.inr (aplCoordGrading K 1) (aplCoordGrading K n)
          ((Cₙ.homotopy : TauCeti.SignedSym (aplCoordGrading K n) →ₗ[K]
            TauCeti.SignedSym (aplCoordGrading K n)) a)) :
    ∀ ⦃m : ℤ⦄ ⦃z : (aplProdCdga K n).Carrier⦄,
      z ∈ (aplProdCdga K n).piece m → hP z ∈ (aplProdCdga K n).piece (m - 1) := by
  let G₁ := aplCoordGrading K 1
  let Gₙ := aplCoordGrading K n
  let S₁ := TauCeti.SignedSym G₁
  let Sₙ := TauCeti.SignedSym Gₙ
  let toK : (groundCdga K).Carrier →ₗ[K] K :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let h₁LM : S₁ →ₗ[K] S₁ := C₁.homotopy
  let hₙLM : Sₙ →ₗ[K] Sₙ := Cₙ.homotopy
  let aug₁LM : S₁ →ₗ[K] K := toK.comp C₁.aug.toGradedAlgHom.toAlgHom.toLinearMap
  have haug_pos₁ : ∀ ⦃p : ℤ⦄, 1 ≤ p → ∀ b ∈ TauCeti.signedSymPiece G₁ p,
      aug₁LM b = 0 := fun p hp b hb ↦ by
    have hmem := C₁.aug.toGradedAlgHom.map_mem hb
    rcases (TauCeti.mem_trivialGrading_iff K K).mp hmem with _ | h0
    · omega
    · exact h0
  have hhP : ∀ (b : S₁) (a : Sₙ),
      hP (TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a) =
        TauCeti.SignedSym.inl G₁ Gₙ (h₁LM b) * TauCeti.SignedSym.inr G₁ Gₙ a +
          aug₁LM b • TauCeti.SignedSym.inr G₁ Gₙ (hₙLM a) := hhP_mul
  intro m z hz
  have hz_of : TauCeti.SignedSym.ofProd G₁ Gₙ z ∈
      TauCeti.gradedTensorGrading (TauCeti.signedSymPiece G₁)
        (TauCeti.signedSymPiece Gₙ) m :=
    (TauCeti.SignedSym.ofProd G₁ Gₙ).map_mem hz
  have hmem_toProd := TauCeti.gradedTensorGrading_le
    (TauCeti.signedSymPiece G₁) (TauCeti.signedSymPiece Gₙ)
    (C := (TauCeti.signedSymPiece (G₁.prod Gₙ) (m - 1)).comap
      (hP.comp (TauCeti.SignedSym.toProd G₁ Gₙ).toAlgHom.toLinearMap))
    (fun p b hb a ha ↦ by
      change hP (TauCeti.SignedSym.toProd G₁ Gₙ (b ᵍ⊗ₜ[K] a)) ∈
        TauCeti.signedSymPiece (G₁.prod Gₙ) (m - 1)
      rw [TauCeti.SignedSym.toProd_apply, TauCeti.SignedSym.prodEquiv_symm_tmul, hhP]
      have h1 : TauCeti.SignedSym.inl G₁ Gₙ (h₁LM b) *
          TauCeti.SignedSym.inr G₁ Gₙ a ∈
          TauCeti.signedSymPiece (G₁.prod Gₙ) (m - 1) := by
        have hdeg : (p - 1) + (m - p) = m - 1 := by ring
        exact hdeg ▸ SetLike.mul_mem_graded
          ((TauCeti.SignedSym.inl G₁ Gₙ).map_mem (C₁.homotopy_mem hb))
          ((TauCeti.SignedSym.inr G₁ Gₙ).map_mem ha)
      rcases eq_or_ne p 0 with rfl | hp0
      · have h2 : aug₁LM b • TauCeti.SignedSym.inr G₁ Gₙ (hₙLM a) ∈
            TauCeti.signedSymPiece (G₁.prod Gₙ) (m - 1) := by
          rw [sub_zero] at ha
          exact Submodule.smul_mem _ _
            ((TauCeti.SignedSym.inr G₁ Gₙ).map_mem (Cₙ.homotopy_mem ha))
        exact add_mem h1 h2
      · rcases lt_or_ge p 0 with hp_neg | hp_nn
        · have hb0 : b = 0 := eq_zero_of_mem_bot (aplSimplex_piece_neg K 1 hp_neg) hb
          have haug0 : aug₁LM b = 0 := by rw [hb0]; exact map_zero aug₁LM
          rw [haug0, zero_smul, add_zero]
          exact h1
        · rw [haug_pos₁ (by omega) b hb, zero_smul, add_zero]
          exact h1)
    hz_of
  rw [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    GradedAlgHom.coe_toAlgHom, TauCeti.SignedSym.toProd_apply, TauCeti.SignedSym.ofProd_apply,
    AlgEquiv.symm_apply_apply] at hmem_toProd
  exact hmem_toProd

private theorem aplProdHomotopy_props {K : Type u} [CommRing K] {n : ℕ}
    (C₁ : CochainContraction (aplSimplex K 1))
    (Cₙ : CochainContraction (aplSimplex K n))
    (augP : (aplProdCdga K n).Hom (groundCdga K))
    (haugP_mul_raw : ∀ (b : TauCeti.SignedSym (aplCoordGrading K 1))
      (a : TauCeti.SignedSym (aplCoordGrading K n)),
      @id K (augP (TauCeti.SignedSym.inl (aplCoordGrading K 1) (aplCoordGrading K n) b *
        TauCeti.SignedSym.inr (aplCoordGrading K 1) (aplCoordGrading K n) a)) =
        @id K (C₁.aug b) * @id K (Cₙ.aug a))
    (hP : TauCeti.SignedSym ((aplCoordGrading K 1).prod (aplCoordGrading K n)) →ₗ[K]
      TauCeti.SignedSym ((aplCoordGrading K 1).prod (aplCoordGrading K n)))
    (hhP_mul : ∀ (b : TauCeti.SignedSym (aplCoordGrading K 1))
      (a : TauCeti.SignedSym (aplCoordGrading K n)),
      hP (TauCeti.SignedSym.inl (aplCoordGrading K 1) (aplCoordGrading K n) b *
        TauCeti.SignedSym.inr (aplCoordGrading K 1) (aplCoordGrading K n) a) =
        TauCeti.SignedSym.inl (aplCoordGrading K 1) (aplCoordGrading K n)
          ((C₁.homotopy : TauCeti.SignedSym (aplCoordGrading K 1) →ₗ[K]
            TauCeti.SignedSym (aplCoordGrading K 1)) b) *
          TauCeti.SignedSym.inr (aplCoordGrading K 1) (aplCoordGrading K n) a +
        @id K (C₁.aug b) • TauCeti.SignedSym.inr (aplCoordGrading K 1) (aplCoordGrading K n)
          ((Cₙ.homotopy : TauCeti.SignedSym (aplCoordGrading K n) →ₗ[K]
            TauCeti.SignedSym (aplCoordGrading K n)) a)) :
    (∀ ⦃m : ℤ⦄ ⦃z : (aplProdCdga K n).Carrier⦄,
      z ∈ (aplProdCdga K n).piece m → hP z ∈ (aplProdCdga K n).piece (m - 1)) ∧
    (∀ z : (aplProdCdga K n).Carrier,
      (aplProdCdga K n).d (hP z) + hP ((aplProdCdga K n).d z) =
        z - algebraMap K (aplProdCdga K n).Carrier (augP z)) := by
  refine ⟨aplProdHomotopy_mem C₁ Cₙ hP hhP_mul, ?_⟩
  · intro z
    let G₁ := aplCoordGrading K 1
    let Gₙ := aplCoordGrading K n
    let S₁ := TauCeti.SignedSym G₁
    let Sₙ := TauCeti.SignedSym Gₙ
    let SP := TauCeti.SignedSym (G₁.prod Gₙ)
    let toK : (groundCdga K).Carrier →ₗ[K] K :=
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let h₁LM : S₁ →ₗ[K] S₁ := C₁.homotopy
    let hₙLM : Sₙ →ₗ[K] Sₙ := Cₙ.homotopy
    let aug₁LM : S₁ →ₗ[K] K := toK.comp C₁.aug.toGradedAlgHom.toAlgHom.toLinearMap
    let augₙLM : Sₙ →ₗ[K] K := toK.comp Cₙ.aug.toGradedAlgHom.toAlgHom.toLinearMap
    have haug_pos₁ : ∀ ⦃p : ℤ⦄, 1 ≤ p → ∀ b ∈ TauCeti.signedSymPiece G₁ p,
        aug₁LM b = 0 := fun p hp b hb ↦ by
      have hmem := C₁.aug.toGradedAlgHom.map_mem hb
      rcases (TauCeti.mem_trivialGrading_iff K K).mp hmem with _ | h0
      · omega
      · exact h0
    have hhP : ∀ (b : S₁) (a : Sₙ),
        hP (TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a) =
          TauCeti.SignedSym.inl G₁ Gₙ (h₁LM b) * TauCeti.SignedSym.inr G₁ Gₙ a +
            aug₁LM b • TauCeti.SignedSym.inr G₁ Gₙ (hₙLM a) := hhP_mul
    let dP : SP →ₗ[K] SP := TauCeti.SignedSym.liftDerivation
      (TauCeti.SignedSym.prodDifferential G₁ Gₙ (aplGenDiff K 1) (aplGenDiff K n))
      (TauCeti.SignedSym.isHomogeneous_prodDifferential
        (isHomogeneous_aplGenDiff K 1) (isHomogeneous_aplGenDiff K n))
      (uzpow_one (-1))
    let d₁ : S₁ →ₗ[K] S₁ := (aplSimplex K 1).d
    let dₙ : Sₙ →ₗ[K] Sₙ := (aplSimplex K n).d
    let augPALM : SP →ₗ[K] K := toK.comp augP.toGradedAlgHom.toAlgHom.toLinearMap
    let rhsLM : SP →ₗ[K] SP := LinearMap.id - (Algebra.linearMap K SP).comp augPALM
    let lhsLM : SP →ₗ[K] SP := dP.comp hP + hP.comp dP
    suffices lhsLM z = rhsLM z by
      dsimp only [lhsLM, rhsLM, augPALM, toK, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.id_apply, Algebra.linearMap_apply, LinearMap.coe_mk,
        AddHom.coe_mk, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom] at this
      exact this
    induction z using DirectSum.Decomposition.inductionOn
        (TauCeti.signedSymPiece (G₁.prod Gₙ)) with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | @homogeneous m u =>
      have hu_of : TauCeti.SignedSym.ofProd G₁ Gₙ u.1 ∈
          TauCeti.gradedTensorGrading (TauCeti.signedSymPiece G₁)
            (TauCeti.signedSymPiece Gₙ) m :=
        (TauCeti.SignedSym.ofProd G₁ Gₙ).map_mem u.2
      have hker := TauCeti.gradedTensorGrading_le
        (TauCeti.signedSymPiece G₁) (TauCeti.signedSymPiece Gₙ)
        (C := LinearMap.ker ((lhsLM - rhsLM).comp
          (TauCeti.SignedSym.toProd G₁ Gₙ).toAlgHom.toLinearMap))
        (fun p b hb a ha ↦ ?_) hu_of
      · rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          GradedAlgHom.coe_toAlgHom, TauCeti.SignedSym.toProd_apply,
          TauCeti.SignedSym.ofProd_apply, AlgEquiv.symm_apply_apply,
          LinearMap.sub_apply] at hker
        exact sub_eq_zero.mp hker
      · rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, sub_eq_zero]
        change dP (hP (TauCeti.SignedSym.toProd G₁ Gₙ (b ᵍ⊗ₜ[K] a))) +
          hP (dP (TauCeti.SignedSym.toProd G₁ Gₙ (b ᵍ⊗ₜ[K] a))) =
          TauCeti.SignedSym.toProd G₁ Gₙ (b ᵍ⊗ₜ[K] a) -
            algebraMap K SP (augPALM (TauCeti.SignedSym.toProd G₁ Gₙ (b ᵍ⊗ₜ[K] a)))
        rw [TauCeti.SignedSym.toProd_apply, TauCeti.SignedSym.prodEquiv_symm_tmul]
        have hd_prod : ∀ {q : ℤ} {x : S₁},
            x ∈ TauCeti.signedSymPiece G₁ q → ∀ y : Sₙ,
            dP (TauCeti.SignedSym.inl G₁ Gₙ x * TauCeti.SignedSym.inr G₁ Gₙ y) =
              TauCeti.SignedSym.inl G₁ Gₙ (d₁ x) * TauCeti.SignedSym.inr G₁ Gₙ y +
              q.negOnePow • (TauCeti.SignedSym.inl G₁ Gₙ x *
                TauCeti.SignedSym.inr G₁ Gₙ (dₙ y)) := fun {q x} hx y ↦ by
          have hinl_mem : TauCeti.SignedSym.inl G₁ Gₙ x ∈
              TauCeti.signedSymPiece (G₁.prod Gₙ) q :=
            (TauCeti.SignedSym.inl G₁ Gₙ).map_mem hx
          dsimp only [dP]
          rw [(TauCeti.SignedSym.isDGAlgebra_prodDifferential
            (isDGAlgebra_aplGenDiff K 1) (isDGAlgebra_aplGenDiff K n)).leibniz hinl_mem]
          change TauCeti.SignedSym.liftDerivation _ _ (uzpow_one (-1))
              (TauCeti.SignedSym.inl G₁ Gₙ _) * _ +
            _ • (_ * TauCeti.SignedSym.liftDerivation _ _ (uzpow_one (-1))
              (TauCeti.SignedSym.inr G₁ Gₙ y)) = _
          rw [TauCeti.SignedSym.liftDerivation_prodDifferential_inl
              (isHomogeneous_aplGenDiff K 1) (isHomogeneous_aplGenDiff K n),
            TauCeti.SignedSym.liftDerivation_prodDifferential_inr
              (isHomogeneous_aplGenDiff K 1) (isHomogeneous_aplGenDiff K n)]
          rfl
        have hd_inr : ∀ y : Sₙ,
            dP (TauCeti.SignedSym.inr G₁ Gₙ y) =
              TauCeti.SignedSym.inr G₁ Gₙ (dₙ y) :=
          TauCeti.SignedSym.liftDerivation_prodDifferential_inr
            (isHomogeneous_aplGenDiff K 1) (isHomogeneous_aplGenDiff K n)
        have haugP_mul : augPALM
            (TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a) =
            aug₁LM b * augₙLM a := haugP_mul_raw b a
        have hinl_alg : ∀ r : K,
            TauCeti.SignedSym.inl G₁ Gₙ (algebraMap K S₁ r) = algebraMap K SP r :=
          (TauCeti.SignedSym.inl G₁ Gₙ).toAlgHom.commutes
        have hinr_alg : ∀ r : K,
            TauCeti.SignedSym.inr G₁ Gₙ (algebraMap K Sₙ r) = algebraMap K SP r :=
          (TauCeti.SignedSym.inr G₁ Gₙ).toAlgHom.commutes
        rw [hhP, hd_prod hb, haugP_mul]
        rcases lt_or_ge p 0 with hp_neg | hp_nn
        · have hb0 : b = 0 := eq_zero_of_mem_bot (aplSimplex_piece_neg K 1 hp_neg) hb
          rw [hb0]
          simp
        · rcases eq_or_lt_of_le hp_nn with rfl | hp_pos
          · have hhb0 : h₁LM b = 0 := eq_zero_of_mem_bot
              (aplSimplex_piece_neg K 1 (by omega : (0 : ℤ) - 1 < 0)) (C₁.homotopy_mem hb)
            have haug_db0 : aug₁LM (d₁ b) = 0 :=
              haug_pos₁ (by omega : 1 ≤ (0 : ℤ) + 1) _ ((isDGAlgebra_aplGenDiff K 1).map_mem hb)
            have hb_key : d₁ (h₁LM b) + h₁LM (d₁ b) =
                b - algebraMap K S₁ (aug₁LM b) := C₁.d_homotopy_add b
            rw [hhb0, map_zero, zero_add] at hb_key
            have ha_key : dₙ (hₙLM a) + hₙLM (dₙ a) =
                a - algebraMap K Sₙ (augₙLM a) := Cₙ.d_homotopy_add a
            have hsum_inr :
                aug₁LM b • TauCeti.SignedSym.inr G₁ Gₙ (dₙ (hₙLM a)) +
                  aug₁LM b • TauCeti.SignedSym.inr G₁ Gₙ (hₙLM (dₙ a)) =
                algebraMap K SP (aug₁LM b) * TauCeti.SignedSym.inr G₁ Gₙ a -
                  algebraMap K SP (aug₁LM b * augₙLM a) := by
              rw [← smul_add, ← map_add (TauCeti.SignedSym.inr G₁ Gₙ), ha_key, map_sub,
                hinr_alg, Algebra.smul_def, mul_sub, ← map_mul]
            rw [hhb0, map_zero, zero_mul, zero_add, Int.negOnePow_zero, one_smul, map_add,
              hhP, hhP, hhb0, map_zero, zero_mul, zero_add, haug_db0, zero_smul,
              add_zero, map_smul, hd_inr, hb_key, map_sub, sub_mul, hinl_alg]
            exact add_sub_add_eq_sub_aux _ _ _ _ _ hsum_inr
          · have haug_b0 : aug₁LM b = 0 := haug_pos₁ hp_pos b hb
            have haug_db0 : aug₁LM (d₁ b) = 0 :=
              haug_pos₁ (by omega : 1 ≤ p + 1) _ ((isDGAlgebra_aplGenDiff K 1).map_mem hb)
            have hsign_cancel :
                ∀ u : SP, (p - 1).negOnePow • u + p.negOnePow • u = 0 := fun u ↦ by
              have hneg : (p - 1).negOnePow = -p.negOnePow := by
                have hmul : (p - 1) + 1 = p := by omega
                conv_rhs => rw [← hmul, Int.negOnePow_succ, neg_neg]
              rw [Units.smul_def, Units.smul_def, hneg, Units.val_neg, neg_zsmul,
                neg_add_cancel]
            have hhb_mem : h₁LM b ∈ TauCeti.signedSymPiece G₁ (p - 1) := C₁.homotopy_mem hb
            have hmap_unit (u : ℤˣ) (x : SP) : hP (u • x) = u • hP x :=
              (congrArg hP (Units.smul_def u x)).trans
                ((map_zsmul hP (u : ℤ) x).trans (Units.smul_def u (hP x)).symm)
            rw [haug_b0, zero_smul, add_zero, hd_prod hhb_mem, map_add,
              hmap_unit, hhP, hhP, haug_db0, haug_b0,
              zero_smul, zero_smul, add_zero, add_zero]
            have hcomb :
                (TauCeti.SignedSym.inl G₁ Gₙ (d₁ (h₁LM b)) *
                    TauCeti.SignedSym.inr G₁ Gₙ a +
                  (p - 1).negOnePow • (TauCeti.SignedSym.inl G₁ Gₙ (h₁LM b) *
                    TauCeti.SignedSym.inr G₁ Gₙ (dₙ a))) +
                (TauCeti.SignedSym.inl G₁ Gₙ (h₁LM (d₁ b)) *
                    TauCeti.SignedSym.inr G₁ Gₙ a +
                  p.negOnePow • (TauCeti.SignedSym.inl G₁ Gₙ (h₁LM b) *
                    TauCeti.SignedSym.inr G₁ Gₙ (dₙ a))) =
                TauCeti.SignedSym.inl G₁ Gₙ
                  (d₁ (h₁LM b) + h₁LM (d₁ b)) *
                  TauCeti.SignedSym.inr G₁ Gₙ a :=
              (add_cancel_sign_aux _ _ _ _ _ (hsign_cancel _)).trans
                (congrArg (· * _) (map_add (TauCeti.SignedSym.inl G₁ Gₙ) _ _).symm)
            have hb_key : d₁ (h₁LM b) + h₁LM (d₁ b) = b :=
              cochainContraction_d_homotopy_of_aug_zero C₁ haug_b0
            have hlhs_eq :
                TauCeti.SignedSym.inl G₁ Gₙ (d₁ (h₁LM b) + h₁LM (d₁ b)) *
                  TauCeti.SignedSym.inr G₁ Gₙ a =
                TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a :=
              congrArg (fun u ↦ TauCeti.SignedSym.inl G₁ Gₙ u * TauCeti.SignedSym.inr G₁ Gₙ a)
                hb_key
            have hrhs_eq :
                TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a -
                  algebraMap K SP (0 * augₙLM a) =
                TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a :=
              sub_algebraMap_zero_mul
                (TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a) (augₙLM a)
            exact hcomb.trans (hlhs_eq.trans hrhs_eq.symm)

private def aplProdContractible {K : Type u} [CommRing K] {n : ℕ}
    (C₁ : CochainContraction (aplSimplex K 1))
    (Cₙ : CochainContraction (aplSimplex K n)) :
    CochainContraction (aplProdCdga K n) :=
  let G₁ := aplCoordGrading K 1
  let Gₙ := aplCoordGrading K n
  let S₁ := TauCeti.SignedSym G₁
  let Sₙ := TauCeti.SignedSym Gₙ
  let SP := TauCeti.SignedSym (G₁.prod Gₙ)
  let P := aplProdCdga K n
  let augGen : aplCoordGen K 1 × aplCoordGen K n →ₗ[K] (groundCdga K).Carrier :=
    LinearMap.coprod
      (C₁.aug.toGradedAlgHom.toAlgHom.toLinearMap.comp (TauCeti.SignedSym.generator G₁))
      (Cₙ.aug.toGradedAlgHom.toAlgHom.toLinearMap.comp (TauCeti.SignedSym.generator Gₙ))
  have haugGen_hom : TauCeti.LinearMap.IsHomogeneous augGen
      (G₁.prod Gₙ).piece (groundCdga K).piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun p ⟨z₁, z₂⟩ hz ↦ by
      rw [add_zero]
      rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz
      exact add_mem
        (C₁.aug.toGradedAlgHom.map_mem (TauCeti.generator_mem_signedSymPiece G₁ hz.1))
        (Cₙ.aug.toGradedAlgHom.map_mem (TauCeti.generator_mem_signedSymPiece Gₙ hz.2))
  have haug_inl : ∀ b : S₁,
      cdgaGradedLift (G₁.prod Gₙ) (groundCdga K) augGen haugGen_hom
        (TauCeti.SignedSym.inl G₁ Gₙ b) = C₁.aug b := fun b ↦ by
    have hc : (cdgaGradedLift (G₁.prod Gₙ) (groundCdga K) augGen haugGen_hom).toAlgHom.comp
        (TauCeti.SignedSym.inl G₁ Gₙ).toAlgHom = C₁.aug.toGradedAlgHom.toAlgHom :=
      TauCeti.SignedSym.hom_ext G₁ fun z₁ ↦ by
        rw [AlgHom.comp_apply]
        change cdgaGradedLift _ (groundCdga K) augGen _
          (TauCeti.SignedSym.inl G₁ Gₙ (TauCeti.SignedSym.generator G₁ z₁)) = _
        rw [TauCeti.SignedSym.inl_generator, cdgaGradedLift_generator]
        simp [augGen]
        rfl
    exact AlgHom.congr_fun hc b
  have haug_inr : ∀ a : Sₙ,
      cdgaGradedLift (G₁.prod Gₙ) (groundCdga K) augGen haugGen_hom
        (TauCeti.SignedSym.inr G₁ Gₙ a) = Cₙ.aug a := fun a ↦ by
    have hc : (cdgaGradedLift (G₁.prod Gₙ) (groundCdga K) augGen haugGen_hom).toAlgHom.comp
        (TauCeti.SignedSym.inr G₁ Gₙ).toAlgHom = Cₙ.aug.toGradedAlgHom.toAlgHom :=
      TauCeti.SignedSym.hom_ext Gₙ fun z₂ ↦ by
        rw [AlgHom.comp_apply]
        change cdgaGradedLift _ (groundCdga K) augGen _
          (TauCeti.SignedSym.inr G₁ Gₙ (TauCeti.SignedSym.generator Gₙ z₂)) = _
        rw [TauCeti.SignedSym.inr_generator, cdgaGradedLift_generator]
        simp [augGen]
        rfl
    exact AlgHom.congr_fun hc a
  let augP : P.Hom (groundCdga K) :=
    cdgaDGLift P.isDG (groundCdga K) augGen haugGen_hom fun ⟨z₁, z₂⟩ ↦ by
      have hd₁ := C₁.aug.map_d (TauCeti.SignedSym.generator G₁ z₁)
      have hd₂ := Cₙ.aug.map_d (TauCeti.SignedSym.generator Gₙ z₂)
      have hlhs : (groundCdga K).d (augGen (z₁, z₂)) = 0 := rfl
      have h1 : (groundCdga K).d (C₁.aug (TauCeti.SignedSym.generator G₁ z₁)) = 0 := rfl
      have h2 : (groundCdga K).d (Cₙ.aug (TauCeti.SignedSym.generator Gₙ z₂)) = 0 := rfl
      rw [h1] at hd₁; rw [h2] at hd₂
      have hgen₁ : (aplSimplex K 1).d (TauCeti.SignedSym.generator G₁ z₁) =
          aplGenDiff K 1 z₁ := by
        change TauCeti.SignedSym.liftDerivation _ _ (uzpow_one (-1)) _ = _
        rw [TauCeti.SignedSym.liftDerivation_generator]
      have hgen₂ : (aplSimplex K n).d (TauCeti.SignedSym.generator Gₙ z₂) =
          aplGenDiff K n z₂ := by
        change TauCeti.SignedSym.liftDerivation _ _ (uzpow_one (-1)) _ = _
        rw [TauCeti.SignedSym.liftDerivation_generator]
      rw [hgen₁] at hd₁; rw [hgen₂] at hd₂
      rw [hlhs, TauCeti.SignedSym.prodDifferential_apply, map_add, haug_inl, haug_inr,
        ← hd₁, ← hd₂, add_zero]
  let toK : (groundCdga K).Carrier →ₗ[K] K :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let h₁LM : S₁ →ₗ[K] S₁ := C₁.homotopy
  let hₙLM : Sₙ →ₗ[K] Sₙ := Cₙ.homotopy
  let aug₁LM : S₁ →ₗ[K] K := toK.comp C₁.aug.toGradedAlgHom.toAlgHom.toLinearMap
  let inlLM : S₁ →ₗ[K] SP := (TauCeti.SignedSym.inl G₁ Gₙ).toAlgHom.toLinearMap
  let inrLM : Sₙ →ₗ[K] SP := (TauCeti.SignedSym.inr G₁ Gₙ).toAlgHom.toLinearMap
  let hBilin : S₁ →ₗ[K] Sₙ →ₗ[K] SP :=
    { toFun := fun b ↦
        { toFun := fun a ↦ inlLM (h₁LM b) * inrLM a + aug₁LM b • inrLM (hₙLM a)
          map_add' := fun a₁ a₂ ↦ by rw [map_add, map_add, map_add, mul_add, smul_add]; abel
          map_smul' := fun r a ↦ by
            dsimp only [RingHom.id_apply]
            rw [map_smul, map_smul, map_smul, mul_smul_comm, smul_add, smul_comm (aug₁LM b) r] }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun a ↦ by
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_add, map_add, map_add, add_mul, add_smul]
        abel
      map_smul' := fun r b ↦ LinearMap.ext fun a ↦ by
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        rw [map_smul, map_smul, smul_mul_assoc, map_smul aug₁LM, smul_eq_mul, mul_smul, smul_add] }
  let hP : SP →ₗ[K] SP :=
    (TensorProduct.lift hBilin).comp
      ((GradedTensorProduct.of K (TauCeti.signedSymPiece G₁)
        (TauCeti.signedSymPiece Gₙ)).symm.toLinearMap.comp
          (TauCeti.SignedSym.ofProd G₁ Gₙ).toAlgHom.toLinearMap)
  have hhP_mul : ∀ (b : S₁) (a : Sₙ),
      hP (TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a) =
        TauCeti.SignedSym.inl G₁ Gₙ (h₁LM b) * TauCeti.SignedSym.inr G₁ Gₙ a +
          aug₁LM b • TauCeti.SignedSym.inr G₁ Gₙ (hₙLM a) := fun b a ↦ by
    rw [← TauCeti.SignedSym.prodEquiv_symm_tmul, ← TauCeti.SignedSym.toProd_apply]
    change TensorProduct.lift hBilin
      ((GradedTensorProduct.of K _ _).symm
        (TauCeti.SignedSym.ofProd G₁ Gₙ (TauCeti.SignedSym.toProd G₁ Gₙ (b ᵍ⊗ₜ[K] a)))) = _
    rw [TauCeti.SignedSym.ofProd_apply, TauCeti.SignedSym.toProd_apply, AlgEquiv.apply_symm_apply]
    exact TensorProduct.lift.tmul b a
  have haugP_mul_raw : ∀ (b : S₁) (a : Sₙ),
      (augP (TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a) : K) =
        (C₁.aug b : K) * (Cₙ.aug a : K) := fun b a ↦ by
    change toK (cdgaGradedLift (G₁.prod Gₙ) (groundCdga K) augGen haugGen_hom
      (TauCeti.SignedSym.inl G₁ Gₙ b * TauCeti.SignedSym.inr G₁ Gₙ a)) = _
    rw [map_mul, haug_inl, haug_inr]
    rfl
  have hprops := aplProdHomotopy_props C₁ Cₙ augP haugP_mul_raw hP hhP_mul
  { aug := augP
    homotopy := hP
    homotopy_mem := fun {m z} hz ↦ hprops.1 hz
    aug_algebraMap := fun r ↦ augP.toGradedAlgHom.toAlgHom.commutes r
    d_homotopy_add := fun z ↦ hprops.2 z }

private def contractibleOfIso {K : Type u} [CommRing K] {A B : CochainCDGA K}
    (f : A.Hom B) (g : B.Hom A)
    (hgf : ∀ a : A.Carrier, g (f a) = a)
    (CB : CochainContraction B) : CochainContraction A where
  aug := CB.aug.comp f
  homotopy := g.toGradedAlgHom.toAlgHom.toLinearMap.comp
    (CB.homotopy.comp f.toGradedAlgHom.toAlgHom.toLinearMap)
  homotopy_mem {_ a} ha :=
    g.toGradedAlgHom.map_mem (CB.homotopy_mem (f.toGradedAlgHom.map_mem ha))
  aug_algebraMap r := by
    rw [TauCeti.DGAlgHom.comp_apply]
    have hf : f (algebraMap K A.Carrier r) = algebraMap K B.Carrier r :=
      f.toGradedAlgHom.toAlgHom.commutes r
    rw [hf]
    exact CB.aug_algebraMap r
  d_homotopy_add a := by
    rw [TauCeti.DGAlgHom.comp_apply]
    dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom]
    let fAlg : A.Carrier →ₐ[K] B.Carrier := f.toGradedAlgHom.toAlgHom
    let gAlg : B.Carrier →ₐ[K] A.Carrier := g.toGradedAlgHom.toAlgHom
    have h1 : A.d (gAlg (CB.homotopy (fAlg a))) = gAlg (B.d (CB.homotopy (fAlg a))) :=
      g.map_d (CB.homotopy (f a))
    have h2 : fAlg (A.d a) = B.d (fAlg a) := (f.map_d a).symm
    let r₀ : K := CB.aug (f a)
    have hCB : B.d (CB.homotopy (fAlg a)) + CB.homotopy (B.d (fAlg a)) =
        fAlg a - algebraMap K B.Carrier r₀ := CB.d_homotopy_add (f a)
    change A.d (gAlg (CB.homotopy (fAlg a))) + gAlg (CB.homotopy (fAlg (A.d a))) =
      a - algebraMap K A.Carrier r₀
    rw [h1, h2, ← map_add gAlg, hCB, map_sub gAlg, gAlg.commutes]
    change g (f a) - algebraMap K A.Carrier r₀ = a - algebraMap K A.Carrier r₀
    rw [hgf a]

private def aplSuccSplitFwd (K : Type u) [CommRing K] (n : ℕ) :
    aplCoordGen K (n + 1) →ₗ[K] aplCoordGen K 1 × aplCoordGen K n :=
  LinearMap.coprod
    (Finsupp.linearCombination K
      (Fin.cases ((Finsupp.single 0 1, 0), 0) fun r ↦ (0, (Finsupp.single r 1, 0))))
    (Finsupp.linearCombination K
      (Fin.cases ((0, Finsupp.single 0 1), 0) fun r ↦ (0, (0, Finsupp.single r 1))))

private def aplSuccSplitInv (K : Type u) [CommRing K] (n : ℕ) :
    aplCoordGen K 1 × aplCoordGen K n →ₗ[K] aplCoordGen K (n + 1) :=
  LinearMap.coprod
    (LinearMap.coprod
      (Finsupp.linearCombination K fun _ : Fin 1 ↦ (Finsupp.single 0 1, 0))
      (Finsupp.linearCombination K fun _ : Fin 1 ↦ (0, Finsupp.single 0 1)))
    (LinearMap.coprod
      (Finsupp.linearCombination K fun r : Fin n ↦ (Finsupp.single r.succ 1, 0))
      (Finsupp.linearCombination K fun r : Fin n ↦ (0, Finsupp.single r.succ 1)))

private theorem aplSuccSplitInv_comp_fwd (K : Type u) [CommRing K] (n : ℕ) :
    (aplSuccSplitInv K n).comp (aplSuccSplitFwd K n) = LinearMap.id :=
  LinearMap.prod_ext
    (Finsupp.lhom_ext fun i c ↦ by
      rw [← Finsupp.smul_single_one i c, map_smul, map_smul]
      congr 1
      refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [aplSuccSplitFwd, aplSuccSplitInv])
    (Finsupp.lhom_ext fun i c ↦ by
      rw [← Finsupp.smul_single_one i c, map_smul, map_smul]
      congr 1
      refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [aplSuccSplitFwd, aplSuccSplitInv])

private theorem isHomogeneous_aplSuccSplitFwd (K : Type u) [CommRing K] (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (aplSuccSplitFwd K n)
      (aplCoordGrading K (n + 1)).piece
      ((aplCoordGrading K 1).prod (aplCoordGrading K n)).piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun p ⟨v, w⟩ hz ↦ by
    have hz_orig := hz
    rw [add_zero]
    rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz
    rcases eq_or_ne p 0 with rfl | hp0
    · have hw0 : w = 0 := by
        refine Finsupp.ext fun i ↦ ?_; by_contra hne
        have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz.2) i hne; omega
      rw [aplSuccSplitFwd, LinearMap.coprod_apply, hw0, map_zero, add_zero,
        Finsupp.linearCombination_apply]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      refine Fin.cases ?_ (fun r ↦ ?_) i
      · rw [Fin.cases_zero, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
        refine ⟨?_, zero_mem _⟩
        rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
        exact ⟨TauCeti.InternalGrading.single_mem_finsupp_piece 0 1, zero_mem _⟩
      · rw [Fin.cases_succ, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
        refine ⟨zero_mem _, ?_⟩
        rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
        exact ⟨TauCeti.InternalGrading.single_mem_finsupp_piece r 1, zero_mem _⟩
    · rcases eq_or_ne p 1 with rfl | hp1
      · have hv0 : v = 0 := by
          refine Finsupp.ext fun i ↦ ?_; by_contra hne
          have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz.1) i hne; omega
        rw [aplSuccSplitFwd, LinearMap.coprod_apply, hv0, map_zero, zero_add,
          Finsupp.linearCombination_apply]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        refine Fin.cases ?_ (fun r ↦ ?_) i
        · rw [Fin.cases_zero, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
          refine ⟨?_, zero_mem _⟩
          rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
          exact ⟨zero_mem _, TauCeti.InternalGrading.single_mem_finsupp_piece 0 1⟩
        · rw [Fin.cases_succ, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
          refine ⟨zero_mem _, ?_⟩
          rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
          exact ⟨zero_mem _, TauCeti.InternalGrading.single_mem_finsupp_piece r 1⟩
      · rw [eq_zero_of_mem_bot (aplCoordGrading_piece_of_ne K (n + 1) hp0 hp1) hz_orig, map_zero]
        exact zero_mem _

private theorem isHomogeneous_aplSuccSplitInv (K : Type u) [CommRing K] (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (aplSuccSplitInv K n)
      ((aplCoordGrading K 1).prod (aplCoordGrading K n)).piece
      (aplCoordGrading K (n + 1)).piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun p ⟨⟨v₁, w₁⟩, ⟨v₂, w₂⟩⟩ hz ↦ by
    rw [add_zero]
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz
    have hz₁_orig : (v₁, w₁) ∈ (aplCoordGrading K 1).piece p := hz.1
    have hz₂_orig : (v₂, w₂) ∈ (aplCoordGrading K n).piece p := hz.2
    rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz₂_orig
      have hw₁0 : w₁ = 0 := by
        refine Finsupp.ext fun i ↦ ?_; by_contra hne
        have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz.1.2) i hne; omega
      have hw₂0 : w₂ = 0 := by
        refine Finsupp.ext fun i ↦ ?_; by_contra hne
        have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz₂_orig.2) i hne; omega
      rw [aplSuccSplitInv, LinearMap.coprod_apply, LinearMap.coprod_apply, LinearMap.coprod_apply,
        hw₁0, hw₂0, map_zero, map_zero, add_zero, add_zero]
      refine add_mem ?_ ?_
      · rw [Finsupp.linearCombination_apply]
        refine Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ ?_
        rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
        exact ⟨TauCeti.InternalGrading.single_mem_finsupp_piece 0 1, zero_mem _⟩
      · rw [Finsupp.linearCombination_apply]
        refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
        rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
        exact ⟨TauCeti.InternalGrading.single_mem_finsupp_piece r.succ 1, zero_mem _⟩
    · rcases eq_or_ne p 1 with rfl | hp1
      · rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz₂_orig
        have hv₁0 : v₁ = 0 := by
          refine Finsupp.ext fun i ↦ ?_; by_contra hne
          have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz.1.1) i hne; omega
        have hv₂0 : v₂ = 0 := by
          refine Finsupp.ext fun i ↦ ?_; by_contra hne
          have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz₂_orig.1) i hne; omega
        rw [aplSuccSplitInv, LinearMap.coprod_apply, LinearMap.coprod_apply,
          LinearMap.coprod_apply, hv₁0, hv₂0, map_zero, map_zero, zero_add, zero_add]
        refine add_mem ?_ ?_
        · rw [Finsupp.linearCombination_apply]
          refine Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ ?_
          rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
          exact ⟨zero_mem _, TauCeti.InternalGrading.single_mem_finsupp_piece 0 1⟩
        · rw [Finsupp.linearCombination_apply]
          refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
          rw [aplCoordGrading_def, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
          exact ⟨zero_mem _, TauCeti.InternalGrading.single_mem_finsupp_piece r.succ 1⟩
      · have hz₁0 : (v₁, w₁) = 0 :=
          eq_zero_of_mem_bot (aplCoordGrading_piece_of_ne K 1 hp0 hp1) hz₁_orig
        have hz₂0 : (v₂, w₂) = 0 :=
          eq_zero_of_mem_bot (aplCoordGrading_piece_of_ne K n hp0 hp1) hz₂_orig
        rw [hz₁0, hz₂0, Prod.mk_zero_zero, map_zero]
        exact zero_mem _

private theorem aplSuccSplitFwd_genDiff (K : Type u) [CommRing K] (n : ℕ)
    (v w : Fin (n + 1) →₀ K) :
    ((0, (aplSuccSplitFwd K n (v, w)).1.1), (0, (aplSuccSplitFwd K n (v, w)).2.1)) =
      aplSuccSplitFwd K n (0, v) := by
  let lhsLM : (Fin (n + 1) →₀ K) →ₗ[K] aplCoordGen K 1 × aplCoordGen K n :=
    { toFun := fun u ↦
        ((0, (aplSuccSplitFwd K n (u, 0)).1.1), (0, (aplSuccSplitFwd K n (u, 0)).2.1))
      map_add' := fun u₁ u₂ ↦ by
        have h : (u₁ + u₂, (0 : Fin (n + 1) →₀ K)) = (u₁, 0) + (u₂, 0) := by ext <;> simp
        rw [h, map_add]; ext <;> simp
      map_smul' := fun c u ↦ by
        have h : (c • u, (0 : Fin (n + 1) →₀ K)) = c • (u, 0) := by ext <;> simp
        rw [h, map_smul]; ext <;> simp }
  let rhsLM : (Fin (n + 1) →₀ K) →ₗ[K] aplCoordGen K 1 × aplCoordGen K n :=
    (aplSuccSplitFwd K n).comp (LinearMap.inr K _ _)
  have hw_fst : (aplSuccSplitFwd K n (v, w)).1.1 = (aplSuccSplitFwd K n (v, 0)).1.1 ∧
      (aplSuccSplitFwd K n (v, w)).2.1 = (aplSuccSplitFwd K n (v, 0)).2.1 := by
    have hw0 : (aplSuccSplitFwd K n (0, w)).1.1 = 0 ∧
        (aplSuccSplitFwd K n (0, w)).2.1 = 0 := by
      induction w using Finsupp.induction_linear with
      | zero => simp [Prod.mk_zero_zero]
      | add w₁ w₂ hw₁ hw₂ =>
        have h : ((0 : Fin (n + 1) →₀ K), w₁ + w₂) = (0, w₁) + (0, w₂) := by ext <;> simp
        rw [h, map_add]; simp [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
      | single i c =>
        have h : ((0 : Fin (n + 1) →₀ K), Finsupp.single i c) =
            c • (0, Finsupp.single i 1) := by ext <;> simp
        rw [h, map_smul]
        refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [aplSuccSplitFwd]
    have hsplit : (v, w) = (v, 0) + (0, w) := by ext <;> simp
    rw [hsplit, map_add]
    exact ⟨by simp [hw0.1], by simp [hw0.2]⟩
  rw [hw_fst.1, hw_fst.2]
  have hLM : lhsLM = rhsLM := Finsupp.lhom_ext fun i c ↦ by
    rw [← Finsupp.smul_single_one i c, map_smul, map_smul]
    congr 1
    refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [lhsLM, rhsLM, aplSuccSplitFwd]
  exact LinearMap.congr_fun hLM v

private def aplSuccToProdHom (K : Type u) [CommRing K] (n : ℕ) :
    (aplSimplex K (n + 1)).Hom (aplProdCdga K n) :=
  let G_succ := aplCoordGrading K (n + 1)
  let GP := (aplCoordGrading K 1).prod (aplCoordGrading K n)
  let φ := TauCeti.SignedSym.gradedMap G_succ GP
    (aplSuccSplitFwd K n) (isHomogeneous_aplSuccSplitFwd K n)
  { toGradedAlgHom := φ
    map_d' := d_comp_gradedAlgHom (isHomogeneous_aplGenDiff K (n + 1)) (aplProdCdga K n) φ
      fun ⟨v, w⟩ ↦ by
        change TauCeti.SignedSym.liftDerivation _ _ (uzpow_one (-1))
            (TauCeti.SignedSym.gradedMap G_succ GP (aplSuccSplitFwd K n) _
              (TauCeti.SignedSym.generator G_succ (v, w))) =
          TauCeti.SignedSym.gradedMap G_succ GP (aplSuccSplitFwd K n) _
            (aplGenDiff K (n + 1) (v, w))
        rw [TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.gradedMap_apply,
          TauCeti.SignedSym.map_generator, aplGenDiff_apply, TauCeti.SignedSym.map_generator,
          TauCeti.SignedSym.liftDerivation_generator,
          TauCeti.SignedSym.prodDifferential_apply, aplGenDiff_apply, aplGenDiff_apply,
          TauCeti.SignedSym.inl_generator, TauCeti.SignedSym.inr_generator,
          ← map_add (TauCeti.SignedSym.generator GP)]
        congr 1
        rw [Prod.mk_add_mk, add_zero, zero_add]
        exact aplSuccSplitFwd_genDiff K n v w }

private theorem aplSuccSplitInv_genDiff (K : Type u) [CommRing K] (n : ℕ)
    (v₁ w₁ : Fin 1 →₀ K) (v₂ w₂ : Fin n →₀ K) :
    (0, (aplSuccSplitInv K n ((v₁, w₁), (v₂, w₂))).1) =
      aplSuccSplitInv K n ((0, v₁), (0, v₂)) := by
  have hw0 : (aplSuccSplitInv K n ((0, w₁), (0, w₂))).1 = 0 := by
    simp [aplSuccSplitInv, Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum]
  have hsplit : ((v₁, w₁), (v₂, w₂)) = ((v₁, 0), (v₂, 0)) + ((0, w₁), (0, w₂)) := by
    ext <;> simp
  rw [hsplit, map_add, Prod.fst_add, hw0, add_zero]
  have h1 : ∀ u : Fin 1 →₀ K,
      (0, (aplSuccSplitInv K n ((u, 0), (0, 0))).1) =
        aplSuccSplitInv K n ((0, u), (0, 0)) := fun u ↦ by
    induction u using Finsupp.induction_linear with
    | zero =>
      have hz1 : (((0 : Fin 1 →₀ K), (0 : Fin 1 →₀ K)),
          ((0 : Fin n →₀ K), (0 : Fin n →₀ K))) = 0 := rfl
      rw [hz1, map_zero]; rfl
    | add a b ha hb =>
      have h_a : (((a + b, (0 : Fin 1 →₀ K)), ((0 : Fin n →₀ K), (0 : Fin n →₀ K)))) =
          ((a, 0), (0, 0)) + ((b, 0), (0, 0)) := by ext <;> simp
      have h_b : ((((0 : Fin 1 →₀ K), a + b), ((0 : Fin n →₀ K), (0 : Fin n →₀ K)))) =
          ((0, a), (0, 0)) + ((0, b), (0, 0)) := by ext <;> simp
      rw [h_a, h_b, map_add, map_add, Prod.fst_add, ← ha, ← hb]; ext <;> simp
    | single i c =>
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have h_a : (((Finsupp.single (0 : Fin 1) c, (0 : Fin 1 →₀ K)),
          ((0 : Fin n →₀ K), (0 : Fin n →₀ K)))) =
          c • ((Finsupp.single 0 1, 0), (0, 0)) := by ext <;> simp
      have h_b : ((((0 : Fin 1 →₀ K), Finsupp.single (0 : Fin 1) c),
          ((0 : Fin n →₀ K), (0 : Fin n →₀ K)))) =
          c • ((0, Finsupp.single 0 1), (0, 0)) := by ext <;> simp
      rw [h_a, h_b, map_smul, map_smul]
      simp [aplSuccSplitInv]
  have h2 : ∀ u : Fin n →₀ K,
      (0, (aplSuccSplitInv K n ((0, 0), (u, 0))).1) =
        aplSuccSplitInv K n ((0, 0), (0, u)) := fun u ↦ by
    induction u using Finsupp.induction_linear with
    | zero =>
      have hz1 : (((0 : Fin 1 →₀ K), (0 : Fin 1 →₀ K)),
          ((0 : Fin n →₀ K), (0 : Fin n →₀ K))) = 0 := rfl
      rw [hz1, map_zero]; rfl
    | add a b ha hb =>
      have h_a : ((((0 : Fin 1 →₀ K), (0 : Fin 1 →₀ K)), (a + b, (0 : Fin n →₀ K)))) =
          ((0, 0), (a, 0)) + ((0, 0), (b, 0)) := by ext <;> simp
      have h_b : ((((0 : Fin 1 →₀ K), (0 : Fin 1 →₀ K)), ((0 : Fin n →₀ K), a + b))) =
          ((0, 0), (0, a)) + ((0, 0), (0, b)) := by ext <;> simp
      rw [h_a, h_b, map_add, map_add, Prod.fst_add, ← ha, ← hb]; ext <;> simp
    | single r c =>
      have h_a : ((((0 : Fin 1 →₀ K), (0 : Fin 1 →₀ K)),
          (Finsupp.single r c, (0 : Fin n →₀ K)))) =
          c • ((0, 0), (Finsupp.single r 1, 0)) := by ext <;> simp
      have h_b : ((((0 : Fin 1 →₀ K), (0 : Fin 1 →₀ K)),
          ((0 : Fin n →₀ K), Finsupp.single r c))) =
          c • ((0, 0), (0, Finsupp.single r 1)) := by ext <;> simp
      rw [h_a, h_b, map_smul, map_smul]
      simp [aplSuccSplitInv]
  have h12 : ((v₁, (0 : Fin 1 →₀ K)), (v₂, (0 : Fin n →₀ K))) =
      ((v₁, 0), (0, 0)) + ((0, 0), (v₂, 0)) := by ext <;> simp
  have h12' : (((0 : Fin 1 →₀ K), v₁), ((0 : Fin n →₀ K), v₂)) =
      ((0, v₁), (0, 0)) + ((0, 0), (0, v₂)) := by ext <;> simp
  rw [h12, h12', map_add, map_add, Prod.fst_add, ← h1 v₁, ← h2 v₂]
  ext <;> simp

private def aplProdToSuccHom (K : Type u) [CommRing K] (n : ℕ) :
    (aplProdCdga K n).Hom (aplSimplex K (n + 1)) :=
  let G_succ := aplCoordGrading K (n + 1)
  let GP := (aplCoordGrading K 1).prod (aplCoordGrading K n)
  let ψ := TauCeti.SignedSym.gradedMap GP G_succ
    (aplSuccSplitInv K n) (isHomogeneous_aplSuccSplitInv K n)
  { toGradedAlgHom := ψ
    map_d' := d_comp_gradedAlgHom
      (TauCeti.SignedSym.isHomogeneous_prodDifferential
        (isHomogeneous_aplGenDiff K 1) (isHomogeneous_aplGenDiff K n))
      (aplSimplex K (n + 1)) ψ fun ⟨⟨v₁, w₁⟩, ⟨v₂, w₂⟩⟩ ↦ by
        change TauCeti.SignedSym.liftDerivation _ _ (uzpow_one (-1))
            (TauCeti.SignedSym.gradedMap GP G_succ (aplSuccSplitInv K n) _
              (TauCeti.SignedSym.generator GP ((v₁, w₁), (v₂, w₂)))) =
          TauCeti.SignedSym.gradedMap GP G_succ (aplSuccSplitInv K n) _
            (TauCeti.SignedSym.prodDifferential (aplCoordGrading K 1) (aplCoordGrading K n)
              (aplGenDiff K 1) (aplGenDiff K n) ((v₁, w₁), (v₂, w₂)))
        rw [TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.map_generator,
          TauCeti.SignedSym.liftDerivation_generator, aplGenDiff_apply,
          TauCeti.SignedSym.prodDifferential_apply, aplGenDiff_apply, aplGenDiff_apply,
          TauCeti.SignedSym.inl_generator, TauCeti.SignedSym.inr_generator,
          ← map_add (TauCeti.SignedSym.generator GP),
          TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.map_generator]
        congr 1
        rw [Prod.mk_add_mk, add_zero, zero_add]
        exact aplSuccSplitInv_genDiff K n v₁ w₁ v₂ w₂ }

private def aplContractibleAll (K : Type u) [Field K] [CharZero K] :
    ∀ n : ℕ, CochainContraction (aplSimplex K n)
  | 0 => aplZeroContractible K
  | n + 1 =>
    contractibleOfIso (aplSuccToProdHom K n) (aplProdToSuccHom K n)
      (fun a ↦ by
        let compAlg : TauCeti.SignedSym (aplCoordGrading K (n + 1)) →ₐ[K]
            TauCeti.SignedSym (aplCoordGrading K (n + 1)) :=
          (aplProdToSuccHom K n).toGradedAlgHom.toAlgHom.comp
            (aplSuccToProdHom K n).toGradedAlgHom.toAlgHom
        have hc : compAlg = AlgHom.id K (TauCeti.SignedSym (aplCoordGrading K (n + 1))) :=
          TauCeti.SignedSym.hom_ext (aplCoordGrading K (n + 1)) fun z ↦ by
            dsimp only [compAlg]
            rw [AlgHom.id_apply]
            change TauCeti.SignedSym.gradedMap _ _ (aplSuccSplitInv K n) _
              (TauCeti.SignedSym.gradedMap _ _ (aplSuccSplitFwd K n) _
                (TauCeti.SignedSym.generator _ z)) = _
            rw [TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.gradedMap_apply,
              TauCeti.SignedSym.map_generator, TauCeti.SignedSym.map_generator,
              ← LinearMap.comp_apply (aplSuccSplitInv K n) (aplSuccSplitFwd K n) z,
              aplSuccSplitInv_comp_fwd, LinearMap.id_apply]
        exact AlgHom.congr_fun hc a)
      (aplProdContractible (aplOneContractible K) (aplContractibleAll K n))

/-- **Polynomial Poincaré Lemma** (Sullivan, 1977; Félix–Halperin–Thomas, *Rational Homotopy
Theory*, GTM 205, Lemma 10.4): over any field `K` of characteristic zero, the unit morphism
`groundToCdga (aplSimplex K n) : groundCdga K → aplSimplex K n` is a quasi-isomorphism for every
$n \ge 0$. -/
theorem aplSimplex_poincare {K : Type u} [Field K] [CharZero K] (n : ℕ) :
    IsQuasiIso (groundToCdga (aplSimplex K n)) :=
  isQuasiIso_groundToCdga_of_contractible (aplContractibleAll K n)

/-- Over any field `K` of characteristic zero, the origin vertex augmentation
`aplOriginAug K n : aplSimplex K n → groundCdga K` is a CDGA quasi-isomorphism. -/
theorem aplOriginAug_isQuasiIso {K : Type u} [Field K] [CharZero K] (n : ℕ) :
    IsQuasiIso (aplOriginAug K n) := fun k ↦ by
  have hunit := aplSimplex_poincare (K := K) n k
  have hcomp : (cohomologyLinearMap (aplOriginAug K n) k).comp
      (cohomologyLinearMap (groundToCdga (aplSimplex K n)) k) = LinearMap.id := by
    rw [← cohomologyLinearMap_comp, aplOriginAug_comp_groundToCdga, cohomologyLinearMap_id]
  let f := cohomologyLinearMap (aplOriginAug K n) k
  let g := cohomologyLinearMap (groundToCdga (aplSimplex K n)) k
  have hfg : ∀ x, f (g x) = x := fun x ↦ LinearMap.congr_fun hcomp x
  refine ⟨fun y₁ y₂ hy ↦ ?_, fun x ↦ ⟨g x, hfg x⟩⟩
  obtain ⟨x₁, rfl⟩ := hunit.2 y₁
  obtain ⟨x₂, rfl⟩ := hunit.2 y₂
  rw [hfg x₁, hfg x₂] at hy
  rw [hy]

/-- Over any field `K` of characteristic zero, $(A_{\mathrm{PL}})_n$ is quasi-isomorphic to the
ground field CDGA `groundCdga K`. -/
theorem aplSimplex_quasiIso_ground {K : Type u} [Field K] [CharZero K] (n : ℕ) :
    Nonempty (QuasiIso (groundCdga K) (aplSimplex K n)) :=
  ⟨⟨groundToCdga (aplSimplex K n), aplSimplex_poincare n⟩⟩

end RationalHomotopy
