module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Plinth Principality from Quotient Surjectivity

This module proves, under standard Lean axioms alone, that if a nonzero locally nilpotent
`k`-derivation `D` on `MvPolynomial (Fin 3) k` over a characteristic-zero field `k` admits a
`k`-algebra isomorphism `φ : MvPolynomial (Fin 2) k ≃ₐ[k] D.kerSubalgebra` such that the
induced
map on prime spectra `PrimeSpectrum.comap (D.kerSubalgebra.val.comp φ.toAlgHom).toRingHom` is
surjective, then `D.plinthIdeal` is a principal ideal of `D.kerSubalgebra`.

## Main declarations

- `PaperLib.AffineSurfaceFibration.isPrincipal_plinthIdeal_of_algEquiv_and_surjective_comap`:
  plinth principality from bivariate polynomial kernel and surjective quotient map on prime
  spectra, proved under standard Lean axioms.

- `plinth-principality:sec`
  module scope.
- `plinth-principality:thm-plinth-principality-from-surjective-comap`:
  `PaperLib.AffineSurfaceFibration.isPrincipal_plinthIdeal_of_algEquiv_and_surjective_comap`.

## References

- D. Daigle and S. Kaliman, *A note on locally nilpotent derivations and variables of $k[X,Y,Z]$*,
  Canad. Math. Bull. 52 (2009), no. 4, 535–543 (DOI: `10.4153/cmb-2009-054-5`).
- P. Bonnet, *Surjectivity of quotient maps for algebraic $(\mathbb{C}, +)$-actions and polynomial
  maps with contractible fibers*, Transformation Groups 7 (2002), no. 1, 3–14, Theorem 1.2
  (DOI: `10.1007/BF01253462`).
- G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, 2nd ed., Springer, 2017
  (DOI: `10.1007/978-3-662-55350-3`).
-/

public section

namespace PaperLib.AffineSurfaceFibration

/-! ### Lemma 1: Maximal ideals of `k[X_0, X_1]` -/

private theorem exists_span_pair_prime_of_isMaximal_poly_poly
    {k : Type*} [Field k] (M : Ideal (Polynomial (Polynomial k))) [M.IsMaximal] :
    ∃ x y : Polynomial (Polynomial k), M = Ideal.span {x, y} ∧ Prime x ∧ ¬ x ∣ y := by
  let M₀ : Ideal (Polynomial k) := M.comap Polynomial.C
  have hM₀_prime : M₀.IsPrime := Ideal.comap_isPrime Polynomial.C M
  have hM₀_ne_bot : M₀ ≠ ⊥ := by
    let : Field (Polynomial (Polynomial k) ⧸ M) := Ideal.Quotient.field M
    have hfin : Module.Finite k (Polynomial (Polynomial k) ⧸ M) := by
      have : Algebra.FiniteType k (Polynomial (Polynomial k)) := by
        let e : MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
          (MvPolynomial.finSuccEquiv k 1).trans
            (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))
        exact (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin 2) k)).equiv e
      have : Algebra.FiniteType k (Polynomial (Polynomial k) ⧸ M) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M) Ideal.Quotient.mk_surjective
      exact finite_of_finite_type_of_isJacobsonRing k (Polynomial (Polynomial k) ⧸ M)
    have hint : IsIntegral k (Ideal.Quotient.mk M (Polynomial.C Polynomial.X)) :=
      Algebra.IsIntegral.isIntegral _
    obtain ⟨P, hP_monic, hP_eval⟩ := hint
    have hP_mem : P ∈ M₀ := by
      change Polynomial.C P ∈ M
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hcomp : Polynomial.aeval (Ideal.Quotient.mk M (Polynomial.C Polynomial.X)) P =
          Ideal.Quotient.mk M (Polynomial.C P) := by
        have h1 : (Ideal.Quotient.mkₐ k M).comp (Polynomial.CAlgHom (R := k)) =
            Polynomial.aeval (Ideal.Quotient.mk M (Polynomial.C Polynomial.X)) := by
          apply Polynomial.algHom_ext
          simp
        exact (AlgHom.congr_fun h1 P).symm
      rw [← hcomp]
      simpa [Polynomial.aeval_def] using hP_eval
    intro hbot
    rw [hbot, Ideal.mem_bot] at hP_mem
    exact hP_monic.ne_zero hP_mem
  obtain ⟨f, hf_span⟩ := (IsPrincipalIdealRing.principal M₀).principal
  change M₀ = Ideal.span {f} at hf_span
  have hf_ne : f ≠ 0 := by
    rintro rfl
    apply hM₀_ne_bot
    rw [hf_span, Ideal.span_singleton_eq_bot]
  have hf_prime : Prime f := by
    rwa [← Ideal.span_singleton_prime hf_ne, ← hf_span]
  have hf_max : M₀.IsMaximal :=
    hf_span.symm ▸ PrincipalIdealRing.isMaximal_of_irreducible hf_prime.irreducible
  let : Field (Polynomial k ⧸ M₀) := Ideal.Quotient.field M₀
  let qMap : Polynomial (Polynomial k) →+* Polynomial (Polynomial k ⧸ M₀) :=
    Polynomial.mapRingHom (Ideal.Quotient.mk M₀)
  have hqMap_surj : Function.Surjective qMap :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hqMap_ker : RingHom.ker qMap = Ideal.span {Polynomial.C f} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hp
      have hcoeff : ∀ n, f ∣ p.coeff n := fun n ↦ by
        have h0 : Ideal.Quotient.mk M₀ (p.coeff n) = 0 := by
          have := congr_arg (fun r ↦ r.coeff n) hp
          simpa [qMap] using this
        rw [Ideal.Quotient.eq_zero_iff_mem, hf_span, Ideal.mem_span_singleton] at h0
        exact h0
      classical
      let g : Polynomial (Polynomial k) :=
        ∑ n ∈ p.support, Polynomial.monomial n (Classical.choose (hcoeff n))
      refine ⟨g, ?_⟩
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rw [Polynomial.coeff_C_mul]
      have hgn : g.coeff n =
          ∑ m ∈ p.support, (Polynomial.monomial m (Classical.choose (hcoeff m))).coeff n := by
        simp [g]
      rw [hgn]
      by_cases hn : n ∈ p.support
      · rw [Finset.sum_eq_single n]
        · rw [Polynomial.coeff_monomial_same]
          exact Classical.choose_spec (hcoeff n)
        · intro m _ hmn
          exact Polynomial.coeff_monomial_of_ne _ hmn.symm
        · intro h; exact False.elim (h hn)
      · rw [Polynomial.notMem_support_iff.mp hn]
        rw [Finset.sum_eq_zero, mul_zero]
        intro m hm
        exact Polynomial.coeff_monomial_of_ne _ (fun h : n = m ↦ hn (h ▸ hm))
    · rintro ⟨g, rfl⟩
      rw [map_mul]
      have hCf : qMap (Polynomial.C f) = 0 := by
        change Polynomial.map (Ideal.Quotient.mk M₀) (Polynomial.C f) = 0
        rw [Polynomial.map_C]
        have hf0 : Ideal.Quotient.mk M₀ f = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, hf_span]
          exact Ideal.subset_span rfl
        rw [hf0, map_zero]
      rw [hCf, zero_mul]
  have hCf_prime : Prime (Polynomial.C f) := by
    rw [← Ideal.span_singleton_prime (by simpa using hf_ne), ← hqMap_ker]
    exact RingHom.ker_isPrime qMap
  have hker_le : RingHom.ker qMap ≤ M := by
    rw [hqMap_ker, Ideal.span_singleton_le_iff_mem]
    change f ∈ M₀
    rw [hf_span]
    exact Ideal.subset_span rfl
  let M' : Ideal (Polynomial (Polynomial k ⧸ M₀)) := M.map qMap
  have hM'_ne_top : M' ≠ ⊤ := by
    intro htop
    have h1 : (1 : Polynomial (Polynomial k ⧸ M₀)) ∈ M' := htop ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective qMap hqMap_surj] at h1
    obtain ⟨a, haM, ha1⟩ := h1
    have hsub : 1 - a ∈ RingHom.ker qMap := by simp [ha1]
    have h1M : (1 : Polynomial (Polynomial k)) ∈ M := by
      have := M.add_mem (hker_le hsub) haM
      simpa using this
    exact ‹M.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
  have hM'_max : M'.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hM'_ne_top (Ideal.eq_top_of_isUnit_mem M' h1 isUnit_one),
      fun J x hMJ hxM hxJ ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := hqMap_surj x
    have hx₀M : x₀ ∉ M := fun hx₀ ↦ hxM (Ideal.mem_map_of_mem qMap hx₀)
    have hcomap_le : M ≤ J.comap qMap := by
      intro z hz
      exact hMJ (Ideal.mem_map_of_mem qMap hz)
    have h1_comap : (1 : Polynomial (Polynomial k)) ∈ J.comap qMap := by
      by_contra h1_not
      have hne : J.comap qMap ≠ ⊤ := fun htop ↦ h1_not (htop ▸ Submodule.mem_top)
      have heq := ‹M.IsMaximal›.eq_of_le hne hcomap_le
      exact hx₀M (heq ▸ hxJ)
    simpa using h1_comap
  obtain ⟨g', hg'_span⟩ := (IsPrincipalIdealRing.principal M').principal
  change M' = Ideal.span {g'} at hg'_span
  have hg'_ne : g' ≠ 0 := by
    rintro rfl
    have hbot : M' = ⊥ := by rw [hg'_span, Ideal.span_singleton_eq_bot]
    have hbot_max : (⊥ : Ideal (Polynomial (Polynomial k ⧸ M₀))).IsMaximal := hbot ▸ hM'_max
    have hne : Ideal.span {(Polynomial.X : Polynomial (Polynomial k ⧸ M₀))} ≠ ⊤ := by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      intro hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at hdeg
    have heq := hbot_max.eq_of_le hne bot_le
    exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp heq.symm)
  obtain ⟨y, hyM, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective qMap hqMap_surj).mp
    (hg'_span ▸ Ideal.subset_span (Set.mem_singleton g'))
  refine ⟨Polynomial.C f, y, ?_, hCf_prime, ?_⟩
  · refine le_antisymm ?_ (Ideal.span_le.mpr (by
      rintro z (rfl | rfl)
      · exact hker_le (by rw [hqMap_ker]; exact Ideal.subset_span rfl)
      · exact hyM))
    intro z hz
    have hqz : qMap z ∈ Ideal.span {g'} := hg'_span ▸ Ideal.mem_map_of_mem qMap hz
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp hqz
    obtain ⟨r, rfl⟩ := hqMap_surj r'
    have hker : z - y * r ∈ RingHom.ker qMap := by
      rw [RingHom.mem_ker, map_sub, map_mul, hy_eq, hr', sub_self]
    rw [hqMap_ker, Ideal.mem_span_singleton] at hker
    obtain ⟨w, hw⟩ := hker
    have hz_eq : z = Polynomial.C f * w + y * r := by
      calc z = (z - y * r) + y * r := (sub_add_cancel z _).symm
        _ = Polynomial.C f * w + y * r := by rw [hw]
    rw [hz_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right w _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right r _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro hdvd
    have h0 : qMap y = 0 := by
      rw [← RingHom.mem_ker, hqMap_ker, Ideal.mem_span_singleton]
      exact hdvd
    exact hg'_ne (hy_eq.symm.trans h0)

private theorem exists_span_pair_prime_of_isMaximal_mvPolynomial_fin_two
    {k : Type*} [Field k] (m : Ideal (MvPolynomial (Fin 2) k)) [m.IsMaximal] :
    ∃ x y : MvPolynomial (Fin 2) k, m = Ideal.span {x, y} ∧ Prime x ∧ ¬ x ∣ y := by
  let e : MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
    (MvPolynomial.finSuccEquiv k 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))
  let M : Ideal (Polynomial (Polynomial k)) := m.map e.toRingHom
  have hM_max : M.IsMaximal := (Ideal.isMaximal_map_iff_of_bijective _ e.bijective).mpr ‹_›
  obtain ⟨x', y', hspan', hx'_prime, hndvd'⟩ := exists_span_pair_prime_of_isMaximal_poly_poly M
  refine ⟨e.symm x', e.symm y', ?_, ?_, ?_⟩
  · have hm_eq : m = M.map e.symm.toRingHom := by
      rw [Ideal.map_map]
      have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
        RingHom.ext fun p ↦ by simp
      rw [hid, Ideal.map_id]
    rw [hm_eq, hspan', Ideal.map_span]
    congr 1
    ext p
    simp
  · exact (MulEquiv.prime_iff e.symm.toRingEquiv.toMulEquiv).mpr hx'_prime
  · intro hdvd
    exact hndvd' (by
      have := map_dvd e.toRingHom hdvd
      simpa using this)

/-! ### Lemma 2: Factoring out GCD of a nonzero ideal in a Noetherian UFD -/

private theorem exists_finset_gcd_of_gcdMonoid
    {A : Type*} [CommRing A] [GCDMonoid A] (s : Finset A) :
    ∃ g : A, (∀ x ∈ s, g ∣ x) ∧ (∀ d : A, (∀ x ∈ s, d ∣ x) → d ∣ g) := by
  classical
  refine Finset.induction_on s ⟨0, by simp, fun d _ ↦ dvd_zero d⟩ fun a s _ ih ↦ ?_
  obtain ⟨g, hg_dvd, hg_univ⟩ := ih
  refine ⟨gcd a g, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact gcd_dvd_left x g
    · exact dvd_trans (gcd_dvd_right a g) (hg_dvd x hxs)
  · intro d hd
    exact dvd_gcd (hd a (Finset.mem_insert_self a s))
      (hg_univ d fun x hx ↦ hd x (Finset.mem_insert_of_mem hx))

private theorem exists_gcd_colon_of_isNoetherian_ufd
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    (I : Ideal A) (hI : I ≠ ⊥) :
    ∃ (g : A) (J : Ideal A), g ≠ 0 ∧ (∀ a : A, a ∈ I ↔ ∃ b ∈ J, a = g * b) ∧
      (∀ d : A, (∀ b ∈ J, d ∣ b) → IsUnit d) := by
  classical
  let : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  obtain ⟨g, hg_s, hg_univ⟩ := exists_finset_gcd_of_gcdMonoid s
  have hg_dvd_mem : ∀ a ∈ I, g ∣ a := by
    intro a ha
    rw [← hs] at ha
    refine Submodule.span_induction ?_ (dvd_zero g) (fun _ _ _ _ hx hy ↦ dvd_add hx hy)
      (fun r _ _ hx ↦ dvd_mul_of_dvd_right hx r) ha
    exact hg_s
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hI
    rw [eq_bot_iff]
    intro a ha
    have := hg_dvd_mem a ha
    rw [hg0, zero_dvd_iff] at this
    exact this
  let J : Ideal A :=
    { carrier := {b : A | g * b ∈ I}
      add_mem' := fun ha hb ↦ by
        change g * (_ + _) ∈ I
        rw [mul_add]
        exact I.add_mem ha hb
      zero_mem' := by change g * 0 ∈ I; rw [mul_zero]; exact I.zero_mem
      smul_mem' := fun r b hb ↦ by
        change g * (r * b) ∈ I
        rw [mul_left_comm]
        exact I.mul_mem_left r hb }
  refine ⟨g, J, hg_ne,
    fun a ↦ ⟨fun ha ↦ ?_, fun ⟨b, hb, hEq⟩ ↦ hEq ▸ hb⟩, fun d hd ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := hg_dvd_mem a ha
    exact ⟨b, ha, rfl⟩
  · have hgd_dvd : ∀ x ∈ s, g * d ∣ x := fun x hx ↦ by
      have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
      obtain ⟨b, hb⟩ := hg_dvd_mem x hxI
      have hbJ : b ∈ J := by change g * b ∈ I; rwa [← hb]
      obtain ⟨c, hc⟩ := hd b hbJ
      exact ⟨c, by rw [hb, hc, mul_assoc]⟩
    have hgd_dvd_g : g * d ∣ g := hg_univ (g * d) hgd_dvd
    obtain ⟨u, hu⟩ := hgd_dvd_g
    have h1 : d * u = 1 := mul_left_cancel₀ hg_ne (by rw [mul_one, ← mul_assoc, ← hu])
    exact IsUnit.of_mul_eq_one u h1

/-! ### Lemma 3: Freeness of finitely generated modules with a regular pair -/

private theorem exists_linearEquiv_fin_of_regular_pair_local
    {R M : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x y : R} (hmax : IsLocalRing.maximalIdeal R = Ideal.span {x, y})
    (hx : ∀ m : M, x • m = 0 → m = 0)
    (hy : ∀ m m' : M, y • m = x • m' → ∃ m₀ : M, m = x • m₀) :
    ∃ r : ℕ, Nonempty ((Fin r → R) ≃ₗ[R] M) := by
  classical
  let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
  let Q := M ⧸ (𝔪 • (⊤ : Submodule R M))
  let : Module (R ⧸ 𝔪) Q :=
    inferInstanceAs (Module (R ⧸ 𝔪) (M ⧸ 𝔪 • (⊤ : Submodule R M)))
  let : IsScalarTower R (R ⧸ 𝔪) Q :=
    inferInstanceAs (IsScalarTower R (R ⧸ 𝔪) (M ⧸ 𝔪 • (⊤ : Submodule R M)))
  have hQ_fin : Module.Finite (R ⧸ 𝔪) Q :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ 𝔪) Q
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let r : ℕ := Module.finrank (R ⧸ 𝔪) Q
  let b : Module.Basis (Fin r) (R ⧸ 𝔪) Q := Module.finBasis (R ⧸ 𝔪) Q
  let qMk : M →ₗ[R] Q := (𝔪 • (⊤ : Submodule R M)).mkQ
  have hlift : ∀ i : Fin r, ∃ m : M, qMk m = b i :=
    fun i ↦ Submodule.mkQ_surjective _ (b i)
  let e : Fin r → M := fun i ↦ Classical.choose (hlift i)
  have he : ∀ i : Fin r, qMk (e i) = b i :=
    fun i ↦ Classical.choose_spec (hlift i)
  let Φ : (Fin r → R) →ₗ[R] M :=
    { toFun := fun v ↦ ∑ i : Fin r, v i • e i
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum, mul_smul] }
  have h𝔪_le_jac : 𝔪 ≤ Ring.jacobson R := (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, ← IsLocalRing.map_mkQ_eq_top]
    rw [eq_top_iff]
    intro q _
    have hrepr := b.sum_repr q
    have hlift_c : ∀ i : Fin r, ∃ c : R, Ideal.Quotient.mk 𝔪 c = b.repr q i :=
      fun i ↦ Ideal.Quotient.mk_surjective (b.repr q i)
    let v : Fin r → R := fun i ↦ Classical.choose (hlift_c i)
    have hv : ∀ i : Fin r, Ideal.Quotient.mk 𝔪 (v i) = b.repr q i :=
      fun i ↦ Classical.choose_spec (hlift_c i)
    refine ⟨Φ v, LinearMap.mem_range_self Φ v, ?_⟩
    change qMk (Φ v) = q
    rw [← hrepr]
    calc qMk (∑ i : Fin r, v i • e i)
        = ∑ i : Fin r, v i • qMk (e i) := by rw [map_sum]; simp_rw [map_smul]
      _ = ∑ i : Fin r, (Ideal.Quotient.mk 𝔪 (v i)) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [he i]
            exact (algebraMap_smul (R ⧸ 𝔪) (v i) (b i)).symm
      _ = ∑ i : Fin r, (b.repr q i) • b i := by simp_rw [hv]
  let K : Submodule R (Fin r → R) := LinearMap.ker Φ
  have hK_fg : K.FG := IsNoetherian.noetherian K
  have hK_le : K ≤ 𝔪 • K := by
    intro v hvK
    have hv_mem : ∀ i : Fin r, v i ∈ 𝔪 := by
      have h0 : qMk (Φ v) = 0 := by
        rw [LinearMap.mem_ker.mp hvK, map_zero]
      have hlin : ∑ i : Fin r, (Ideal.Quotient.mk 𝔪 (v i)) • b i = 0 := by
        calc ∑ i : Fin r, (Ideal.Quotient.mk 𝔪 (v i)) • b i
            = ∑ i : Fin r, v i • qMk (e i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [he i]
                exact algebraMap_smul (R ⧸ 𝔪) (v i) (b i)
          _ = qMk (Φ v) := by
                change _ = qMk (∑ i : Fin r, v i • e i)
                rw [map_sum]; simp_rw [map_smul]
          _ = 0 := h0
      have hzero := (Fintype.linearIndependent_iff.mp b.linearIndependent)
        (fun i ↦ Ideal.Quotient.mk 𝔪 (v i)) hlin
      intro i
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hzero i)
    have hv_decomp : ∀ i : Fin r, ∃ p : R × R, v i = x * p.1 + y * p.2 := fun i ↦ by
      have hmi : v i ∈ Ideal.span {x, y} := hmax ▸ hv_mem i
      rw [Ideal.mem_span_pair] at hmi
      obtain ⟨a, b', hab⟩ := hmi
      exact ⟨(a, b'), by linear_combination -hab⟩
    let a : Fin r → R := fun i ↦ (Classical.choose (hv_decomp i)).1
    let b' : Fin r → R := fun i ↦ (Classical.choose (hv_decomp i)).2
    have hv_eq : v = x • a + y • b' := by
      ext i
      exact Classical.choose_spec (hv_decomp i)
    have hΦv : x • Φ a + y • Φ b' = 0 := by
      have := LinearMap.mem_ker.mp hvK
      rwa [hv_eq, map_add, map_smul, map_smul] at this
    have hyb : y • Φ b' = x • (-Φ a) := by
      rw [smul_neg, eq_neg_iff_add_eq_zero, add_comm]
      exact hΦv
    obtain ⟨m₀, hm₀⟩ := hy (Φ b') (-Φ a) hyb
    obtain ⟨c, hc⟩ := hΦ_surj m₀
    have hw₁K : b' - x • c ∈ K := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hc, hm₀, sub_self]
    have hw₂K : a + y • c ∈ K := by
      rw [LinearMap.mem_ker]
      apply hx
      calc x • Φ (a + y • c)
          = x • Φ a + y • (x • Φ c) := by rw [map_add, map_smul, smul_add, smul_comm x y]
        _ = x • Φ a + y • Φ b' := by rw [hc, ← hm₀]
        _ = 0 := hΦv
    have hv_comb : v = x • (a + y • c) + y • (b' - x • c) := by
      ext i
      simp only [hv_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hv_comb]
    have hx_mem : x ∈ 𝔪 := by
      show x ∈ 𝔪; rw [show 𝔪 = Ideal.span {x, y} from hmax]
      exact Ideal.subset_span (Set.mem_insert x {y})
    have hy_mem : y ∈ 𝔪 := by
      show y ∈ 𝔪; rw [show 𝔪 = Ideal.span {x, y} from hmax]
      exact Ideal.subset_span (Set.mem_insert_of_mem x rfl)
    exact Submodule.add_mem _ (Submodule.smul_mem_smul hx_mem hw₂K)
      (Submodule.smul_mem_smul hy_mem hw₁K)
  have hK_bot : K = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 K hK_fg hK_le h𝔪_le_jac
  exact ⟨r, ⟨LinearEquiv.ofBijective Φ ⟨LinearMap.ker_eq_bot.mp hK_bot, hΦ_surj⟩⟩⟩

/-! ### Lemma 4: Abstract localized rank-2 contradiction and Daigle–Kaliman deduction -/

private theorem card_le_of_injective_pi
    {R : Type*} [CommRing R] [Nontrivial R] {m n : ℕ}
    (f : (Fin m → R) →ₗ[R] (Fin n → R)) (hf : Function.Injective f) : m ≤ n := by
  simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hf

private noncomputable def localizedLinearMapToLoc
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (S : Submonoid A) (f : M →ₗ[A] A) :
    LocalizedModule S M →ₗ[Localization S] Localization S :=
  (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M)
    (Algebra.linearMap A (Localization S)) f).extendScalarsOfIsLocalization S (Localization S)

private theorem localizedLinearMapToLoc_mk
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (S : Submonoid A) (f : M →ₗ[A] A) (b : M) (s : S) :
    localizedLinearMapToLoc S f (LocalizedModule.mk b s) = Localization.mk (f b) s := by
  have hs : IsUnit (algebraMap A (Localization S) s) := IsLocalization.map_units _ s
  apply hs.mul_left_cancel
  have h1 : algebraMap A (Localization S) s *
      localizedLinearMapToLoc S f (LocalizedModule.mk b s) =
      localizedLinearMapToLoc S f (LocalizedModule.mk b 1) := by
    rw [← smul_eq_mul, ← map_smul, algebraMap_smul, LocalizedModule.smul'_mk]
    congr 1
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul]
    rfl
  have h2 : localizedLinearMapToLoc S f (LocalizedModule.mk b 1) =
      algebraMap A (Localization S) (f b) := by
    change IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M)
      (Algebra.linearMap A (Localization S)) f (LocalizedModule.mkLinearMap S M b) = _
    rw [IsLocalizedModule.map_apply]
    rfl
  rw [h1, h2, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_mul_cancel_left]

private theorem module_finite_localizedModule
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (S : Submonoid A) : Module.Finite (Localization S) (LocalizedModule S M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  rw [Module.finite_def]
  refine ⟨s.image (LocalizedModule.mkLinearMap S M), ?_⟩
  rw [eq_top_iff]
  intro z _
  induction z using LocalizedModule.induction_on with
  | h b t =>
    have hb : b ∈ Submodule.span A (s : Set M) := hs.symm ▸ Submodule.mem_top
    have hmk : LocalizedModule.mk b t =
        Localization.mk (1 : A) t • LocalizedModule.mk b 1 := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [hmk]
    refine Submodule.smul_mem _ _ ?_
    change LocalizedModule.mkLinearMap S M b ∈ _
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · intro w hw
      exact Submodule.subset_span (Finset.mem_image_of_mem _ hw)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro w₁ w₂ _ _ hw₁ hw₂
      rw [map_add]; exact Submodule.add_mem _ hw₁ hw₂
    · intro a w _ hw
      rw [map_smul, ← algebraMap_smul (Localization S)]
      exact Submodule.smul_mem _ _ hw

private theorem mem_of_algebraMap_mem_maximalIdeal_atPrime
    {A : Type*} [CommRing A] (m : Ideal A) [m.IsPrime] {a : A}
    (ha : algebraMap A (Localization.AtPrime m) a ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime m)) : a ∈ m := by
  by_contra hnot
  exact IsLocalRing.notMem_maximalIdeal.mpr
    (IsLocalization.map_units (Localization.AtPrime m) (⟨a, hnot⟩ : m.primeCompl)) ha

private theorem eq_localization_mk_of_mul_eq
    {A : Type*} [CommRing A] (S : Submonoid A) {r : Localization S} {a : A} {t : S}
    (h : r * algebraMap A (Localization S) t = algebraMap A (Localization S) a) :
    r = Localization.mk a t := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.eq_mk'_iff_mul_eq.mpr h

/-- Abstract local contradiction: if a nonzero ideal `I` of a Noetherian UFD `A` arises as the
image of a linear map `δ : B₁ →ₗ[A] A` on an `A`-submodule `B₁ ≤ B`
containing `1` with `δ(1) = 0`, such that after factoring `I = g • J` with `gcd(J) = 1` and
choosing a maximal ideal `m ≥ J`, the localization `M := (B₁)_m` is free of rank `2` over `A_m`
and `m` is contracted from a prime ideal `Q` of `B`, then contradiction. -/
private theorem false_of_localized_rank_two_and_comap_eq
    {A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B] [Algebra A B]
    (B₁ : Submodule A B) (δ : B₁ →ₗ[A] A)
    (h1_mem : (1 : B) ∈ B₁) (hδ1 : δ ⟨1, h1_mem⟩ = 0)
    (I : Ideal A) (hI_ne : I ≠ ⊥) (hI_range : ∀ a : A, a ∈ I ↔ ∃ b : B₁, δ b = a)
    (g : A) (J : Ideal A) (hg_ne : g ≠ 0)
    (hIJ : ∀ a : A, a ∈ I ↔ ∃ b ∈ J, a = g * b)
    (hJ_gcd : ∀ d : A, (∀ b ∈ J, d ∣ b) → IsUnit d)
    (m : Ideal A) [hm_max : m.IsMaximal] (hJm : J ≤ m)
    (eM : (Fin 2 → Localization.AtPrime m) ≃ₗ[Localization.AtPrime m]
      LocalizedModule m.primeCompl B₁)
    (Q : Ideal B) (hQ_comap : Q.comap (algebraMap A B) = m) :
    False := by
  classical
  let δR : LocalizedModule m.primeCompl B₁ →ₗ[Localization.AtPrime m]
      Localization.AtPrime m :=
    localizedLinearMapToLoc m.primeCompl δ
  let b1 : B₁ := ⟨1, h1_mem⟩
  let oneM : LocalizedModule m.primeCompl B₁ := LocalizedModule.mk b1 1
  have hδR_one : δR oneM = 0 := by
    rw [localizedLinearMapToLoc_mk, hδ1, Localization.mk_zero]
  let e₀ : LocalizedModule m.primeCompl B₁ := eM (Pi.single 0 1)
  let e₁ : LocalizedModule m.primeCompl B₁ := eM (Pi.single 1 1)
  let α : Localization.AtPrime m := eM.symm oneM 0
  let β : Localization.AtPrime m := eM.symm oneM 1
  have honeM_decomp : oneM = α • e₀ + β • e₁ := by
    have hv : eM.symm oneM = α • Pi.single 0 1 + β • Pi.single 1 1 := by
      funext i; fin_cases i <;> simp [α, β]
    calc oneM = eM (eM.symm oneM) := (eM.apply_symm_apply oneM).symm
      _ = α • e₀ + β • e₁ := by rw [hv, map_add, map_smul, map_smul]
  have hδR_div_g : ∀ v : LocalizedModule m.primeCompl B₁,
      ∃ d ∈ J.map (algebraMap A (Localization.AtPrime m)),
        δR v = algebraMap A (Localization.AtPrime m) g * d := by
    intro v
    induction v using LocalizedModule.induction_on with
    | h b s =>
      have hI_mem : δ b ∈ I := (hI_range (δ b)).mpr ⟨b, rfl⟩
      obtain ⟨j, hjJ, hjEq⟩ := (hIJ (δ b)).mp hI_mem
      refine ⟨Localization.mk j s, ?_, ?_⟩
      · rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hjJ)
      · rw [localizedLinearMapToLoc_mk, hjEq, Localization.mk_eq_mk',
          IsLocalization.mk'_eq_mul_mk'_one, map_mul, mul_assoc,
          ← IsLocalization.mk'_eq_mul_mk'_one]
  obtain ⟨d₀, hd₀J, hd₀Eq⟩ := hδR_div_g e₀
  obtain ⟨d₁, hd₁J, hd₁Eq⟩ := hδR_div_g e₁
  have hgR_ne : algebraMap A (Localization.AtPrime m) g ≠ 0 := fun h0 ↦
    hg_ne (IsLocalization.injective (Localization.AtPrime m) m.primeCompl_le_nonZeroDivisors
      (by simpa using h0))
  have hJR_span : J.map (algebraMap A (Localization.AtPrime m)) = Ideal.span {d₀, d₁} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (by rintro z (rfl | rfl) <;> assumption))
    rw [Ideal.map_le_iff_le_comap]
    intro j hjJ
    obtain ⟨b, hb⟩ := (hI_range (g * j)).mp ((hIJ (g * j)).mpr ⟨j, hjJ, rfl⟩)
    let vb : LocalizedModule m.primeCompl B₁ := LocalizedModule.mk b 1
    let c₀' : Localization.AtPrime m := eM.symm vb 0
    let c₁' : Localization.AtPrime m := eM.symm vb 1
    have hvb : vb = c₀' • e₀ + c₁' • e₁ := by
      have hv : eM.symm vb = c₀' • Pi.single 0 1 + c₁' • Pi.single 1 1 := by
        funext i; fin_cases i <;> simp [c₀', c₁']
      calc vb = eM (eM.symm vb) := (eM.apply_symm_apply vb).symm
        _ = c₀' • e₀ + c₁' • e₁ := by rw [hv, map_add, map_smul, map_smul]
    have hδvb : δR vb = algebraMap A (Localization.AtPrime m) (g * j) := by
      rw [localizedLinearMapToLoc_mk, hb, Localization.mk_one_eq_algebraMap]
    have hmul_eq : algebraMap A (Localization.AtPrime m) g *
        algebraMap A (Localization.AtPrime m) j =
        algebraMap A (Localization.AtPrime m) g * (c₀' * d₀ + c₁' * d₁) := by
      calc algebraMap A (Localization.AtPrime m) g * algebraMap A (Localization.AtPrime m) j
          = algebraMap A (Localization.AtPrime m) (g * j) := (map_mul _ _ _).symm
        _ = δR vb := hδvb.symm
        _ = c₀' * δR e₀ + c₁' * δR e₁ := by rw [hvb, map_add, map_smul, map_smul]; simp
        _ = algebraMap A (Localization.AtPrime m) g * (c₀' * d₀ + c₁' * d₁) := by
              rw [hd₀Eq, hd₁Eq]; ring
    have hj_eq : algebraMap A (Localization.AtPrime m) j = c₀' * d₀ + c₁' * d₁ :=
      mul_left_cancel₀ hgR_ne hmul_eq
    change algebraMap A (Localization.AtPrime m) j ∈ Ideal.span {d₀, d₁}
    rw [hj_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hrel : α * d₀ + β * d₁ = 0 := by
    have hmul : algebraMap A (Localization.AtPrime m) g * (α * d₀ + β * d₁) = 0 := by
      calc algebraMap A (Localization.AtPrime m) g * (α * d₀ + β * d₁)
          = α * (algebraMap A (Localization.AtPrime m) g * d₀) +
            β * (algebraMap A (Localization.AtPrime m) g * d₁) := by ring
        _ = α * δR e₀ + β * δR e₁ := by rw [← hd₀Eq, ← hd₁Eq]
        _ = δR oneM := by rw [honeM_decomp, map_add, map_smul, map_smul]; simp
        _ = 0 := hδR_one
    exact (mul_eq_zero.mp hmul).resolve_left hgR_ne
  have hnot_princ : ∀ d : Localization.AtPrime m,
      J.map (algebraMap A (Localization.AtPrime m)) ≠ Ideal.span {d} := by
    intro d hspan
    obtain ⟨⟨u, s⟩, hu⟩ := IsLocalization.surj m.primeCompl d
    have hd_eq : d = IsLocalization.mk' (Localization.AtPrime m) u s :=
      IsLocalization.eq_mk'_iff_mul_eq.mpr hu
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hbot : J.map (algebraMap A (Localization.AtPrime m)) = ⊥ := by
        rw [hspan, hd_eq, hu0, IsLocalization.mk'_zero, Ideal.span_singleton_eq_bot]
      have hJ_bot : J = ⊥ := by
        rw [eq_bot_iff]
        intro b hb
        have h0 : algebraMap A (Localization.AtPrime m) b = 0 := by
          have : algebraMap A (Localization.AtPrime m) b ∈
              J.map (algebraMap A (Localization.AtPrime m)) := Ideal.mem_map_of_mem _ hb
          rwa [hbot, Ideal.mem_bot] at this
        exact IsLocalization.injective (Localization.AtPrime m) m.primeCompl_le_nonZeroDivisors
          (by simpa using h0)
      apply hI_ne
      rw [eq_bot_iff]
      intro a ha
      obtain ⟨b, hbJ, rfl⟩ := (hIJ a).mp ha
      rw [hJ_bot, Ideal.mem_bot] at hbJ
      rw [hbJ, mul_zero]
      exact Ideal.zero_mem _
    have hu_mem : u ∈ m := by
      have hd_mem : d ∈ m.map (algebraMap A (Localization.AtPrime m)) :=
        Ideal.map_mono hJm (hspan ▸ Ideal.subset_span rfl)
      rw [Localization.AtPrime.map_eq_maximalIdeal] at hd_mem
      have huR_mem : algebraMap A (Localization.AtPrime m) u ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
        rw [← hu]
        exact Ideal.mul_mem_right _ _ hd_mem
      exact mem_of_algebraMap_mem_maximalIdeal_atPrime m huR_mem
    have hq_ex : ∃ q : A, Prime q ∧ q ∈ m ∧ q ∣ u := by
      let fac := UniqueFactorizationMonoid.factors u
      have hassoc : Associated fac.prod u := UniqueFactorizationMonoid.factors_prod hu_ne
      have hprod_mem : fac.prod ∈ m := by
        obtain ⟨v, hv⟩ := hassoc
        have : fac.prod = u * (v⁻¹ : Aˣ) := by
          calc fac.prod = fac.prod * (v : A) * (v⁻¹ : Aˣ) := by simp [mul_assoc]
            _ = u * (v⁻¹ : Aˣ) := by rw [hv]
        rw [this]
        exact m.mul_mem_right _ hu_mem
      have hmem_ex : ∃ q ∈ fac, q ∈ m := by
        by_contra hnone
        push Not at hnone
        have hnot : fac.prod ∉ m :=
          (hm_max.isPrime.multiset_prod_mem_iff_exists_mem fac).not.mpr (by simpa using hnone)
        exact hnot hprod_mem
      obtain ⟨q, hq_fac, hq_m⟩ := hmem_ex
      have hq_irred : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_fac
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred
      have hq_dvd : q ∣ u := dvd_trans (Multiset.dvd_prod hq_fac) hassoc.dvd
      exact ⟨q, hq_prime, hq_m, hq_dvd⟩
    obtain ⟨q, hq_prime, hq_m, hq_dvd⟩ := hq_ex
    have hq_dvd_J : ∀ b ∈ J, q ∣ b := by
      intro b hbJ
      have hbR : algebraMap A (Localization.AtPrime m) b ∈ Ideal.span {d} :=
        hspan ▸ Ideal.mem_map_of_mem _ hbJ
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hbR
      obtain ⟨⟨c, t⟩, hc⟩ := IsLocalization.surj m.primeCompl r
      have hr_eq : r = IsLocalization.mk' (Localization.AtPrime m) c t :=
        IsLocalization.eq_mk'_iff_mul_eq.mpr hc
      have hmulR : algebraMap A (Localization.AtPrime m) ((t : A) * (s : A) * b) =
          algebraMap A (Localization.AtPrime m) (u * c) := by
        have h1 : algebraMap A (Localization.AtPrime m) b =
            IsLocalization.mk' (Localization.AtPrime m) (u * c) (s * t) := by
          rw [hr, hd_eq, hr_eq, ← IsLocalization.mk'_mul]
        have h2 := IsLocalization.mk'_spec' (Localization.AtPrime m) (u * c) (s * t)
        rw [← h1] at h2
        calc algebraMap A (Localization.AtPrime m) ((t : A) * (s : A) * b)
            = algebraMap A (Localization.AtPrime m) ((s * t : m.primeCompl) : A) *
                algebraMap A (Localization.AtPrime m) b := by
                simp [map_mul, mul_comm]
          _ = algebraMap A (Localization.AtPrime m) (u * c) := h2
      have hmulA : (t : A) * (s : A) * b = u * c :=
        IsLocalization.injective (Localization.AtPrime m) m.primeCompl_le_nonZeroDivisors hmulR
      have hq_dvd_lhs : q ∣ (t : A) * (s : A) * b := by
        rw [hmulA]
        exact dvd_mul_of_dvd_left hq_dvd c
      rcases hq_prime.dvd_or_dvd hq_dvd_lhs with hts | hb
      · rcases hq_prime.dvd_or_dvd hts with ⟨z, hz⟩ | ⟨z, hz⟩
        · exact absurd (hz ▸ m.mul_mem_right z hq_m) t.2
        · exact absurd (hz ▸ m.mul_mem_right z hq_m) s.2
      · exact hb
    exact hq_prime.not_isUnit (hJ_gcd q hq_dvd_J)
  have hα_mem : α ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    by_contra hα
    obtain ⟨uα, huα⟩ := IsLocalRing.notMem_maximalIdeal.mp hα
    have hd₀_mul : d₀ = -(↑uα⁻¹ * β) * d₁ := by
      have : (uα : Localization.AtPrime m) * d₀ = -(β * d₁) := by
        rw [huα]; linear_combination hrel
      calc d₀ = (↑uα⁻¹ : Localization.AtPrime m) *
            ((uα : Localization.AtPrime m) * d₀) := by
            simp [← mul_assoc]
        _ = -(↑uα⁻¹ * β) * d₁ := by rw [this]; ring
    apply hnot_princ d₁
    rw [hJR_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))
    rintro z (rfl | rfl)
    · rw [hd₀_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact Ideal.subset_span rfl
  have hβ_mem : β ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    by_contra hβ
    obtain ⟨uβ, huβ⟩ := IsLocalRing.notMem_maximalIdeal.mp hβ
    have hd₁_mul : d₁ = -(↑uβ⁻¹ * α) * d₀ := by
      have : (uβ : Localization.AtPrime m) * d₁ = -(α * d₀) := by
        rw [huβ]; linear_combination hrel
      calc d₁ = (↑uβ⁻¹ : Localization.AtPrime m) *
            ((uβ : Localization.AtPrime m) * d₁) := by
            simp [← mul_assoc]
        _ = -(↑uβ⁻¹ * α) * d₀ := by rw [this]; ring
    apply hnot_princ d₀
    rw [hJR_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))
    rintro z (rfl | rfl)
    · exact Ideal.subset_span rfl
    · rw [hd₁_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hmem_mk : ∀ r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m),
      ∃ (a : A) (t : m.primeCompl), a ∈ m ∧ r = Localization.mk a t := by
    intro r hr
    obtain ⟨⟨a, t⟩, ha⟩ := IsLocalization.surj m.primeCompl r
    have ha_mem : a ∈ m := mem_of_algebraMap_mem_maximalIdeal_atPrime m (by
      rw [← ha]
      exact Ideal.mul_mem_right _ _ hr)
    exact ⟨a, t, ha_mem, eq_localization_mk_of_mul_eq m.primeCompl ha⟩
  obtain ⟨a₀, t₀, ha₀m, hα_eq⟩ := hmem_mk α hα_mem
  obtain ⟨a₁, t₁, ha₁m, hβ_eq⟩ := hmem_mk β hβ_mem
  have he₀_ex : ∃ (c₀B : B₁) (s₀m : m.primeCompl),
      e₀ = LocalizedModule.mk c₀B s₀m := by
    induction e₀ using LocalizedModule.induction_on with | h c s => exact ⟨c, s, rfl⟩
  have he₁_ex : ∃ (c₁B : B₁) (s₁m : m.primeCompl),
      e₁ = LocalizedModule.mk c₁B s₁m := by
    induction e₁ using LocalizedModule.induction_on with | h c s => exact ⟨c, s, rfl⟩
  obtain ⟨c₀B, s₀m, he₀_eq⟩ := he₀_ex
  obtain ⟨c₁B, s₁m, he₁_eq⟩ := he₁_ex
  have hcomb : LocalizedModule.mk b1 1 =
      LocalizedModule.mk
        ((t₁ * s₁m : m.primeCompl) • (a₀ • c₀B) +
          (t₀ * s₀m : m.primeCompl) • (a₁ • c₁B))
        ((t₀ * s₀m) * (t₁ * s₁m)) := by
    calc LocalizedModule.mk b1 1
        = α • e₀ + β • e₁ := honeM_decomp
      _ = Localization.mk a₀ t₀ • LocalizedModule.mk c₀B s₀m +
            Localization.mk a₁ t₁ • LocalizedModule.mk c₁B s₁m := by
            rw [hα_eq, hβ_eq, he₀_eq, he₁_eq]
      _ = LocalizedModule.mk (a₀ • c₀B) (t₀ * s₀m) +
            LocalizedModule.mk (a₁ • c₁B) (t₁ * s₁m) := by
            rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk]
      _ = _ := by rw [LocalizedModule.mk_add_mk]
  rw [LocalizedModule.mk_eq] at hcomb
  obtain ⟨u, hu⟩ := hcomb
  let w : m.primeCompl := u * ((t₀ * s₀m) * (t₁ * s₁m))
  have hw_mem_Q : algebraMap A B (w : A) ∈ Q := by
    have hval : algebraMap A B (w : A) =
        algebraMap A B a₀ * (algebraMap A B ((u * (t₁ * s₁m) : m.primeCompl) : A) * c₀B.1) +
        algebraMap A B a₁ *
          (algebraMap A B ((u * (t₀ * s₀m) : m.primeCompl) : A) * c₁B.1) := by
      have h' := congr_arg Subtype.val hu
      simp only [b1, Submonoid.smul_def, Submodule.coe_smul_of_tower, Algebra.smul_def,
        Submonoid.coe_mul, OneMemClass.coe_one, map_mul, map_one, Submodule.coe_add,
        one_mul, mul_one, mul_add] at h'
      simp only [w, Submonoid.coe_mul, map_mul]
      linear_combination h'
    have ha₀Q : algebraMap A B a₀ ∈ Q := by
      change a₀ ∈ Q.comap (algebraMap A B)
      rwa [hQ_comap]
    have ha₁Q : algebraMap A B a₁ ∈ Q := by
      change a₁ ∈ Q.comap (algebraMap A B)
      rwa [hQ_comap]
    rw [hval]
    exact Q.add_mem (Q.mul_mem_right _ ha₀Q) (Q.mul_mem_right _ ha₁Q)
  have hw_mem_comap : (w : A) ∈ Q.comap (algebraMap A B) := hw_mem_Q
  rw [hQ_comap] at hw_mem_comap
  exact w.2 hw_mem_comap

/-- Abstract rank-2 freeness of a localized submodule `B₁ ≤ B` admitting an injective embedding
`B₁ ↪ A²`, a two-element linearly independent pair `(b₁, b₂)` in `B₁`, and a regular
generator pair `(x, y)` on `(B₁)_m`. -/
private theorem exists_rank_two_equiv_localized_abstract
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {B₁ : Type*} [AddCommGroup B₁] [Module A B₁]
    (ψ₀ ψ₁ : B₁ →ₗ[A] A)
    (hψ_inj : Function.Injective (LinearMap.pi ![ψ₀, ψ₁]))
    (b1 b2 : B₁)
    (hι_inj : ∀ a₀ a₁ : A, a₀ • b1 + a₁ • b2 = 0 → a₀ = 0 ∧ a₁ = 0)
    (m : Ideal A) [m.IsMaximal]
    {x y : A} (hm_eq : m = Ideal.span {x, y})
    (hx_reg : ∀ v : LocalizedModule m.primeCompl B₁,
      algebraMap A (Localization.AtPrime m) x • v = 0 → v = 0)
    (hy_reg : ∀ v w : LocalizedModule m.primeCompl B₁,
      algebraMap A (Localization.AtPrime m) y • v =
        algebraMap A (Localization.AtPrime m) x • w →
      ∃ v₀ : LocalizedModule m.primeCompl B₁,
        v = algebraMap A (Localization.AtPrime m) x • v₀) :
    Nonempty ((Fin 2 → Localization.AtPrime m) ≃ₗ[Localization.AtPrime m]
      LocalizedModule m.primeCompl B₁) := by
  classical
  have hB₁_fin : Module.Finite A B₁ := by
    have hnoeth : IsNoetherian A (Fin 2 → A) := inferInstance
    have hfg : (LinearMap.range (LinearMap.pi ![ψ₀, ψ₁])).FG := hnoeth.noetherian _
    have hfin_range : Module.Finite A (LinearMap.range (LinearMap.pi ![ψ₀, ψ₁])) :=
      Module.Finite.iff_fg.mpr hfg
    exact Module.Finite.equiv (LinearEquiv.ofInjective _ hψ_inj).symm
  have hR_noeth : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) inferInstance
  have hM_fin : Module.Finite (Localization.AtPrime m) (LocalizedModule m.primeCompl B₁) :=
    module_finite_localizedModule m.primeCompl
  have hmax_R : IsLocalRing.maximalIdeal (Localization.AtPrime m) =
      Ideal.span {algebraMap A (Localization.AtPrime m) x,
        algebraMap A (Localization.AtPrime m) y} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,
      congr_arg (Ideal.map (algebraMap A (Localization.AtPrime m))) hm_eq, Ideal.map_span]
    congr 1; ext r; simp
  obtain ⟨r, ⟨eM⟩⟩ := exists_linearEquiv_fin_of_regular_pair_local hmax_R hx_reg hy_reg
  let ιR : (Fin 2 → Localization.AtPrime m) →ₗ[Localization.AtPrime m]
      LocalizedModule m.primeCompl B₁ :=
    { toFun := fun v ↦ v 0 • LocalizedModule.mk b1 1 + v 1 • LocalizedModule.mk b2 1
      map_add' := fun v w ↦ by simp [add_smul]; abel
      map_smul' := fun c v ↦ by simp [smul_add, mul_smul] }
  have hιR_inj : Function.Injective ιR := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨⟨a₀, t₀⟩, hv₀⟩ := IsLocalization.surj m.primeCompl (v 0)
    obtain ⟨⟨a₁, t₁⟩, hv₁⟩ := IsLocalization.surj m.primeCompl (v 1)
    have h0' : v 0 = Localization.mk a₀ t₀ := eq_localization_mk_of_mul_eq m.primeCompl hv₀
    have h1' : v 1 = Localization.mk a₁ t₁ := eq_localization_mk_of_mul_eq m.primeCompl hv₁
    have hsum : LocalizedModule.mk ((t₁ : m.primeCompl) • (a₀ • b1) +
        (t₀ : m.primeCompl) • (a₁ • b2)) (t₀ * t₁) = LocalizedModule.mk 0 1 := by
      have hv_eq : ιR v =
          LocalizedModule.mk ((t₁ : m.primeCompl) • (a₀ • b1) +
            (t₀ : m.primeCompl) • (a₁ • b2)) (t₀ * t₁) := by
        simp only [ιR, LinearMap.coe_mk, AddHom.coe_mk]
        rw [h0', h1', LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk,
          mul_one, mul_one, LocalizedModule.mk_add_mk]
      rw [← hv_eq, hv, LocalizedModule.zero_mk]
    rw [LocalizedModule.mk_eq] at hsum
    obtain ⟨u, hu⟩ := hsum
    have hlin :
        ((u : A) * (t₁ : A) * a₀) • b1 + ((u : A) * (t₀ : A) * a₁) • b2 = 0 := by
      simpa [Submonoid.smul_def, smul_add, mul_smul, mul_assoc] using hu
    obtain ⟨h0, h1⟩ := hι_inj _ _ hlin
    have hu_ne : (u : A) ≠ 0 := fun h ↦ u.2 (h ▸ m.zero_mem)
    have ht₀_ne : (t₀ : A) ≠ 0 := fun h ↦ t₀.2 (h ▸ m.zero_mem)
    have ht₁_ne : (t₁ : A) ≠ 0 := fun h ↦ t₁.2 (h ▸ m.zero_mem)
    have ha₀0 : a₀ = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hu_ne ht₁_ne)
    have ha₁0 : a₁ = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hu_ne ht₀_ne)
    funext i; fin_cases i
    · change v 0 = 0; rw [h0', ha₀0, Localization.mk_zero]
    · change v 1 = 0; rw [h1', ha₁0, Localization.mk_zero]
  have h2_le_r : 2 ≤ r := card_le_of_injective_pi (eM.symm.toLinearMap.comp ιR)
    (eM.symm.injective.comp hιR_inj)
  let ψR : LocalizedModule m.primeCompl B₁ →ₗ[Localization.AtPrime m]
      (Fin 2 → Localization.AtPrime m) :=
    LinearMap.pi ![localizedLinearMapToLoc m.primeCompl ψ₀,
      localizedLinearMapToLoc m.primeCompl ψ₁]
  have hψR_inj : Function.Injective ψR := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    induction v using LocalizedModule.induction_on with
    | h b s =>
      have h0 : ψ₀ b = 0 := by
        have hi : IsLocalization.mk' (Localization.AtPrime m) (ψ₀ b) s = 0 := by
          have := congr_fun hv 0
          simpa [ψR, localizedLinearMapToLoc_mk, Localization.mk_eq_mk'] using this
        rw [IsLocalization.mk'_eq_zero_iff] at hi
        obtain ⟨t, ht⟩ := hi
        exact (mul_eq_zero.mp ht).resolve_left (fun h ↦ t.2 (h ▸ m.zero_mem))
      have h1 : ψ₁ b = 0 := by
        have hi : IsLocalization.mk' (Localization.AtPrime m) (ψ₁ b) s = 0 := by
          have := congr_fun hv 1
          simpa [ψR, localizedLinearMapToLoc_mk, Localization.mk_eq_mk'] using this
        rw [IsLocalization.mk'_eq_zero_iff] at hi
        obtain ⟨t, ht⟩ := hi
        exact (mul_eq_zero.mp ht).resolve_left (fun h ↦ t.2 (h ▸ m.zero_mem))
      have hb0 : LinearMap.pi ![ψ₀, ψ₁] b = 0 := by
        funext i; fin_cases i
        · exact h0
        · exact h1
      have : b = 0 := hψ_inj (hb0.trans (map_zero _).symm)
      rw [this, LocalizedModule.zero_mk]
  have hr_le_2 : r ≤ 2 := card_le_of_injective_pi (ψR.comp eM.toLinearMap)
    (hψR_inj.comp eM.injective)
  have hr_eq : r = 2 := le_antisymm hr_le_2 h2_le_r
  subst hr_eq
  exact ⟨eM⟩

/-! ### Lemma 5: Specialization to `MvPolynomial (Fin 3) k` -/

private def degOneSubmodule {k : Type*} [Field k]
    (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)) :
    Submodule D.kerSubalgebra (MvPolynomial (Fin 3) k) where
  carrier := {b | D b ∈ D.kerSubalgebra}
  add_mem' ha hb := by
    change D (_ + _) ∈ D.kerSubalgebra
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  zero_mem' := by
    change D 0 ∈ D.kerSubalgebra
    rw [map_zero]
    exact Subalgebra.zero_mem _
  smul_mem' a b hb := by
    change D ((a : MvPolynomial (Fin 3) k) * b) ∈ D.kerSubalgebra
    rw [D.map_mul_of_mem_kerSubalgebra_left a.2]
    exact Subalgebra.mul_mem _ a.2 hb

private noncomputable def degOneDerivMap {k : Type*} [Field k]
    (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)) :
    degOneSubmodule D →ₗ[D.kerSubalgebra] D.kerSubalgebra where
  toFun b := ⟨D b.1, b.2⟩
  map_add' b₁ b₂ := Subtype.ext (map_add D b₁.1 b₂.1)
  map_smul' a b := Subtype.ext (D.map_mul_of_mem_kerSubalgebra_left a.2 b.1)

private theorem false_of_degOne_data_abstract
    {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    [CommRing B] [IsDomain B] [Algebra A B]
    (hAB_inj : Function.Injective (algebraMap A B))
    (B₁ : Submodule A B) (ψ₀ δ : B₁ →ₗ[A] A)
    (hψ_inj : Function.Injective (LinearMap.pi ![ψ₀, δ]))
    (h1_mem : (1 : B) ∈ B₁) (hδ1 : δ ⟨1, h1_mem⟩ = 0)
    (b2 : B₁)
    (hι_inj : ∀ a₀ a₁ : A,
      a₀ • (⟨1, h1_mem⟩ : B₁) + a₁ • b2 = 0 → a₀ = 0 ∧ a₁ = 0)
    (I : Ideal A) (hI_ne : I ≠ ⊥) (hI_range : ∀ a : A, a ∈ I ↔ ∃ b : B₁, δ b = a)
    (g : A) (J : Ideal A) (hg_ne : g ≠ 0)
    (hIJ : ∀ a : A, a ∈ I ↔ ∃ b ∈ J, a = g * b)
    (hJ_gcd : ∀ d : A, (∀ b ∈ J, d ∣ b) → IsUnit d)
    (m : Ideal A) [m.IsMaximal] (hJm : J ≤ m)
    {x y : A} (hm_eq : m = Ideal.span {x, y}) (hx_prime : Prime x) (hxy_ndvd : ¬ x ∣ y)
    (hxB_prime : Prime (algebraMap A B x))
    (hx_dvd_iff : ∀ a : A, algebraMap A B x ∣ algebraMap A B a ↔ x ∣ a)
    (hB₁_div : ∀ b : B, algebraMap A B x * b ∈ B₁ → b ∈ B₁)
    (Q : Ideal B) (hQ_comap : Q.comap (algebraMap A B) = m) :
    False := by
  have hx_mem : x ∈ m := by rw [hm_eq]; exact Ideal.subset_span (Set.mem_insert x {y})
  have hreg_x : ∀ v : LocalizedModule m.primeCompl B₁,
      algebraMap A (Localization.AtPrime m) x • v = 0 → v = 0 := by
    intro v hv
    induction v using LocalizedModule.induction_on with
    | h b t =>
      rw [algebraMap_smul, LocalizedModule.smul'_mk] at hv
      have h0 : LocalizedModule.mk (x • b) t = LocalizedModule.mk 0 1 := by
        simpa [LocalizedModule.zero_mk] using hv
      rw [LocalizedModule.mk_eq] at h0
      obtain ⟨u, hu⟩ := h0
      have hB0 : algebraMap A B (u : A) * algebraMap A B x * b.1 = 0 := by
        have := congr_arg Subtype.val hu
        simpa [Submonoid.smul_def, Submodule.coe_smul_of_tower,
          Algebra.smul_def, mul_assoc] using this
      have hxB_ne : algebraMap A B x ≠ 0 :=
        fun h ↦ hx_prime.ne_zero (hAB_inj (h.trans (map_zero _).symm))
      have huB_ne : algebraMap A B (u : A) ≠ 0 := fun h ↦
        u.2 (by rw [hAB_inj (h.trans (map_zero _).symm)]; exact m.zero_mem)
      have hb0 : b = 0 :=
        Subtype.ext ((mul_eq_zero.mp hB0).resolve_left (mul_ne_zero huB_ne hxB_ne))
      rw [hb0, LocalizedModule.zero_mk]
  have hreg_y : ∀ v w : LocalizedModule m.primeCompl B₁,
      algebraMap A (Localization.AtPrime m) y • v =
        algebraMap A (Localization.AtPrime m) x • w →
      ∃ v₀ : LocalizedModule m.primeCompl B₁,
        v = algebraMap A (Localization.AtPrime m) x • v₀ := by
    intro v w hvw
    induction v using LocalizedModule.induction_on with
    | h b₁ s₁ =>
      induction w using LocalizedModule.induction_on with
      | h b₂ s₂ =>
        rw [algebraMap_smul, algebraMap_smul, LocalizedModule.smul'_mk,
          LocalizedModule.smul'_mk, LocalizedModule.mk_eq] at hvw
        obtain ⟨u, hu⟩ := hvw
        have hB_eq : algebraMap A B (u : A) * algebraMap A B (s₂ : A) *
            algebraMap A B y * b₁.1 =
            algebraMap A B (u : A) * algebraMap A B (s₁ : A) *
            algebraMap A B x * b₂.1 := by
          have := congr_arg Subtype.val hu
          have h' : algebraMap A B (u : A) *
              (algebraMap A B (s₂ : A) * (algebraMap A B y * b₁.1)) =
              algebraMap A B (u : A) *
              (algebraMap A B (s₁ : A) * (algebraMap A B x * b₂.1)) := by
            simpa [Submonoid.smul_def, Submodule.coe_smul_of_tower, Algebra.smul_def] using this
          linear_combination h'
        have hxB_dvd : algebraMap A B x ∣
            algebraMap A B (u : A) * algebraMap A B (s₂ : A) * algebraMap A B y * b₁.1 := by
          rw [hB_eq]
          exact ⟨algebraMap A B (u : A) * algebraMap A B (s₁ : A) * b₂.1, by ring⟩
        have hx_ndvd_u : ¬ algebraMap A B x ∣ algebraMap A B (u : A) := by
          rw [hx_dvd_iff]; rintro ⟨c, hc⟩; exact u.2 (hc ▸ m.mul_mem_right c hx_mem)
        have hx_ndvd_s₂ : ¬ algebraMap A B x ∣ algebraMap A B (s₂ : A) := by
          rw [hx_dvd_iff]; rintro ⟨c, hc⟩; exact s₂.2 (hc ▸ m.mul_mem_right c hx_mem)
        have hx_ndvd_y : ¬ algebraMap A B x ∣ algebraMap A B y := by
          rwa [hx_dvd_iff]
        have hx_dvd_b₁ : algebraMap A B x ∣ b₁.1 := by
          rcases hxB_prime.dvd_or_dvd hxB_dvd with h1 | hb₁
          · rcases hxB_prime.dvd_or_dvd h1 with h2 | hy_d
            · rcases hxB_prime.dvd_or_dvd h2 with hu_d | hs₂_d
              · exact absurd hu_d hx_ndvd_u
              · exact absurd hs₂_d hx_ndvd_s₂
            · exact absurd hy_d hx_ndvd_y
          · exact hb₁
        obtain ⟨b₀, hb₀⟩ := hx_dvd_b₁
        have hb₀_mem : b₀ ∈ B₁ := hB₁_div b₀ (hb₀ ▸ b₁.2)
        refine ⟨LocalizedModule.mk ⟨b₀, hb₀_mem⟩ s₁, ?_⟩
        rw [algebraMap_smul, LocalizedModule.smul'_mk]
        congr 1
        exact Subtype.ext (hb₀.trans (Algebra.smul_def x b₀).symm)
  obtain ⟨eM⟩ := exists_rank_two_equiv_localized_abstract ψ₀ δ hψ_inj
    ⟨1, h1_mem⟩ b2 hι_inj
    m hm_eq hreg_x hreg_y
  exact false_of_localized_rank_two_and_comap_eq B₁ δ h1_mem hδ1 I hI_ne hI_range g J hg_ne
    hIJ hJ_gcd m hJm eM Q hQ_comap

/-- **Plinth Principality from Bivariate Kernel and Quotient Surjectivity** (following Daigle and
Kaliman, *A note on locally nilpotent derivations and variables of $k[X,Y,Z]$*, Canad. Math. Bull.
52 (2009), no. 4, 535–543): over any characteristic-zero field `k`, if a nonzero locally nilpotent
`k`-derivation `D` on `MvPolynomial (Fin 3) k` has kernel isomorphic to `MvPolynomial (Fin 2) k`
via `φ` and the induced morphism `PrimeSpectrum.comap` on prime spectra is surjective, then
`D.plinthIdeal` is a principal ideal of `D.kerSubalgebra`. -/
theorem isPrincipal_plinthIdeal_of_algEquiv_and_surjective_comap
    {k : Type*} [Field k] [CharZero k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD_ne : D ≠ 0) (hD : D.IsLocallyNilpotent)
    (φ : MvPolynomial (Fin 2) k ≃ₐ[k] D.kerSubalgebra)
    (hsurj : Function.Surjective
      (PrimeSpectrum.comap (D.kerSubalgebra.val.comp φ.toAlgHom).toRingHom)) :
    D.plinthIdeal.IsPrincipal := by
  classical
  let : IsNoetherianRing D.kerSubalgebra :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin 2) k) φ.toRingEquiv
  let : UniqueFactorizationMonoid D.kerSubalgebra := D.uniqueFactorizationMonoid_kerSubalgebra hD
  have hI_ne : D.plinthIdeal ≠ ⊥ := by
    rw [ne_eq, D.plinthIdeal_eq_bot_iff hD]
    exact hD_ne
  obtain ⟨g, J, hg_ne, hIJ, hJ_gcd⟩ := exists_gcd_colon_of_isNoetherian_ufd D.plinthIdeal hI_ne
  by_cases hJ_top : J = ⊤
  · refine ⟨⟨g, ?_⟩⟩
    ext a
    rw [Submodule.mem_span_singleton, hIJ a]
    constructor
    · rintro ⟨b, _, rfl⟩
      exact ⟨b, mul_comm b g⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, hJ_top ▸ Submodule.mem_top, mul_comm b g⟩
  exfalso
  obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hJ_top
  have hm_span : ∃ x y : D.kerSubalgebra, m = Ideal.span {x, y} ∧ Prime x ∧ ¬ x ∣ y := by
    let m₀ : Ideal (MvPolynomial (Fin 2) k) := m.map φ.symm.toRingHom
    have hm₀_max : m₀.IsMaximal :=
      (Ideal.isMaximal_map_iff_of_bijective _ φ.symm.bijective).mpr hm_max
    obtain ⟨x₀, y₀, hm₀_eq, hx₀_prime, hndvd₀⟩ :=
      exists_span_pair_prime_of_isMaximal_mvPolynomial_fin_two m₀
    refine ⟨φ x₀, φ y₀, ?_,
      (MulEquiv.prime_iff φ.toRingEquiv.toMulEquiv).mpr hx₀_prime, ?_⟩
    · have hm_eq : m = m₀.map φ.toRingHom := by
        rw [Ideal.map_map]
        have hid : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun a ↦ by simp
        rw [hid, Ideal.map_id]
      rw [hm_eq, hm₀_eq, Ideal.map_span]
      congr 1; ext a; simp
    · intro hdvd
      exact hndvd₀ (by have := map_dvd φ.symm.toRingHom hdvd; simpa using this)
  obtain ⟨x, y, hm_eq, hx_prime, hxy_ndvd⟩ := hm_span
  have hc₀_ex : ∃ (c₀ : D.kerSubalgebra) (s₀ : MvPolynomial (Fin 3) k),
      c₀ ≠ 0 ∧ D s₀ = (c₀ : MvPolynomial (Fin 3) k) := by
    have hne_zero : ∃ c ∈ D.plinthIdeal, c ≠ 0 := by
      by_contra h
      push Not at h
      apply hI_ne
      rw [eq_bot_iff]
      intro c hc
      exact h c hc
    obtain ⟨c₀, hc₀I, hc₀_ne⟩ := hne_zero
    obtain ⟨s₀, hs₀⟩ := hc₀I
    exact ⟨c₀, s₀, hc₀_ne, hs₀⟩
  obtain ⟨c₀, s₀, hc₀_ne, hs₀⟩ := hc₀_ex
  have hψ_ker : ∀ b : degOneSubmodule D,
      (c₀ : MvPolynomial (Fin 3) k) * b.1 - D b.1 * s₀ ∈ D.kerSubalgebra := fun b ↦ by
    rw [Derivation.mem_kerSubalgebra_iff, map_sub,
      D.map_mul_of_mem_kerSubalgebra_left c₀.2,
      D.map_mul_of_mem_kerSubalgebra_left b.2, hs₀, mul_comm, sub_self]
  let ψ₀ : degOneSubmodule D →ₗ[D.kerSubalgebra] D.kerSubalgebra :=
    { toFun := fun b ↦ ⟨(c₀ : MvPolynomial (Fin 3) k) * b.1 - D b.1 * s₀, hψ_ker b⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (by
        change (c₀ : MvPolynomial (Fin 3) k) * (b₁.1 + b₂.1) - D (b₁.1 + b₂.1) * s₀ =
          ((c₀ : MvPolynomial (Fin 3) k) * b₁.1 - D b₁.1 * s₀) +
          ((c₀ : MvPolynomial (Fin 3) k) * b₂.1 - D b₂.1 * s₀)
        rw [map_add]; ring)
      map_smul' := fun a b ↦ Subtype.ext (by
        change (c₀ : MvPolynomial (Fin 3) k) * ((a : MvPolynomial (Fin 3) k) * b.1) -
            D ((a : MvPolynomial (Fin 3) k) * b.1) * s₀ =
          (a : MvPolynomial (Fin 3) k) * ((c₀ : MvPolynomial (Fin 3) k) * b.1 - D b.1 * s₀)
        rw [D.map_mul_of_mem_kerSubalgebra_left a.2]; ring) }
  have hψ_inj : Function.Injective (LinearMap.pi ![ψ₀, degOneDerivMap D]) := by
    intro b₁ b₂ heq
    apply Subtype.ext
    have h1 : D b₁.1 = D b₂.1 := congr_arg (fun v ↦ (v 1 : MvPolynomial (Fin 3) k)) heq
    have h0 : (c₀ : MvPolynomial (Fin 3) k) * b₁.1 - D b₁.1 * s₀ =
        (c₀ : MvPolynomial (Fin 3) k) * b₂.1 - D b₂.1 * s₀ :=
      congr_arg (fun v ↦ (v 0 : MvPolynomial (Fin 3) k)) heq
    rw [h1] at h0
    have hmul :
        (c₀ : MvPolynomial (Fin 3) k) * b₁.1 = (c₀ : MvPolynomial (Fin 3) k) * b₂.1 := by
      linear_combination h0
    exact mul_left_cancel₀ (fun h ↦ hc₀_ne (Subtype.ext h)) hmul
  have h1_mem : (1 : MvPolynomial (Fin 3) k) ∈ degOneSubmodule D := by
    change D 1 ∈ D.kerSubalgebra
    rw [Derivation.map_one_eq_zero]
    exact Subalgebra.zero_mem _
  have hs₀_mem : s₀ ∈ degOneSubmodule D := by
    change D s₀ ∈ D.kerSubalgebra; rw [hs₀]; exact c₀.2
  have hι_inj : ∀ a₀ a₁ : D.kerSubalgebra,
      a₀ • (⟨1, h1_mem⟩ : degOneSubmodule D) +
        a₁ • (⟨s₀, hs₀_mem⟩ : degOneSubmodule D) = 0 →
      a₀ = 0 ∧ a₁ = 0 := by
    intro a₀ a₁ hlin
    have hB : (a₀ : MvPolynomial (Fin 3) k) + (a₁ : MvPolynomial (Fin 3) k) * s₀ = 0 := by
      have := congr_arg Subtype.val hlin
      simpa [Submodule.coe_smul_of_tower, Algebra.smul_def] using this
    have hDB : (a₁ : MvPolynomial (Fin 3) k) * (c₀ : MvPolynomial (Fin 3) k) = 0 := by
      have := congr_arg D hB
      rw [map_add, map_zero, (D.mem_kerSubalgebra_iff a₀.1).mp a₀.2, zero_add,
        D.map_mul_of_mem_kerSubalgebra_left a₁.2, hs₀] at this
      exact this
    have ha₁0 : a₁ = 0 :=
      Subtype.ext ((mul_eq_zero.mp hDB).resolve_right (fun h ↦ hc₀_ne (Subtype.ext h)))
    have ha₀0 : a₀ = 0 := Subtype.ext (by simpa [ha₁0] using hB)
    exact ⟨ha₀0, ha₁0⟩
  let p₀ : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
    ⟨m.comap φ.toRingHom, Ideal.comap_isPrime φ.toRingHom m⟩
  obtain ⟨Q, hQ⟩ := hsurj p₀
  have hQ_comap : Q.asIdeal.comap (algebraMap D.kerSubalgebra (MvPolynomial (Fin 3) k)) = m := by
    have hcomp : (Q.asIdeal.comap D.kerSubalgebra.val.toRingHom).comap φ.toRingHom =
        m.comap φ.toRingHom := congr_arg PrimeSpectrum.asIdeal hQ
    ext a
    have := Set.ext_iff.mp (congr_arg SetLike.coe hcomp) (φ.symm a)
    simpa using this
  have hI_range : ∀ a : D.kerSubalgebra,
      a ∈ D.plinthIdeal ↔ ∃ b : degOneSubmodule D, degOneDerivMap D b = a := fun a ↦
    ⟨fun ⟨b, hb⟩ ↦
        ⟨⟨b, by change D b ∈ D.kerSubalgebra; rw [hb]; exact a.2⟩, Subtype.ext hb⟩,
     fun ⟨b, hb⟩ ↦ ⟨b.1, congr_arg Subtype.val hb⟩⟩
  have hB₁_div : ∀ b : MvPolynomial (Fin 3) k,
      algebraMap D.kerSubalgebra (MvPolynomial (Fin 3) k) x * b ∈ degOneSubmodule D →
      b ∈ degOneSubmodule D := by
    intro b hxb
    change D b ∈ D.kerSubalgebra
    by_cases hDb : D b = 0
    · rw [hDb]; exact Subalgebra.zero_mem _
    · have hmul : (x : MvPolynomial (Fin 3) k) * D b ∈ D.kerSubalgebra := by
        rw [← D.map_mul_of_mem_kerSubalgebra_left x.2]
        exact hxb
      exact ((D.mul_mem_kerSubalgebra_iff hD (fun h ↦ hx_prime.ne_zero (Subtype.ext h))
        hDb).mp hmul).2
  exact false_of_degOne_data_abstract Subtype.val_injective (degOneSubmodule D) ψ₀
    (degOneDerivMap D) hψ_inj h1_mem (Subtype.ext (Derivation.map_one_eq_zero D))
    ⟨s₀, hs₀_mem⟩ hι_inj D.plinthIdeal hI_ne hI_range g J hg_ne hIJ hJ_gcd m hJm hm_eq
    hx_prime hxy_ndvd ((D.prime_kerSubalgebra_iff hD x).mp hx_prime)
    (fun a ↦ (D.dvd_kerSubalgebra_iff hD x a).symm) hB₁_div Q.asIdeal hQ_comap


end PaperLib.AffineSurfaceFibration
