module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Two-Chart Dedekind Model and Exact Genus Formula

This file identifies finite Dedekind `k[x]`-models inside a one-variable function field `F / k`
with holomorphy rings and derives the exact linear-algebraic genus formula from the transition
matrix between the finite chart `R = holomorphyRing {P | x ∈ P.integers}` and the infinity chart
`Rinf = holomorphyRing {P | x⁻¹ ∈ P.integers}`:

* `AlgebraicGeometry.integralClosure_eq_holomorphyRing_of_dedekind`: any Dedekind `k`-subalgebra
  `R ⊆ F` with `IsFractionRing R F` containing `x` and integral over `k[x]` equals
  `holomorphyRing {P | x ∈ P.integers}`.
* `AlgebraicGeometry.twoChartGenusMatrix`: the explicit `(2 * m * D) × (m * (2 * D + 1))` matrix
  over `k` built from the coefficients of the transition polynomials `U i j`.
* `AlgebraicGeometry.genus_eq_of_twoChart_transition`: proves `finrank k⟮x⟯ F = m` and
  `genus k F = m * D + 1 - finrank k (ker (twoChartGenusMatrix m D U).mulVecLin)`.
-/

@[expose] public section

universe u

open TauCeti TauCeti.AlgebraicGeometry
open scoped Polynomial IntermediateField

namespace AlgebraicGeometry

section TwoChartGenus

/-- Helper: coefficient of a finite sum of polynomials. -/
private lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

/-- Helper: polynomial expansion up to any bound `M ≥ p.natDegree`. -/
private lemma poly_eq_sum_range_of_le {R : Type*} [Semiring R] (p : Polynomial R) {M : ℕ}
    (hM : p.natDegree ≤ M) :
    p = ∑ t ∈ Finset.range (M + 1), Polynomial.C (p.coeff t) * Polynomial.X ^ t := by
  ext d
  simp only [coeff_finset_sum_poly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hd : d < M + 1
  · rw [Finset.sum_eq_single d
      (fun t _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hd) hnot)]
    simp
  · rw [Finset.sum_eq_zero fun t ht ↦ by
      have : d ≠ t := by have := Finset.mem_range.mp ht; omega
      simp [this]]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Helper: every polynomial evaluation `aeval x p` lies in `k⟮x⟯`. -/
private lemma aeval_mem_adjoin_simple {k F : Type u} [Field k] [Field F] [Algebra k F]
    (x : F) (p : Polynomial k) : Polynomial.aeval x p ∈ k⟮x⟯ := by
  refine Polynomial.induction_on' p
    (fun q r hq hr ↦ by rw [map_add]; exact (k⟮x⟯).add_mem hq hr)
    (fun n a ↦ by
      rw [Polynomial.aeval_monomial]
      exact (k⟮x⟯).mul_mem ((k⟮x⟯).algebraMap_mem a)
        (pow_mem (IntermediateField.mem_adjoin_simple_self k x) n))

/-- Helper: every element of a finite-dimensional subalgebra of a field has its inverse inside
that subalgebra. -/
private lemma inv_mem_subalgebra_of_finite {K F : Type u} [Field K] [Field F] [Algebra K F]
    (S : Subalgebra K F) [FiniteDimensional K S] {w : F} (hw : w ∈ S) : w⁻¹ ∈ S := by
  by_cases hw0 : w = 0
  · rw [hw0, inv_zero]; exact S.zero_mem
  · have hint_w : IsIntegral K (⟨w, hw⟩ : S) := Algebra.IsIntegral.isIntegral _
    have hmin_ne : (minpoly K (⟨w, hw⟩ : S)).coeff 0 ≠ 0 := by
      have hirr := minpoly.irreducible hint_w
      intro h0
      have hdvd : Polynomial.X ∣ minpoly K (⟨w, hw⟩ : S) := Polynomial.X_dvd_iff.mpr h0
      have hX := Polynomial.prime_X.irreducible.dvd_symm hirr hdvd
      have h1 : Polynomial.aeval (⟨w, hw⟩ : S) (minpoly K (⟨w, hw⟩ : S)) = 0 :=
        minpoly.aeval _ _
      obtain ⟨u, hu⟩ := hX
      have : (⟨w, hw⟩ : S) = 0 := by
        have h2 := congrArg (Polynomial.aeval (⟨w, hw⟩ : S)) hu
        rw [map_mul, Polynomial.aeval_X, h1, zero_mul] at h2
        exact h2
      exact hw0 (congrArg Subtype.val this)
    let P := minpoly K (⟨w, hw⟩ : S)
    let qPoly : Polynomial K :=
      ∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff (i + 1)) * Polynomial.X ^ i
    have hP_eq : P = Polynomial.C (P.coeff 0) + Polynomial.X * qPoly := by
      ext d; cases d with
      | zero => simp [qPoly]
      | succ d =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_X_mul, qPoly, coeff_finset_sum_poly, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hd : d < P.natDegree
        · rw [Finset.sum_eq_single d
            (fun i _ hne ↦ by simp [hne.symm])
            (fun hnot ↦ absurd (Finset.mem_range.mpr hd) hnot)]
          simp
        · rw [Finset.sum_eq_zero fun i hi ↦ by
            have : d ≠ i := by have := Finset.mem_range.mp hi; omega
            simp [this]]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hev : Polynomial.aeval (⟨w, hw⟩ : S) P = 0 := minpoly.aeval _ _
    rw [hP_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
    have hval : algebraMap K F (P.coeff 0) + w * (Polynomial.aeval (⟨w, hw⟩ : S) qPoly : F) = 0 :=
      congrArg Subtype.val hev
    have hc0_ne : algebraMap K F (P.coeff 0) ≠ 0 :=
      (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr hmin_ne
    have hwinv :
        w⁻¹ = (((-(P.coeff 0)⁻¹ : K) • Polynomial.aeval (⟨w, hw⟩ : S) qPoly : S) : F) := by
      have hcoe : (((-(P.coeff 0)⁻¹ : K) • Polynomial.aeval (⟨w, hw⟩ : S) qPoly : S) : F) =
          -(algebraMap K F (P.coeff 0))⁻¹ * (Polynomial.aeval (⟨w, hw⟩ : S) qPoly : F) := by
        rw [Subalgebra.coe_smul, Algebra.smul_def, map_neg, map_inv₀]
      rw [hcoe]
      have h1 : w * (Polynomial.aeval (⟨w, hw⟩ : S) qPoly : F) = -algebraMap K F (P.coeff 0) := by
        linear_combination hval
      have h2 : w * (-(algebraMap K F (P.coeff 0))⁻¹ *
          (Polynomial.aeval (⟨w, hw⟩ : S) qPoly : F)) = 1 := by
        calc w * (-(algebraMap K F (P.coeff 0))⁻¹ *
              (Polynomial.aeval (⟨w, hw⟩ : S) qPoly : F))
            = -(algebraMap K F (P.coeff 0))⁻¹ *
                (w * (Polynomial.aeval (⟨w, hw⟩ : S) qPoly : F)) := by ring
          _ = -(algebraMap K F (P.coeff 0))⁻¹ * (-algebraMap K F (P.coeff 0)) := by rw [h1]
          _ = (algebraMap K F (P.coeff 0))⁻¹ * algebraMap K F (P.coeff 0) := by ring
          _ = 1 := inv_mul_cancel₀ hc0_ne
      exact inv_eq_of_mul_eq_one_right h2
    rw [hwinv]
    exact ((-(P.coeff 0)⁻¹ : K) • Polynomial.aeval (⟨w, hw⟩ : S) qPoly).2

/-- A Dedekind `k`-subalgebra `R ⊆ F` with fraction field `F` containing `x` and integral over
`k[x]` equals the holomorphy ring `{P : Place k F | x ∈ P.integers}`. -/
theorem integralClosure_eq_holomorphyRing_of_dedekind {k F : Type u} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {x : F} (R : Subalgebra k F)
    [IsDedekindDomain R] [IsFractionRing R F]
    (hxR : x ∈ R) (hint : ∀ r : R, IsIntegral (Algebra.adjoin k ({x} : Set F)) (r : F)) :
    R = holomorphyRing {P : Place k F | x ∈ P.integers} := by
  have _ : IsIntegrallyClosed R := inferInstance
  have _ : IsIntegrallyClosedIn R F :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp inferInstance
  rw [← holomorphyRing_setOf_subset_integers hF R]
  congr 1
  ext P
  constructor
  · intro hP; exact hP hxR
  · intro hxP z hz
    have hkx : ∀ r : ↥(Algebra.adjoin k ({x} : Set F)), (r : F) ∈ P.integers := by
      rintro ⟨y, hy⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hy
      obtain ⟨p, hp⟩ := hy
      change y ∈ P.integers
      rw [← hp]
      refine Polynomial.induction_on' p
        (fun q s hq hs ↦ by rw [map_add]; exact add_mem hq hs)
        (fun n a ↦ by
          rw [Polynomial.aeval_monomial]
          exact mul_mem (P.algebraMap_mem_integers a) (pow_mem hxP n))
    exact P.mem_integers_of_isIntegral (R := Algebra.adjoin k ({x} : Set F)) hkx (hint ⟨z, hz⟩)

/-- The explicit `(2 * m * D) × (m * (2 * D + 1))` linear system over `k` governing the genus of
a curve given by two Dedekind charts `R` (over `k[x]`, basis `e`) and `Rinf` (over `k[x⁻¹]`, basis
`e'`) with transition matrix `x ^ D * e i = ∑ j, U i j (x) * e' j` (`deg (U i j) ≤ 2 * D`). -/
def twoChartGenusMatrix {k : Type u} [CommRing k] (m D : ℕ)
    (U : Fin m → Fin m → Polynomial k) :
    Matrix (Fin m × Fin (2 * D)) (Fin m × Fin (2 * D + 1)) k :=
  Matrix.of fun row col ↦ (U col.1 row.1).coeff (2 * D + 1 + row.2.1 - col.2.1)

@[simp]
theorem twoChartGenusMatrix_apply {k : Type u} [CommRing k] (m D : ℕ)
    (U : Fin m → Fin m → Polynomial k)
    (row : Fin m × Fin (2 * D)) (col : Fin m × Fin (2 * D + 1)) :
    twoChartGenusMatrix m D U row col = (U col.1 row.1).coeff (2 * D + 1 + row.2.1 - col.2.1) :=
  rfl

/-- Helper: a `k[x]`-basis `e` of `R = holomorphyRing {P | x ∈ P.integers}` is a `k(x)`-basis of
`F`, hence `finrank k⟮x⟯ F = m`. -/
private theorem basis_holomorphy_is_kx_basis {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {x : F} (hx_tr : Transcendental k x) (hx0 : x ≠ 0)
    {m : ℕ} {R : Subalgebra k F}
    (hR_eq : R = holomorphyRing {P : Place k F | x ∈ P.integers})
    [Algebra (Polynomial k) R]
    (hXR : ∀ (p : Polynomial k) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    (e : Module.Basis (Fin m) (Polynomial k) R) :
    LinearIndependent k⟮x⟯ (fun i : Fin m ↦ (e i : F)) ∧
    Submodule.span k⟮x⟯ (Set.range fun i : Fin m ↦ (e i : F)) = ⊤ ∧
    Module.finrank k⟮x⟯ F = m := by
  classical
  have haeval_inj : Function.Injective (Polynomial.aeval (R := k) x) :=
    transcendental_iff_injective.mp hx_tr
  have he_li_kx : LinearIndependent k⟮x⟯ (fun i : Fin m ↦ (e i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hex_den : ∀ i : Fin m, ∃ p q : Polynomial k, q ≠ 0 ∧
        (c i : F) = Polynomial.aeval x p / Polynomial.aeval x q := by
      intro i
      have hmem : (c i : F) ∈ k⟮x⟯ := (c i).2
      rw [IntermediateField.mem_adjoin_simple_iff] at hmem
      obtain ⟨p, q, hpq⟩ := hmem
      by_cases hq : q = 0
      · refine ⟨0, 1, one_ne_zero, ?_⟩
        rw [hpq, hq, map_zero, div_zero, zero_div]
      · exact ⟨p, q, hq, hpq⟩
    choose p q hq_ne hcq using hex_den
    let Q : Polynomial k := ∏ i : Fin m, q i
    let r : Fin m → Polynomial k := fun i ↦ p i * ∏ j ∈ Finset.univ.erase i, q j
    have hsum0 : (∑ i : Fin m, r i • e i : R) = 0 := by
      apply Subtype.ext
      rw [Subalgebra.coe_zero,
        show ((∑ i : Fin m, r i • e i : R) : F) = ∑ i : Fin m, ((r i • e i : R) : F) from
          map_sum R.val _ _]
      have h1 : ∀ i : Fin m, ((r i • e i : R) : F) =
          Polynomial.aeval x Q * ((c i : F) * (e i : F)) := by
        intro i
        rw [hXR, hcq i]
        have hQ_split : Polynomial.aeval x Q =
            Polynomial.aeval x (q i) * Polynomial.aeval x (∏ j ∈ Finset.univ.erase i, q j) := by
          rw [← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hqi_ne : Polynomial.aeval x (q i) ≠ 0 := fun h0 ↦
          hq_ne i (haeval_inj (h0.trans (map_zero _).symm))
        dsimp only [r]
        rw [map_mul, hQ_split]
        field_simp [hqi_ne]
      simp_rw [h1]
      rw [← Finset.mul_sum]
      have hc' : ∑ i : Fin m, (c i : F) * (e i : F) = 0 := by simpa [Algebra.smul_def] using hc
      rw [hc', mul_zero]
    intro i
    have hri0 : r i = 0 := by
      have h := congrArg (fun z : R ↦ e.repr z i) hsum0
      simp only [map_sum, map_zero] at h
      change (Finsupp.applyAddHom i) (∑ j : Fin m, e.repr (r j • e j)) = 0 at h
      rw [map_sum, Finset.sum_eq_single i
        (fun j _ hne ↦ by
          change e.repr (r j • e j) i = 0
          rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply,
            e.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ i) hnot)] at h
      simpa using h
    have hprod_ne : (∏ j ∈ Finset.univ.erase i, q j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq_ne j
    have hpi0 : p i = 0 := (mul_eq_zero.mp hri0).resolve_right hprod_ne
    apply Subtype.ext
    rw [hcq i, hpi0, map_zero, zero_div]; rfl
  have he_span_kx : Submodule.span k⟮x⟯ (Set.range fun i : Fin m ↦ (e i : F)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hS_ne : ({P : Place k F | x ∈ P.integers} : Set (Place k F))ᶜ.Nonempty := by
      have hdeg_pos : 0 < (Divisor.poles hF (Units.mk0 x hx0)).degree := by
        rw [Divisor.degree_poles hF (Units.mk0 x hx0) hx_tr]
        have : 0 < Module.finrank k⟮x⟯ F := by
          have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx_tr
          exact Module.finrank_pos
        exact_mod_cast this
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : Divisor.poles hF (Units.mk0 x hx0) = 0 := by
        ext P
        have hxP : x ∈ P.integers := by
          by_contra hnot
          have : P ∈ ({P : Place k F | x ∈ P.integers} : Set (Place k F))ᶜ := hnot
          rw [hempty] at this; exact this
        have hord := P.mem_integers_iff_ord_nonneg.mp hxP
        simp only [Divisor.coeff_poles, Units.val_mk0]
        change max (-P.ord x) 0 = 0
        omega
      rw [h0, Divisor.degree_zero] at hdeg_pos
      omega
    obtain ⟨P₀, hP₀⟩ := hS_ne
    obtain ⟨b, hb0, hb_hol, hbz_hol⟩ :=
      exists_ne_zero_mem_holomorphyRing_and_mul_mem hF hP₀ z
    have haR : b * z ∈ R := hR_eq ▸ hbz_hol
    have hbR : b ∈ R := hR_eq ▸ hb_hol
    have hmem_span : ∀ w : R,
        (w : F) ∈ Submodule.span k⟮x⟯ (Set.range fun i : Fin m ↦ (e i : F)) := by
      intro w
      have hw : (w : F) = ∑ i : Fin m, ((e.repr w i • e i : R) : F) := by
        conv_lhs => rw [← e.sum_repr w]
        exact map_sum R.val _ _
      rw [hw]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [hXR]
      exact Submodule.smul_mem _
        (⟨Polynomial.aeval x (e.repr w i), aeval_mem_adjoin_simple x (e.repr w i)⟩ : k⟮x⟯)
        (Submodule.subset_span ⟨i, rfl⟩)
    let A : Submodule k⟮x⟯ F := Submodule.span k⟮x⟯ (Set.range fun i : Fin m ↦ (e i : F))
    have hA_mul : ∀ u v : F, u ∈ A → v ∈ A → u * v ∈ A := by
      intro u v hu hv
      refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact A.add_mem ha hb)
        (fun c a _ ha ↦ by rw [Algebra.smul_mul_assoc]; exact A.smul_mem c ha) hu
      obtain ⟨i, rfl⟩ := ha
      refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact A.add_mem ha hb)
        (fun c a _ ha ↦ by rw [Algebra.mul_smul_comm]; exact A.smul_mem c ha) hv
      obtain ⟨j, rfl⟩ := hb
      exact hmem_span (e i * e j)
    let K_sub : Subalgebra k⟮x⟯ F :=
      { A with
        one_mem' := hmem_span 1
        mul_mem' := fun hu hv ↦ hA_mul _ _ hu hv
        algebraMap_mem' := fun c ↦ by
          have h1 : algebraMap k⟮x⟯ F c = c • (1 : F) := by simp [Algebra.smul_def]
          rw [h1]; exact A.smul_mem c (hmem_span 1) }
    have _ : FiniteDimensional k⟮x⟯ K_sub := by
      let ψ : (Fin m → k⟮x⟯) →ₗ[k⟮x⟯] K_sub :=
        Fintype.linearCombination k⟮x⟯ fun i : Fin m ↦
          (⟨(e i : F), Submodule.subset_span ⟨i, rfl⟩⟩ : K_sub)
      refine Module.Finite.of_surjective ψ ?_
      rintro ⟨w, hw⟩
      have hmemA : w ∈ A := hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hmemA
      obtain ⟨c, hc⟩ := hmemA
      refine ⟨c, Subtype.ext ?_⟩
      change ((∑ i : Fin m, c i • (⟨(e i : F), Submodule.subset_span ⟨i, rfl⟩⟩ : K_sub) : K_sub) :
        F) = w
      rw [show ((∑ i : Fin m, c i • (⟨(e i : F), Submodule.subset_span ⟨i, rfl⟩⟩ : K_sub) : K_sub) :
          F) = ∑ i : Fin m, c i • (e i : F) from map_sum K_sub.val _ _]
      exact hc
    have hz_eq : z = (b * z) * b⁻¹ := by field_simp [hb0]
    rw [hz_eq]
    exact K_sub.mul_mem (hmem_span ⟨b * z, haR⟩)
      (inv_mem_subalgebra_of_finite K_sub (hmem_span ⟨b, hbR⟩))
  let bF : Module.Basis (Fin m) k⟮x⟯ F := Module.Basis.mk he_li_kx (le_of_eq he_span_kx.symm)
  exact ⟨he_li_kx, he_span_kx, by rw [Module.finrank_eq_card_basis bF, Fintype.card_fin]⟩

/-- Helper: `x⁻¹ ^ K * aeval x g` lies in `aeval x⁻¹ (k[X])` iff `g` has degree at most `K`. -/
private theorem exists_aeval_inv_eq_iff {k F : Type u} [Field k] [Field F] [Algebra k F]
    {x : F} (hx_tr : Transcendental k x) (hx0 : x ≠ 0) (K : ℕ) (g : Polynomial k) :
    (∃ h : Polynomial k, Polynomial.aeval x⁻¹ h = x⁻¹ ^ K * Polynomial.aeval x g) ↔
      ∀ d : ℕ, K < d → g.coeff d = 0 := by
  have haeval_inj : Function.Injective (Polynomial.aeval (R := k) x) :=
    transcendental_iff_injective.mp hx_tr
  constructor
  · rintro ⟨h, hh⟩ d hd
    let M := h.natDegree
    let hrev : Polynomial k :=
      ∑ t ∈ Finset.range (M + 1), Polynomial.C (h.coeff t) * Polynomial.X ^ (M - t)
    have hhrev : Polynomial.aeval x hrev = x ^ M * Polynomial.aeval x⁻¹ h := by
      dsimp only [hrev]
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow h]
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hpow : x ^ M * (x⁻¹) ^ t = x ^ (M - t) := by
        rw [inv_pow]
        conv_lhs => rw [← Nat.sub_add_cancel htM]
        rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero t hx0), mul_one]
      calc algebraMap k F (h.coeff t) * x ^ (M - t)
          = algebraMap k F (h.coeff t) * (x ^ M * (x⁻¹) ^ t) := by rw [hpow]
        _ = x ^ M * (algebraMap k F (h.coeff t) * (x⁻¹) ^ t) := by ring
    have heqF : Polynomial.aeval x (Polynomial.X ^ K * hrev) =
        Polynomial.aeval x (Polynomial.X ^ M * g) := by
      rw [map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X, hhrev, hh]
      have hmul : x ^ K * (x ^ M * (x⁻¹ ^ K * Polynomial.aeval x g)) =
          (x ^ K * x⁻¹ ^ K) * (x ^ M * Polynomial.aeval x g) := by ring
      rw [hmul, inv_pow, mul_inv_cancel₀ (pow_ne_zero K hx0), one_mul]
    have heqP : Polynomial.X ^ K * hrev = Polynomial.X ^ M * g := haeval_inj heqF
    have hdeg_hrev : hrev.natDegree ≤ M :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ ↦
        le_trans (Polynomial.natDegree_C_mul_X_pow_le (h.coeff t) (M - t)) (Nat.sub_le M t)
    have hc := congrArg (fun p : Polynomial k ↦ p.coeff (d + M)) heqP
    rw [Polynomial.coeff_X_pow_mul] at hc
    have hLHS : (Polynomial.X ^ K * hrev).coeff (d + M) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ K) (q := hrev)
      rw [Polynomial.natDegree_X_pow] at h1
      omega
    rw [hLHS] at hc
    exact hc.symm
  · intro hg
    refine ⟨∑ t ∈ Finset.range (K + 1), Polynomial.C (g.coeff t) * Polynomial.X ^ (K - t), ?_⟩
    have hg_eq : g = ∑ t ∈ Finset.range (K + 1), Polynomial.C (g.coeff t) * Polynomial.X ^ t :=
      poly_eq_sum_range_of_le g (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg)
    conv_rhs => rw [hg_eq]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have hpow : x⁻¹ ^ (K - t) = x⁻¹ ^ K * x ^ t := by
      rw [inv_pow, inv_pow]
      conv_rhs => rw [← Nat.sub_add_cancel htK]
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero t hx0), mul_one]
    rw [hpow]; ring

/-- Helper: exact dimension of `L(N • (x)_∞)` for every `N ≥ D`. -/
private theorem dim_poles_eq_of_twoChart {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F)
    {x : F} (hx_tr : Transcendental k x) (hx0 : x ≠ 0)
    {m D : ℕ} {R Rinf : Subalgebra k F}
    (hR_eq : R = holomorphyRing {P : Place k F | x ∈ P.integers})
    (hRinf_eq : Rinf = holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers})
    [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R]
    (hXR : ∀ (p : Polynomial k) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    [Algebra (Polynomial k) Rinf] [IsScalarTower k (Polynomial k) Rinf]
    (hXRinf : ∀ (p : Polynomial k) (r : Rinf),
      ((p • r : Rinf) : F) = Polynomial.aeval x⁻¹ p * (r : F))
    (e : Module.Basis (Fin m) (Polynomial k) R)
    (e' : Module.Basis (Fin m) (Polynomial k) Rinf)
    (U V : Fin m → Fin m → Polynomial k)
    (hU_deg : ∀ i j : Fin m, (U i j).natDegree ≤ 2 * D)
    (hV_deg : ∀ j i : Fin m, (V j i).natDegree ≤ 2 * D)
    (hU_eq : ∀ i : Fin m,
      x ^ D * (e i : F) = ∑ j : Fin m, Polynomial.aeval x (U i j) * (e' j : F))
    (hV_eq : ∀ j : Fin m,
      x ^ D * (e' j : F) = ∑ i : Fin m, Polynomial.aeval x (V j i) * (e i : F))
    (he_li_kx : LinearIndependent k⟮x⟯ (fun i : Fin m ↦ (e i : F)))
    (he_span_kx : Submodule.span k⟮x⟯ (Set.range fun i : Fin m ↦ (e i : F)) = ⊤)
    (hfinrank : Module.finrank k⟮x⟯ F = m)
    (N : ℕ) (hDN : D ≤ N) :
    Divisor.dim ((N : ℤ) • Divisor.poles hF (Units.mk0 x hx0)) =
      m * (N - D) + Module.finrank k (LinearMap.ker (twoChartGenusMatrix m D U).mulVecLin) := by
  classical
  have haeval_inj : Function.Injective (Polynomial.aeval (R := k) x) :=
    transcendental_iff_injective.mp hx_tr
  let Px : Divisor k F := Divisor.poles hF (Units.mk0 x hx0)
  have hL_iff : ∀ f : F, f ∈ riemannRochSpace ((N : ℤ) • Px) ↔ f ∈ R ∧ x⁻¹ ^ N * f ∈ Rinf := by
    intro f
    rw [hR_eq, hRinf_eq, mem_holomorphyRing_iff_forall_ord_nonneg,
      mem_holomorphyRing_iff_forall_ord_nonneg]
    by_cases hf0 : f = 0
    · subst hf0
      simp only [Submodule.zero_mem, mul_zero, Place.ord_zero, le_refl, implies_true, and_self]
    · rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
      constructor
      · intro h
        refine ⟨fun P hPx ↦ ?_, fun P hPxinv ↦ ?_⟩
        · have h1 := h P
          simp only [Px, WeilDivisor.coeff_zsmul, Divisor.coeff_poles, Units.val_mk0] at h1
          have hordx : 0 ≤ P.ord x := P.mem_integers_iff_ord_nonneg.mp hPx
          have hmax : max (-P.ord x) 0 = 0 := by omega
          rw [hmax, mul_zero] at h1; omega
        · have h1 := h P
          simp only [Px, WeilDivisor.coeff_zsmul, Divisor.coeff_poles, Units.val_mk0] at h1
          have hordx : P.ord x ≤ 0 := by
            have := P.mem_integers_iff_ord_nonneg.mp hPxinv
            rw [P.ord_inv] at this; omega
          rw [P.ord_mul (pow_ne_zero N (inv_ne_zero hx0)) hf0, P.ord_pow, P.ord_inv]
          have hmax : max (-P.ord x) 0 = -P.ord x := by omega
          rw [hmax] at h1; omega
      · rintro ⟨h1, h2⟩ P
        simp only [Px, WeilDivisor.coeff_zsmul, Divisor.coeff_poles, Units.val_mk0]
        by_cases hord : 0 ≤ P.ord x
        · have hmax : max (-P.ord x) 0 = 0 := by omega
          rw [hmax, mul_zero]
          have := h1 P (P.mem_integers_iff_ord_nonneg.mpr hord)
          omega
        · push Not at hord
          have hord_inv : 0 ≤ P.ord x⁻¹ := by rw [P.ord_inv]; omega
          have h3 := h2 P (P.mem_integers_iff_ord_nonneg.mpr hord_inv)
          rw [P.ord_mul (pow_ne_zero N (inv_ne_zero hx0)) hf0, P.ord_pow, P.ord_inv] at h3
          have hmax : max (-P.ord x) 0 = -P.ord x := by omega
          rw [hmax]; omega
  have he'_li_kx : LinearIndependent k⟮x⟯ (fun j : Fin m ↦ (e' j : F)) := by
    have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx_tr
    have hsp : ⊤ ≤ Submodule.span k⟮x⟯ (Set.range fun j : Fin m ↦ (e' j : F)) := by
      rw [← he_span_kx, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hxD : (x ^ D)⁻¹ ∈ k⟮x⟯ :=
        (k⟮x⟯).inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self k x) D)
      have h1 : (e i : F) = (x ^ D)⁻¹ * ∑ j : Fin m, Polynomial.aeval x (U i j) * (e' j : F) := by
        rw [← hU_eq i, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero D hx0), one_mul]
      dsimp only
      rw [h1, Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hUj : Polynomial.aeval x (U i j) ∈ k⟮x⟯ := aeval_mem_adjoin_simple x (U i j)
      have hcoeff : (x ^ D)⁻¹ * Polynomial.aeval x (U i j) ∈ k⟮x⟯ := (k⟮x⟯).mul_mem hxD hUj
      have hsmul : (x ^ D)⁻¹ * (Polynomial.aeval x (U i j) * (e' j : F)) =
          (⟨(x ^ D)⁻¹ * Polynomial.aeval x (U i j), hcoeff⟩ : k⟮x⟯) • (e' j : F) := by
        rw [← mul_assoc]; rfl
      rw [hsmul]
      exact Submodule.smul_mem _ (⟨_, hcoeff⟩ : k⟮x⟯) (Submodule.subset_span ⟨j, rfl⟩)
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hsp
      (by rw [Fintype.card_fin, hfinrank])
  have hdeg_bound : ∀ (r : R), x⁻¹ ^ N * (r : F) ∈ Rinf →
      ∀ i : Fin m, ∀ d : ℕ, N + D < d → (e.repr r i).coeff d = 0 := by
    intro r hrinf
    let rinf : Rinf := ⟨x⁻¹ ^ N * (r : F), hrinf⟩
    let h : Fin m → Polynomial k := fun j ↦ e'.repr rinf j
    let M : ℕ := Finset.univ.sup fun j : Fin m ↦ (h j).natDegree
    have hM : ∀ j : Fin m, (h j).natDegree ≤ M := fun j ↦
      Finset.le_sup (f := fun j : Fin m ↦ (h j).natDegree) (Finset.mem_univ j)
    have hr_eq : (r : F) = ∑ i : Fin m, Polynomial.aeval x (e.repr r i) * (e i : F) := by
      conv_lhs => rw [← e.sum_repr r]
      rw [show ((∑ i : Fin m, e.repr r i • e i : R) : F) =
          ∑ i : Fin m, ((e.repr r i • e i : R) : F) from map_sum R.val _ _]
      exact Finset.sum_congr rfl fun i _ ↦ hXR _ _
    have hrinf_eq :
        x⁻¹ ^ N * (r : F) = ∑ j : Fin m, Polynomial.aeval x⁻¹ (h j) * (e' j : F) := by
      change (rinf : F) = _
      conv_lhs => rw [← e'.sum_repr rinf]
      rw [show ((∑ j : Fin m, e'.repr rinf j • e' j : Rinf) : F) =
          ∑ j : Fin m, ((e'.repr rinf j • e' j : Rinf) : F) from map_sum Rinf.val _ _]
      exact Finset.sum_congr rfl fun j _ ↦ hXRinf _ _
    let hrev : Fin m → Polynomial k := fun j ↦
      ∑ t ∈ Finset.range (M + 1), Polynomial.C ((h j).coeff t) * Polynomial.X ^ (M - t)
    have hhrev_eq : ∀ j : Fin m,
        Polynomial.aeval x (hrev j) = x ^ M * Polynomial.aeval x⁻¹ (h j) := fun j ↦ by
      dsimp only [hrev]
      conv_rhs => rw [poly_eq_sum_range_of_le (h j) (hM j)]
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hpow : x ^ M * x⁻¹ ^ t = x ^ (M - t) := by
        rw [inv_pow]
        conv_lhs => rw [← Nat.sub_add_cancel htM]
        rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero t hx0), mul_one]
      calc algebraMap k F ((h j).coeff t) * x ^ (M - t)
          = algebraMap k F ((h j).coeff t) * (x ^ M * x⁻¹ ^ t) := by rw [hpow]
        _ = x ^ M * (algebraMap k F ((h j).coeff t) * x⁻¹ ^ t) := by ring
    have hboth : ∑ i : Fin m,
          Polynomial.aeval x (Polynomial.X ^ (M + D) * e.repr r i) * (e i : F) =
        ∑ i : Fin m,
          Polynomial.aeval x (Polynomial.X ^ N * ∑ j : Fin m, hrev j * V j i) * (e i : F) := by
      have hL : ∑ i : Fin m,
            Polynomial.aeval x (Polynomial.X ^ (M + D) * e.repr r i) * (e i : F) =
          x ^ (M + D) * (r : F) := by
        rw [hr_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, Polynomial.aeval_X, mul_assoc]
      have hR : ∑ i : Fin m,
            Polynomial.aeval x (Polynomial.X ^ N * ∑ j : Fin m, hrev j * V j i) * (e i : F) =
          x ^ (M + D) * (r : F) := by
        have hr_from_inf :
            (r : F) = x ^ N * ∑ j : Fin m, Polynomial.aeval x⁻¹ (h j) * (e' j : F) := by
          rw [← hrinf_eq, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero N hx0), one_mul]
        rw [hr_from_inf]
        calc ∑ i : Fin m,
              Polynomial.aeval x (Polynomial.X ^ N * ∑ j : Fin m, hrev j * V j i) * (e i : F)
            = x ^ N * ∑ j : Fin m, Polynomial.aeval x (hrev j) *
                ∑ i : Fin m, Polynomial.aeval x (V j i) * (e i : F) := by
              have hstep : ∀ i : Fin m,
                  Polynomial.aeval x (Polynomial.X ^ N * ∑ j : Fin m, hrev j * V j i) * (e i : F) =
                  x ^ N * ∑ j : Fin m,
                    Polynomial.aeval x (hrev j) * (Polynomial.aeval x (V j i) * (e i : F)) :=
                fun i ↦ by
                  rw [map_mul, map_pow, Polynomial.aeval_X, map_sum, mul_assoc, Finset.sum_mul]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [map_mul, mul_assoc]
              simp_rw [hstep]
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
          _ = x ^ N * ∑ j : Fin m,
                (x ^ M * Polynomial.aeval x⁻¹ (h j)) * (x ^ D * (e' j : F)) := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hhrev_eq j, ← hV_eq j]
          _ = x ^ (M + D) * (x ^ N * ∑ j : Fin m, Polynomial.aeval x⁻¹ (h j) * (e' j : F)) := by
              rw [pow_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hL, hR]
    have hcoeff_eq : ∀ i : Fin m,
        Polynomial.X ^ (M + D) * e.repr r i =
          Polynomial.X ^ N * ∑ j : Fin m, hrev j * V j i := by
      have hlin : ∑ i : Fin m,
          (⟨Polynomial.aeval x (Polynomial.X ^ (M + D) * e.repr r i -
              Polynomial.X ^ N * ∑ j : Fin m, hrev j * V j i),
            aeval_mem_adjoin_simple x _⟩ : k⟮x⟯) • (e i : F) = 0 := by
        have h1 : ∀ i : Fin m,
            (⟨Polynomial.aeval x (Polynomial.X ^ (M + D) * e.repr r i -
                Polynomial.X ^ N * ∑ j : Fin m, hrev j * V j i),
              aeval_mem_adjoin_simple x _⟩ : k⟮x⟯) • (e i : F) =
            Polynomial.aeval x (Polynomial.X ^ (M + D) * e.repr r i) * (e i : F) -
              Polynomial.aeval x (Polynomial.X ^ N * ∑ j : Fin m, hrev j * V j i) * (e i : F) :=
          fun i ↦ by
            simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, map_sub, sub_mul]
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, hboth, sub_self]
      have hall := Fintype.linearIndependent_iff.mp he_li_kx _ hlin
      intro i
      have hi0 := congrArg Subtype.val (hall i)
      change Polynomial.aeval x _ = 0 at hi0
      exact sub_eq_zero.mp (haeval_inj (hi0.trans (map_zero _).symm))
    intro i d hd
    have hc := congrArg (fun p : Polynomial k ↦ p.coeff (d + (M + D))) (hcoeff_eq i)
    rw [Polynomial.coeff_X_pow_mul] at hc
    rw [hc]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hdeg_sum : (∑ j : Fin m, hrev j * V j i).natDegree ≤ M + 2 * D := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      have hh_deg : (hrev j).natDegree ≤ M :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ ↦
          le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.sub_le M t)
      have h1 := Polynomial.natDegree_mul_le (p := hrev j) (q := V j i)
      have h2 := hV_deg j i
      omega
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ N)
      (q := ∑ j : Fin m, hrev j * V j i)
    rw [Polynomial.natDegree_X_pow] at h1
    omega
  let M_inf := twoChartGenusMatrix m D U
  let polyOf :
      (Fin m → Fin (N - D) → k) × LinearMap.ker M_inf.mulVecLin → Fin m → Polynomial k :=
    fun qr i ↦
      (∑ t : Fin (N - D), Polynomial.C (qr.1 i t) * Polynomial.X ^ t.1) +
        Polynomial.X ^ (N - D) *
          ∑ t : Fin (2 * D + 1), Polynomial.C (qr.2.1 (i, t)) * Polynomial.X ^ t.1
  have hpolyOf_coeff : ∀ qr (i : Fin m) (d : ℕ),
      (polyOf qr i).coeff d =
        if hd1 : d < N - D then qr.1 i ⟨d, hd1⟩
        else if hd2 : d - (N - D) < 2 * D + 1 then qr.2.1 (i, ⟨d - (N - D), hd2⟩)
        else 0 := by
    intro qr i d
    dsimp only [polyOf]
    rw [Polynomial.coeff_add, coeff_finset_sum_poly, Polynomial.coeff_X_pow_mul']
    have hlow : (∑ t : Fin (N - D), (Polynomial.C (qr.1 i t) * Polynomial.X ^ t.1).coeff d) =
        if hd1 : d < N - D then qr.1 i ⟨d, hd1⟩ else 0 := by
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hd1 : d < N - D
      · simp only [hd1, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨d, hd1⟩ : Fin (N - D))
          (fun t _ hne ↦ by
            have : d ≠ t.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [this])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp
      · simp only [hd1, ↓reduceDIte]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have : d ≠ t.1 := by omega
        simp [this]
    rw [hlow]
    by_cases hd1 : d < N - D
    · have hnot : ¬ (N - D ≤ d) := by omega
      simp [hd1, hnot]
    · have hle : N - D ≤ d := by omega
      simp only [hd1, hle, ↓reduceDIte, ↓reduceIte, zero_add, coeff_finset_sum_poly,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hd2 : d - (N - D) < 2 * D + 1
      · simp only [hd2, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨d - (N - D), hd2⟩ : Fin (2 * D + 1))
          (fun t _ hne ↦ by
            have : d - (N - D) ≠ t.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [this])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp
      · simp only [hd2, ↓reduceDIte]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have : d - (N - D) ≠ t.1 := by omega
        simp [this]
  have hpolyOf_mem : ∀ qr,
      (∑ i : Fin m, Polynomial.aeval x (polyOf qr i) * (e i : F)) ∈
        riemannRochSpace ((N : ℤ) • Px) := by
    intro qr
    rw [hL_iff]
    have hmemR : (∑ i : Fin m, Polynomial.aeval x (polyOf qr i) * (e i : F)) ∈ R := by
      have heq : (∑ i : Fin m, Polynomial.aeval x (polyOf qr i) * (e i : F)) =
          ((∑ i : Fin m, polyOf qr i • e i : R) : F) := by
        rw [show ((∑ i : Fin m, polyOf qr i • e i : R) : F) =
            ∑ i : Fin m, ((polyOf qr i • e i : R) : F) from map_sum R.val _ _]
        exact Finset.sum_congr rfl fun i _ ↦ (hXR _ _).symm
      rw [heq]; exact (∑ i : Fin m, polyOf qr i • e i : R).2
    refine ⟨hmemR, ?_⟩
    have hexp : x⁻¹ ^ N * (∑ i : Fin m, Polynomial.aeval x (polyOf qr i) * (e i : F)) =
        ∑ j : Fin m, (x⁻¹ ^ (N + D) *
          Polynomial.aeval x (∑ i : Fin m, polyOf qr i * U i j)) * (e' j : F) := by
      have h1 : ∀ i : Fin m, (e i : F) =
          x⁻¹ ^ D * ∑ j : Fin m, Polynomial.aeval x (U i j) * (e' j : F) := fun i ↦ by
        rw [← hU_eq i, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero D hx0), one_mul]
      calc x⁻¹ ^ N * ∑ i : Fin m, Polynomial.aeval x (polyOf qr i) * (e i : F)
          = ∑ i : Fin m, ∑ j : Fin m,
              (x⁻¹ ^ (N + D) * Polynomial.aeval x (polyOf qr i * U i j)) * (e' j : F) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => rw [h1 i]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add, map_mul]; ring
        _ = ∑ j : Fin m, (x⁻¹ ^ (N + D) *
              Polynomial.aeval x (∑ i : Fin m, polyOf qr i * U i j)) * (e' j : F) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hexp]
    suffices hcoeff_zero : ∀ (j : Fin m) (d : ℕ), N + D < d →
        (∑ i : Fin m, polyOf qr i * U i j).coeff d = 0 by
      choose h hh using fun j : Fin m ↦
        (exists_aeval_inv_eq_iff hx_tr hx0 (N + D) _).mpr (hcoeff_zero j)
      have heq : (∑ j : Fin m, (x⁻¹ ^ (N + D) *
          Polynomial.aeval x (∑ i : Fin m, polyOf qr i * U i j)) * (e' j : F)) =
          ((∑ j : Fin m, h j • e' j : Rinf) : F) := by
        rw [show ((∑ j : Fin m, h j • e' j : Rinf) : F) =
            ∑ j : Fin m, ((h j • e' j : Rinf) : F) from map_sum Rinf.val _ _]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hXRinf, hh j]
      rw [heq]; exact (∑ j : Fin m, h j • e' j : Rinf).2
    intro j d hd
    rw [coeff_finset_sum_poly]
    by_cases hd_hi : d < N + 3 * D + 1
    · let s : Fin (2 * D) := ⟨d - (N + D + 1), by omega⟩
      have hker_row := congrFun (LinearMap.mem_ker.mp qr.2.2) (j, s)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
        M_inf, twoChartGenusMatrix_apply, Fintype.sum_prod_type] at hker_row
      rw [← hker_row]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (polyOf qr i).coeff a * (U i j).coeff b)]
      let f : ℕ → k := fun t ↦ (polyOf qr i).coeff t * (U i j).coeff (d - t)
      have hf0 : ∀ t ∈ Finset.range (d + 1), ¬ (N - D ≤ t ∧ t < N + D + 1) → f t = 0 := by
        intro t _ ht
        dsimp only [f]
        by_cases ht1 : t < N - D
        · have hU0 : (U i j).coeff (d - t) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hU_deg i j) (by omega))
          rw [hU0, mul_zero]
        · have hnot2 : ¬ t - (N - D) < 2 * D + 1 := by omega
          rw [hpolyOf_coeff]
          simp only [ht1, hnot2, ↓reduceDIte, zero_mul]
      rw [← Finset.sum_filter_of_ne (p := fun t ↦ N - D ≤ t ∧ t < N + D + 1)
        (fun t ht hne ↦ by by_contra hnot; exact hne (hf0 t ht hnot))]
      refine Finset.sum_bij (fun t ht ↦ ⟨t - (N - D), by
        have := (Finset.mem_filter.mp ht).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          have hv : t₁ - (N - D) = t₂ - (N - D) := congrArg Fin.val heq
          omega)
        (fun t _ ↦ ⟨N - D + t.1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩,
          Fin.ext (Nat.add_sub_cancel_left _ _)⟩)
        (fun t ht ↦ by
          have ht' := (Finset.mem_filter.mp ht).2
          dsimp only [f]
          rw [hpolyOf_coeff]
          split_ifs with h1 h2
          · omega
          · rw [mul_comm]
            congr 2
            dsimp only [s]; omega
          · omega)
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hdeg_p : (polyOf qr i).natDegree ≤ N + D := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht ↦ ?_
        rw [hpolyOf_coeff]
        have h1 : ¬ t < N - D := by omega
        have h2 : ¬ t - (N - D) < 2 * D + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
      have h1 := Polynomial.natDegree_mul_le (p := polyOf qr i) (q := U i j)
      have h2 := hU_deg i j
      omega
  let Φ : (Fin m → Fin (N - D) → k) × LinearMap.ker M_inf.mulVecLin →ₗ[k]
      riemannRochSpace ((N : ℤ) • Px) :=
    { toFun := fun qr ↦ ⟨∑ i : Fin m, Polynomial.aeval x (polyOf qr i) * (e i : F),
        hpolyOf_mem qr⟩
      map_add' := fun qr₁ qr₂ ↦ Subtype.ext (by
        change (∑ i : Fin m, Polynomial.aeval x (polyOf (qr₁ + qr₂) i) * (e i : F)) =
          (∑ i : Fin m, Polynomial.aeval x (polyOf qr₁ i) * (e i : F)) +
            (∑ i : Fin m, Polynomial.aeval x (polyOf qr₂ i) * (e i : F))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hadd : polyOf (qr₁ + qr₂) i = polyOf qr₁ i + polyOf qr₂ i := by
          ext d; rw [hpolyOf_coeff, Polynomial.coeff_add, hpolyOf_coeff, hpolyOf_coeff]
          by_cases hd1 : d < N - D
          · simp [hd1]
          · by_cases hd2 : d - (N - D) < 2 * D + 1
            · simp [hd1, hd2]
            · simp [hd1, hd2]
        rw [hadd, map_add, add_mul])
      map_smul' := fun c qr ↦ Subtype.ext (by
        change (∑ i : Fin m, Polynomial.aeval x (polyOf (c • qr) i) * (e i : F)) =
          c • (∑ i : Fin m, Polynomial.aeval x (polyOf qr i) * (e i : F))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsm : polyOf (c • qr) i = Polynomial.C c * polyOf qr i := by
          ext d; rw [hpolyOf_coeff, Polynomial.coeff_C_mul, hpolyOf_coeff]
          by_cases hd1 : d < N - D
          · simp [hd1]
          · by_cases hd2 : d - (N - D) < 2 * D + 1
            · simp [hd1, hd2]
            · simp [hd1, hd2]
        rw [hsm, map_mul, Polynomial.aeval_C, mul_assoc, Algebra.smul_def]) }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro qr₁ qr₂ heq
      have hF_eq :
          ∑ i : Fin m, Polynomial.aeval x (polyOf qr₁ i - polyOf qr₂ i) * (e i : F) = 0 := by
        have hv := congrArg Subtype.val heq
        change (∑ i : Fin m, Polynomial.aeval x (polyOf qr₁ i) * (e i : F)) =
          ∑ i : Fin m, Polynomial.aeval x (polyOf qr₂ i) * (e i : F) at hv
        simp_rw [map_sub, sub_mul]
        rw [Finset.sum_sub_distrib, hv, sub_self]
      have hlin : ∑ i : Fin m,
          (⟨Polynomial.aeval x (polyOf qr₁ i - polyOf qr₂ i),
            aeval_mem_adjoin_simple x _⟩ : k⟮x⟯) • (e i : F) = 0 := hF_eq
      have hall := Fintype.linearIndependent_iff.mp he_li_kx _ hlin
      have hp_eq : ∀ i : Fin m, polyOf qr₁ i = polyOf qr₂ i := fun i ↦ by
        have hi0 := congrArg Subtype.val (hall i)
        change Polynomial.aeval x _ = 0 at hi0
        exact sub_eq_zero.mp (haeval_inj (hi0.trans (map_zero _).symm))
      refine Prod.ext (funext fun i ↦ funext fun t ↦ ?_) (Subtype.ext (funext fun ⟨i, t⟩ ↦ ?_))
      · have hc := congrArg (fun p : Polynomial k ↦ p.coeff t.1) (hp_eq i)
        rw [hpolyOf_coeff, hpolyOf_coeff] at hc
        simpa only [t.2, ↓reduceDIte] using hc
      · have hc := congrArg (fun p : Polynomial k ↦ p.coeff (N - D + t.1)) (hp_eq i)
        have hnot : ¬ (N - D + t.1 < N - D) := by omega
        have hsub : N - D + t.1 - (N - D) = t.1 := Nat.add_sub_cancel_left _ _
        have hlt : N - D + t.1 - (N - D) < 2 * D + 1 := by rw [hsub]; exact t.2
        rw [hpolyOf_coeff, hpolyOf_coeff] at hc
        simp only [hnot, hlt, ↓reduceDIte] at hc
        convert hc using 2 <;> exact Prod.ext rfl (Fin.ext hsub.symm)
    · rintro ⟨f, hf⟩
      have ⟨hfR, hfInf⟩ := (hL_iff f).mp hf
      let r : R := ⟨f, hfR⟩
      have hdeg := hdeg_bound r hfInf
      let qFun : Fin m → Fin (N - D) → k := fun i t ↦ (e.repr r i).coeff t.1
      let rVec : Fin m × Fin (2 * D + 1) → k := fun it ↦ (e.repr r it.1).coeff (N - D + it.2.1)
      have hr_in_ker : rVec ∈ LinearMap.ker M_inf.mulVecLin := by
        let rinf : Rinf := ⟨x⁻¹ ^ N * f, hfInf⟩
        have hr_exp : f = ∑ i : Fin m, Polynomial.aeval x (e.repr r i) * (e i : F) := by
          change (r : F) = _
          conv_lhs => rw [← e.sum_repr r]
          rw [show ((∑ i : Fin m, e.repr r i • e i : R) : F) =
              ∑ i : Fin m, ((e.repr r i • e i : R) : F) from map_sum R.val _ _]
          exact Finset.sum_congr rfl fun i _ ↦ hXR _ _
        have hrinf_exp : x⁻¹ ^ N * f =
            ∑ j : Fin m, Polynomial.aeval x⁻¹ (e'.repr rinf j) * (e' j : F) := by
          change (rinf : F) = _
          conv_lhs => rw [← e'.sum_repr rinf]
          rw [show ((∑ j : Fin m, e'.repr rinf j • e' j : Rinf) : F) =
              ∑ j : Fin m, ((e'.repr rinf j • e' j : Rinf) : F) from map_sum Rinf.val _ _]
          exact Finset.sum_congr rfl fun j _ ↦ hXRinf _ _
        have h1 : ∀ i : Fin m, (e i : F) =
            x⁻¹ ^ D * ∑ j : Fin m, Polynomial.aeval x (U i j) * (e' j : F) := fun i ↦ by
          rw [← hU_eq i, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero D hx0), one_mul]
        have hboth : ∑ j : Fin m, Polynomial.aeval x⁻¹ (e'.repr rinf j) * (e' j : F) =
            ∑ j : Fin m, (x⁻¹ ^ (N + D) *
              Polynomial.aeval x (∑ i : Fin m, e.repr r i * U i j)) * (e' j : F) := by
          rw [← hrinf_exp, hr_exp]
          calc x⁻¹ ^ N * ∑ i : Fin m, Polynomial.aeval x (e.repr r i) * (e i : F)
              = ∑ i : Fin m, ∑ j : Fin m,
                  (x⁻¹ ^ (N + D) * Polynomial.aeval x (e.repr r i * U i j)) * (e' j : F) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                conv_lhs => rw [h1 i]
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [pow_add, map_mul]; ring
            _ = ∑ j : Fin m, (x⁻¹ ^ (N + D) *
                  Polynomial.aeval x (∑ i : Fin m, e.repr r i * U i j)) * (e' j : F) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_sum, Finset.mul_sum, Finset.sum_mul]
        have hcomp : ∀ j : Fin m,
            Polynomial.aeval x⁻¹ (e'.repr rinf j) =
              x⁻¹ ^ (N + D) * Polynomial.aeval x (∑ i : Fin m, e.repr r i * U i j) := by
          have hlin : ∑ j : Fin m,
              (⟨Polynomial.aeval x⁻¹ (e'.repr rinf j) -
                  x⁻¹ ^ (N + D) * Polynomial.aeval x (∑ i : Fin m, e.repr r i * U i j), by
                have hx_m : x ∈ k⟮x⟯ := IntermediateField.mem_adjoin_simple_self k x
                have hxinv_m : x⁻¹ ∈ k⟮x⟯ := (k⟮x⟯).inv_mem hx_m
                refine (k⟮x⟯).sub_mem ?_
                  ((k⟮x⟯).mul_mem (pow_mem hxinv_m (N + D)) (aeval_mem_adjoin_simple x _))
                refine Polynomial.induction_on' (e'.repr rinf j)
                  (fun p q hp hq ↦ by rw [map_add]; exact (k⟮x⟯).add_mem hp hq)
                  (fun n a ↦ by
                    rw [Polynomial.aeval_monomial]
                    exact (k⟮x⟯).mul_mem ((k⟮x⟯).algebraMap_mem a) (pow_mem hxinv_m n))⟩ : k⟮x⟯) •
                (e' j : F) = 0 := by
            have hsub : ∀ j : Fin m,
                (Polynomial.aeval x⁻¹ (e'.repr rinf j) -
                  x⁻¹ ^ (N + D) * Polynomial.aeval x (∑ i : Fin m, e.repr r i * U i j)) *
                  (e' j : F) =
                Polynomial.aeval x⁻¹ (e'.repr rinf j) * (e' j : F) -
                  (x⁻¹ ^ (N + D) * Polynomial.aeval x (∑ i : Fin m, e.repr r i * U i j)) *
                    (e' j : F) := fun j ↦ sub_mul _ _ _
            change ∑ j : Fin m, (_ - _) * (e' j : F) = 0
            simp_rw [hsub]
            rw [Finset.sum_sub_distrib, hboth, sub_self]
          have hall := Fintype.linearIndependent_iff.mp he'_li_kx _ hlin
          intro j
          exact sub_eq_zero.mp (congrArg Subtype.val (hall j))
        rw [LinearMap.mem_ker]
        ext ⟨j, s⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
          M_inf, twoChartGenusMatrix_apply, Fintype.sum_prod_type]
        have hzero := (exists_aeval_inv_eq_iff hx_tr hx0 (N + D)
          (∑ i : Fin m, e.repr r i * U i j)).mp ⟨e'.repr rinf j, hcomp j⟩ (N + D + 1 + s.1)
          (by omega)
        rw [coeff_finset_sum_poly] at hzero
        rw [← hzero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ (e.repr r i).coeff a * (U i j).coeff b)]
        symm
        let f' : ℕ → k := fun t ↦ (e.repr r i).coeff t * (U i j).coeff (N + D + 1 + s.1 - t)
        have hf0 : ∀ t ∈ Finset.range (N + D + 1 + s.1 + 1),
            ¬ (N - D ≤ t ∧ t < N + D + 1) → f' t = 0 := by
          intro t _ ht
          dsimp only [f']
          by_cases ht1 : t < N - D
          · have hU0 : (U i j).coeff (N + D + 1 + s.1 - t) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hU_deg i j) (by omega))
            rw [hU0, mul_zero]
          · rw [hdeg i t (by omega), zero_mul]
        rw [← Finset.sum_filter_of_ne (p := fun t ↦ N - D ≤ t ∧ t < N + D + 1)
          (fun t ht hne ↦ by by_contra hnot; exact hne (hf0 t ht hnot))]
        refine Finset.sum_bij (fun t ht ↦ ⟨t - (N - D), by
          have := (Finset.mem_filter.mp ht).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun t₁ ht₁ t₂ ht₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            have hv : t₁ - (N - D) = t₂ - (N - D) := congrArg Fin.val heq
            omega)
          (fun t _ ↦ ⟨N - D + t.1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩,
            Fin.ext (Nat.add_sub_cancel_left _ _)⟩)
          (fun t ht ↦ by
            have ht' := (Finset.mem_filter.mp ht).2
            dsimp only [f', rVec]
            rw [Nat.add_sub_cancel' ht'.1, mul_comm]
            congr 2; omega)
      refine ⟨(qFun, ⟨rVec, hr_in_ker⟩), Subtype.ext ?_⟩
      change (∑ i : Fin m, Polynomial.aeval x (polyOf (qFun, ⟨rVec, hr_in_ker⟩) i) * (e i : F)) = f
      have hpeq : ∀ i : Fin m, polyOf (qFun, ⟨rVec, hr_in_ker⟩) i = e.repr r i := fun i ↦ by
        ext d
        rw [hpolyOf_coeff]
        by_cases hd1 : d < N - D
        · simp [hd1, qFun]
        · by_cases hd2 : d - (N - D) < 2 * D + 1
          · simp only [hd1, hd2, ↓reduceDIte, rVec]
            congr 1; omega
          · simp only [hd1, hd2, ↓reduceDIte]
            exact (hdeg i d (by omega)).symm
      simp_rw [hpeq]
      have hr_exp : (r : F) = ∑ i : Fin m, Polynomial.aeval x (e.repr r i) * (e i : F) := by
        conv_lhs => rw [← e.sum_repr r]
        rw [show ((∑ i : Fin m, e.repr r i • e i : R) : F) =
            ∑ i : Fin m, ((e.repr r i • e i : R) : F) from map_sum R.val _ _]
        exact Finset.sum_congr rfl fun i _ ↦ hXR _ _
      exact hr_exp.symm
  let eEquiv := LinearEquiv.ofBijective Φ hΦ_bij
  rw [Divisor.dim_def, ← eEquiv.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, M_inf]

/-- **Exact two-chart genus formula**: if `R = holomorphyRing {P | x ∈ P.integers}` and
`Rinf = holomorphyRing {P | x⁻¹ ∈ P.integers}` have `k[x]`-basis `e` and `k[x⁻¹]`-basis `e'` of
cardinality `m` related by transition polynomials `U, V` of degree `≤ 2 * D`, then
`finrank k⟮x⟯ F = m` and
`genus k F = m * D + 1 - finrank k (ker (twoChartGenusMatrix m D U).mulVecLin)`. -/
theorem genus_eq_of_twoChart_transition {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx_tr : Transcendental k x) (hx0 : x ≠ 0)
    {m D : ℕ} (hm : 1 ≤ m)
    {R Rinf : Subalgebra k F}
    (hR_eq : R = holomorphyRing {P : Place k F | x ∈ P.integers})
    (hRinf_eq : Rinf = holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers})
    [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R]
    (hXR : ∀ (p : Polynomial k) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    [Algebra (Polynomial k) Rinf] [IsScalarTower k (Polynomial k) Rinf]
    (hXRinf : ∀ (p : Polynomial k) (r : Rinf),
      ((p • r : Rinf) : F) = Polynomial.aeval x⁻¹ p * (r : F))
    (e : Module.Basis (Fin m) (Polynomial k) R)
    (e' : Module.Basis (Fin m) (Polynomial k) Rinf)
    (U V : Fin m → Fin m → Polynomial k)
    (hU_deg : ∀ i j : Fin m, (U i j).natDegree ≤ 2 * D)
    (hV_deg : ∀ j i : Fin m, (V j i).natDegree ≤ 2 * D)
    (hU_eq : ∀ i : Fin m,
      x ^ D * (e i : F) = ∑ j : Fin m, Polynomial.aeval x (U i j) * (e' j : F))
    (hV_eq : ∀ j : Fin m,
      x ^ D * (e' j : F) = ∑ i : Fin m, Polynomial.aeval x (V j i) * (e i : F)) :
    Module.finrank k⟮x⟯ F = m ∧
    genus k F = m * D + 1 -
      Module.finrank k (LinearMap.ker (twoChartGenusMatrix m D U).mulVecLin) := by
  obtain ⟨he_li, he_span, hfinrank⟩ :=
    basis_holomorphy_is_kx_basis hF hx_tr hx0 hR_eq hXR e
  refine ⟨hfinrank, ?_⟩
  let Px : Divisor k F := Divisor.poles hF (Units.mk0 x hx0)
  have hPx_deg : Px.degree = (m : ℤ) := by
    rw [Divisor.degree_poles hF (Units.mk0 x hx0) hx_tr, Units.val_mk0, hfinrank]
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  let N : ℕ := max D (c.toNat + 1)
  have hDN : D ≤ N := le_max_left _ _
  have hdeg_ge : c ≤ ((N : ℤ) • Px).degree := by
    rw [Divisor.degree_zsmul, hPx_deg]
    have hcN : c ≤ (N : ℤ) := by
      have : c.toNat + 1 ≤ N := le_max_right _ _
      omega
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
    nlinarith
  have hRR := hc ((N : ℤ) • Px) hdeg_ge
  rw [Divisor.degree_zsmul, hPx_deg,
    dim_poles_eq_of_twoChart hF hx_tr hx0 hR_eq hRinf_eq hXR hXRinf e e' U V
      hU_deg hV_deg hU_eq hV_eq he_li he_span hfinrank N hDN] at hRR
  have hmul_sub : m * (N - D) + m * D = m * N := by
    rw [← mul_add, Nat.sub_add_cancel hDN]
  have hRR_nat : (m * (N - D) : ℤ) +
      (Module.finrank k (LinearMap.ker (twoChartGenusMatrix m D U).mulVecLin) : ℤ) =
      (m * N : ℤ) + 1 - (genus k F : ℤ) := by
    push_cast at hRR ⊢; linarith
  have hmul_z : (m * (N - D) : ℤ) + (m * D : ℤ) = (m * N : ℤ) := by exact_mod_cast hmul_sub
  have hle_ker : Module.finrank k (LinearMap.ker (twoChartGenusMatrix m D U).mulVecLin) ≤
      m * D + 1 := by
    have : (genus k F : ℤ) = (m * D : ℤ) + 1 -
        (Module.finrank k (LinearMap.ker (twoChartGenusMatrix m D U).mulVecLin) : ℤ) := by
      linarith
    omega
  have hg_z : (genus k F : ℤ) =
      ((m * D + 1 - Module.finrank k (LinearMap.ker (twoChartGenusMatrix m D U).mulVecLin) : ℕ) :
        ℤ) := by
    rw [Nat.cast_sub hle_ker]; push_cast; linarith
  exact Int.ofNat.inj hg_z

end TwoChartGenus

end AlgebraicGeometry
