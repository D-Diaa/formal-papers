module

public import PaperLib.NumberTheory.DiophantineApproximation.NoetherProjection

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Effective Bounded-Height Linear Projection onto a Hypersurface

This module completes the proof of the bounded-height linear projection theorem
(`MvPolynomial.exists_bounded_linear_projection`): starting from the bounded-height Noether
normalization forms $L_1, \dots, L_{n+1}$ produced by
`PaperLib.NumberTheory.DiophantineApproximation.NoetherProjection`, we prove:
1. the fraction field extension $\mathrm{Frac}(K[X]/I) / \mathrm{Frac}(K[Y_1, \dots, Y_{n+1}])$ has
   exact degree $\mathrm{deg}$,
2. by bounded subspace avoidance over the $\le \mathrm{deg}^2$ pairs of distinct embeddings into
   the algebraic closure, there exists an integer linear form $L_0$ with coefficients in
   $\{0, \dots, \mathrm{deg}^2\}$ generating this field extension, and
3. its integral minimal polynomial lifts to a homogeneous form $f \in K[Y_0, \dots, Y_{n+1}]$ of
   degree $\mathrm{deg}$, monic in $Y_0$, with $\partial f / \partial Y_0 \notin (f)$ and
   $I \cap K[Y_0, \dots, Y_{n+1}] = (f)$.

## Main declarations

- `MvPolynomial.exists_bounded_linear_projection`: effective bounded-height linear projection onto
  a monic hypersurface.
-/

public section

open Filter Topology MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

section TheoremBHelpers

variable {K : Type*} [Field K]

private lemma exists_homogeneousComponent_ne_zero {m : ℕ} {p : MvPolynomial (Fin m) K}
    (hp : p ≠ 0) : ∃ d : ℕ, homogeneousComponent d p ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  apply hp
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin m) K) p]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hcoe : (DirectSum.decompose (homogeneousSubmodule (Fin m) K) p d :
      MvPolynomial (Fin m) K) = homogeneousComponent d p := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply p d
  rw [hcoe, hall d]

private lemma noether_fractionRing_span_and_finrank {M n deg : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIDimDeg : HasHilbertDimDeg I n deg)
    (cNoeth : Fin (n + 1) → Fin M → ℕ)
    (gens : Finset (Σ _d : ℕ, MvPolynomial (Fin M) K))
    (hgens_hom : ∀ u ∈ gens, u.2.IsHomogeneous u.1)
    (hgraded_gen : ∀ (t : ℕ) (g : MvPolynomial (Fin M) K), g.IsHomogeneous t →
      ∃ coeff : (Σ _d : ℕ, MvPolynomial (Fin M) K) → MvPolynomial (Fin (n + 1)) K,
        (∀ u ∈ gens, (coeff u).IsHomogeneous (t - u.1) ∧ (t < u.1 → coeff u = 0)) ∧
        Ideal.Quotient.mk I g =
          ∑ u ∈ gens,
            ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)) (coeff u) *
              Ideal.Quotient.mk I u.2)
    (hψ_inj : Function.Injective ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)))
    [IsDomain (MvPolynomial (Fin M) K ⧸ I)]
    [Algebra (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I)]
    (hAlgMap : ∀ p : MvPolynomial (Fin (n + 1)) K,
      algebraMap (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I) p =
        ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)) p)
    (F₀ E : Type*) [Field F₀] [Field E]
    [Algebra (MvPolynomial (Fin (n + 1)) K) F₀]
    [IsFractionRing (MvPolynomial (Fin (n + 1)) K) F₀]
    [Algebra (MvPolynomial (Fin M) K ⧸ I) E]
    [IsFractionRing (MvPolynomial (Fin M) K ⧸ I) E]
    [Algebra (MvPolynomial (Fin (n + 1)) K) E]
    [IsScalarTower (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I) E]
    [Algebra F₀ E]
    [IsScalarTower (MvPolynomial (Fin (n + 1)) K) F₀ E] :
    FiniteDimensional F₀ E ∧
    Module.finrank F₀ E = deg ∧
    Module.Finite (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I) := by
  classical
  let P₀ := MvPolynomial (Fin (n + 1)) K
  let R := MvPolynomial (Fin M) K ⧸ I
  let ψ : P₀ →ₐ[K] R :=
    (Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)
  have hR_finite : Module.Finite P₀ R := by
    rw [Module.finite_def]
    refine ⟨gens.image (fun u ↦ Ideal.Quotient.mk I u.2), ?_⟩
    rw [Submodule.eq_top_iff']
    intro r
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin M) K) g, map_sum]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    have hd_hom := (mem_homogeneousSubmodule d _).mp
      (Subtype.prop (DirectSum.decompose (homogeneousSubmodule (Fin M) K) g d))
    obtain ⟨coeff, -, heq⟩ := hgraded_gen d _ hd_hom
    rw [heq]
    refine Submodule.sum_mem _ fun u hu ↦ ?_
    rw [← hAlgMap (coeff u), ← Algebra.smul_def]
    exact Submodule.smul_mem _ (coeff u)
      (Submodule.subset_span (Finset.mem_image_of_mem _ hu))
  have hE_span_gens : Submodule.span F₀
      (SetLike.coe (gens.image fun u ↦ algebraMap R E (Ideal.Quotient.mk I u.2))) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨⟨num, ⟨den, hden⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
    have hmem_R : ∀ x : R, algebraMap R E x ∈
        Submodule.span F₀
          (SetLike.coe (gens.image fun u ↦ algebraMap R E (Ideal.Quotient.mk I u.2))) := by
      intro x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin M) K) g, map_sum, map_sum]
      refine Submodule.sum_mem _ fun d _ ↦ ?_
      have hd_hom := (mem_homogeneousSubmodule d _).mp
        (Subtype.prop (DirectSum.decompose (homogeneousSubmodule (Fin M) K) g d))
      obtain ⟨coeff, -, heq⟩ := hgraded_gen d _ hd_hom
      rw [heq, map_sum]
      refine Submodule.sum_mem _ fun u hu ↦ ?_
      rw [map_mul, ← hAlgMap, ← IsScalarTower.algebraMap_apply P₀ R E,
        IsScalarTower.algebraMap_apply P₀ F₀ E, ← Algebra.smul_def]
      exact Submodule.smul_mem _ (algebraMap P₀ F₀ (coeff u))
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu)))
    have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden
    have hden_int : IsIntegral P₀ den := Algebra.IsIntegral.isIntegral den
    let minp : Polynomial P₀ := minpoly P₀ den
    have hminp_ne : minp ≠ 0 := (minpoly.monic hden_int).ne_zero
    have hc0_ne : minp.coeff 0 ≠ 0 := by
      intro h0
      rcases Polynomial.X_dvd_iff.mpr h0 with ⟨q, hq⟩
      have hprod0 :
          Polynomial.aeval den (Polynomial.X : Polynomial P₀) * Polynomial.aeval den q = 0 := by
        rw [← map_mul, ← hq, minpoly.aeval]
      simp only [Polynomial.aeval_X] at hprod0
      have hq0 : Polynomial.aeval den q = 0 := (mul_eq_zero.mp hprod0).resolve_left hden_ne
      have hq_ne : q ≠ 0 := fun h ↦ hminp_ne (by simp [hq, h])
      have hlt : q.natDegree < minp.natDegree := by
        rw [hq, Polynomial.natDegree_X_mul hq_ne]; exact Nat.lt_succ_self _
      have hq_monic : q.Monic := by
        have hlc : minp.leadingCoeff = 1 := minpoly.monic hden_int
        rw [hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hlc
        exact hlc
      have hdeg_le := minpoly.min P₀ den hq_monic hq0
      rw [Polynomial.degree_eq_natDegree hminp_ne, Polynomial.degree_eq_natDegree hq_ne] at hdeg_le
      exact not_lt_of_ge (WithBot.coe_le_coe.mp hdeg_le) hlt
    have hminp_split : minp = Polynomial.C (minp.coeff 0) + Polynomial.X * minp.divX :=
      (Polynomial.X_mul_divX_add (p := minp)).symm.trans (add_comm _ _)
    have hinv_eq : (algebraMap R E den)⁻¹ =
        (- (algebraMap P₀ F₀ (minp.coeff 0))⁻¹) •
          algebraMap R E (Polynomial.aeval den minp.divX) := by
      have haeval : Polynomial.aeval den minp = 0 := minpoly.aeval P₀ den
      rw [hminp_split, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at haeval
      have haevalE : algebraMap P₀ E (minp.coeff 0) +
          algebraMap R E den * algebraMap R E (Polynomial.aeval den minp.divX) = 0 := by
        have := congrArg (algebraMap R E) haeval
        simpa [map_add, map_mul, IsScalarTower.algebraMap_apply P₀ R E] using this
      have hc0_F0 : algebraMap P₀ F₀ (minp.coeff 0) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective P₀ F₀)).mpr hc0_ne
      have hdenE : algebraMap R E den ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hden_ne
      rw [Algebra.smul_def, map_neg, map_inv₀, ← IsScalarTower.algebraMap_apply P₀ F₀ E]
      apply mul_left_cancel₀ hdenE
      rw [mul_inv_cancel₀ hdenE]
      have h1 : algebraMap R E den * algebraMap R E (Polynomial.aeval den minp.divX) =
          - algebraMap P₀ E (minp.coeff 0) := eq_neg_of_add_eq_zero_right haevalE
      have hc0E : algebraMap P₀ E (minp.coeff 0) ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply P₀ F₀ E]
        exact (map_ne_zero_iff _ (algebraMap F₀ E).injective).mpr hc0_F0
      calc (1 : E) = -(algebraMap P₀ E (minp.coeff 0))⁻¹ * (- algebraMap P₀ E (minp.coeff 0)) := by
            field_simp [hc0E]
        _ = -(algebraMap P₀ E (minp.coeff 0))⁻¹ *
              (algebraMap R E den * algebraMap R E (Polynomial.aeval den minp.divX)) := by
            rw [h1]
        _ = algebraMap R E den *
              (-(algebraMap P₀ E (minp.coeff 0))⁻¹ *
                algebraMap R E (Polynomial.aeval den minp.divX)) := by ring
    change IsLocalization.mk' E num ⟨den, hden⟩ ∈ _
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, hinv_eq, mul_smul_comm, ← map_mul]
    exact Submodule.smul_mem _ _ (hmem_R (num * Polynomial.aeval den minp.divX))
  have hFD : FiniteDimensional F₀ E :=
    Module.Finite.of_fg_top
      (by rw [← hE_span_gens]; exact Submodule.fg_span (Finset.finite_toSet _))
  obtain ⟨Bset, hB_sub, hB_basis⟩ :=
    exists_linearIndependent F₀
      (SetLike.coe (gens.image fun u ↦ algebraMap R E (Ideal.Quotient.mk I u.2)))
  have hB_fin : Bset.Finite := (Finset.finite_toSet _).subset hB_sub
  let Bfin : Finset E := hB_fin.toFinset
  have hB_span : Submodule.span F₀ Bset = ⊤ := by rw [hB_basis.1, hE_span_gens]
  let bE : Module.Basis Bfin F₀ E :=
    Module.Basis.mk (v := fun x : Bfin ↦ (x : E))
      (by
        have hli := hB_basis.2
        have hEq : (fun x : Bfin ↦ (x : E)) = (fun x : Bset ↦ (x : E)) ∘
            (fun x : Bfin ↦ ⟨x.1, (Set.Finite.mem_toFinset hB_fin).mp x.2⟩) := rfl
        rw [hEq]
        exact hli.comp _ fun a b hab ↦
          Subtype.ext (congrArg (fun z : Bset ↦ (z : E)) hab))
      (by
        have hrange : Set.range (fun x : Bfin ↦ (x : E)) = Bset := by ext y; simp [Bfin]
        rw [hrange, hB_span])
  have hfinrank_eq_card : Module.finrank F₀ E = Bfin.card := by
    rw [Module.finrank_eq_card_basis bE, Fintype.card_coe]
  have hB_in_gens : ∀ x : Bfin, ∃ u ∈ gens, algebraMap R E (Ideal.Quotient.mk I u.2) = x.1 := by
    intro x
    have hx : x.1 ∈ (gens.image fun u ↦ algebraMap R E (Ideal.Quotient.mk I u.2)) :=
      Finset.mem_coe.mp (hB_sub ((Set.Finite.mem_toFinset hB_fin).mp x.2))
    exact Finset.mem_image.mp hx
  let uOf (x : Bfin) : Σ _d : ℕ, MvPolynomial (Fin M) K := (hB_in_gens x).choose
  have huOf_mem (x : Bfin) : uOf x ∈ gens := (hB_in_gens x).choose_spec.1
  have huOf_eq (x : Bfin) : algebraMap R E (Ideal.Quotient.mk I (uOf x).2) = x.1 :=
    (hB_in_gens x).choose_spec.2
  have hfinrank_le : Module.finrank F₀ E ≤ deg := by
    let bmax : ℕ := (Finset.univ : Finset Bfin).sup fun x ↦ (uOf x).1
    have hle_hilb : ∀ t : ℕ, bmax ≤ t →
        (∑ x : Bfin, hilbertFunction (⊥ : Ideal P₀) (t - (uOf x).1)) ≤ hilbertFunction I t := by
      intro t ht
      let Φ : (∀ x : Bfin, homogeneousSubmodule (Fin (n + 1)) K (t - (uOf x).1)) →ₗ[K]
          LinearMap.range (gradedQuotientToQuotient I t) :=
        { toFun := fun g ↦
            ⟨∑ x : Bfin, ψ (g x).1 * Ideal.Quotient.mk I (uOf x).2, by
              refine Submodule.sum_mem _ fun x _ ↦ ?_
              have hhom :
                  (linearProjAlgHom (K := K) cNoeth (g x).1 * (uOf x).2).IsHomogeneous t := by
                have h1 := isHomogeneous_linearProjAlgHom cNoeth
                  ((mem_homogeneousSubmodule _ _).mp (g x).2)
                have h2 := hgens_hom (uOf x) (huOf_mem x)
                have hle : (uOf x).1 ≤ t :=
                  le_trans (Finset.le_sup (f := fun x : Bfin ↦ (uOf x).1) (Finset.mem_univ x)) ht
                have := h1.mul h2
                rwa [Nat.sub_add_cancel hle] at this
              simpa [ψ, map_mul] using mem_range_gradedQuotientToQuotient (I := I) hhom⟩
          map_add' := fun a b ↦ Subtype.ext (by
            simp only [Pi.add_apply, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib])
          map_smul' := fun r a ↦ Subtype.ext (by
            simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul, smul_mul_assoc,
              Finset.smul_sum]
            rfl) }
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro g hg
        have hR0 : ∑ x : Bfin, ψ (g x).1 * Ideal.Quotient.mk I (uOf x).2 = 0 :=
          congrArg Subtype.val hg
        have hE0 : ∑ x : Bfin, algebraMap P₀ F₀ (g x).1 • bE x = 0 := by
          have := congrArg (algebraMap R E) hR0
          rw [map_sum, map_zero] at this
          convert this using 2 with x
          rw [map_mul, huOf_eq x, ← hAlgMap, ← IsScalarTower.algebraMap_apply P₀ R E,
            IsScalarTower.algebraMap_apply P₀ F₀ E, ← Algebra.smul_def, Module.Basis.mk_apply]
        have hlin := Fintype.linearIndependent_iff.mp bE.linearIndependent
          (fun x ↦ algebraMap P₀ F₀ (g x).1) hE0
        funext x
        apply Subtype.ext
        exact (map_eq_zero_iff _ (IsFractionRing.injective P₀ F₀)).mp (hlin x)
      have hdim := LinearMap.finrank_le_finrank_of_injective hΦ_inj
      rw [finrank_range_gradedQuotientToQuotient, Module.finrank_pi_fintype] at hdim
      refine (le_of_eq ?_).trans hdim
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hilbertFunction_def]
      exact (Submodule.quotEquivOfEqBot
        (idealHomogeneousSubmodule (⊥ : Ideal P₀) (t - (uOf x).1))
        (Submodule.ext fun q ↦ by simp [mem_idealHomogeneousSubmodule_iff])).finrank_eq
    have hlhs_lim : Tendsto (fun t : ℕ ↦
        ((∑ x : Bfin, hilbertFunction (⊥ : Ideal P₀) (t - (uOf x).1) : ℕ) : ℝ) *
          (n.factorial : ℝ) / (t : ℝ) ^ n) atTop (𝓝 (Bfin.card : ℝ)) := by
      have ht := tendsto_finsetSum (Finset.univ : Finset Bfin) fun x _ ↦
        hilbertFunction_bot_add_tendsto_one (K := K) n 0 (uOf x).1
      simp only [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_one] at ht
      refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    have hreal : (Bfin.card : ℝ) ≤ (deg : ℝ) := by
      refine le_of_tendsto_of_tendsto hlhs_lim hIDimDeg.tendsto ?_
      filter_upwards [eventually_ge_atTop bmax] with t ht
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle_hilb t ht)) (by positivity))
        (by positivity)
    rw [hfinrank_eq_card]
    exact_mod_cast hreal
  have hdeg_le : deg ≤ Module.finrank F₀ E := by
    have hgen_rel : ∀ u ∈ gens, ∃ (D_u : ℕ) (q₀ : P₀) (p_u : Bfin → P₀),
        q₀.IsHomogeneous D_u ∧ q₀ ≠ 0 ∧
        (∀ x : Bfin, (p_u x).IsHomogeneous (D_u + u.1 - (uOf x).1) ∧
          (D_u + u.1 < (uOf x).1 → p_u x = 0)) ∧
        ψ q₀ * Ideal.Quotient.mk I u.2 =
          ∑ x : Bfin, ψ (p_u x) * Ideal.Quotient.mk I (uOf x).2 := by
      intro u hu
      let repr : Bfin → F₀ := fun x ↦ bE.repr (algebraMap R E (Ideal.Quotient.mk I u.2)) x
      have hnumden : ∀ x : Bfin, ∃ a b : P₀, b ≠ 0 ∧
          repr x = algebraMap P₀ F₀ a / algebraMap P₀ F₀ b := by
        intro x
        obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P₀) (repr x)
        dsimp only at hab
        exact ⟨a, b, nonZeroDivisors.ne_zero hb, by rw [← hab, IsFractionRing.mk'_eq_div]⟩
      let aOf (x : Bfin) : P₀ := (hnumden x).choose
      let bOf (x : Bfin) : P₀ := (hnumden x).choose_spec.choose
      have hb_ne (x : Bfin) : bOf x ≠ 0 := (hnumden x).choose_spec.choose_spec.1
      have hrepr_eq (x : Bfin) :
          repr x = algebraMap P₀ F₀ (aOf x) / algebraMap P₀ F₀ (bOf x) :=
        (hnumden x).choose_spec.choose_spec.2
      let q : P₀ := ∏ x : Bfin, bOf x
      have hq_ne : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hb_ne x
      let p (x : Bfin) : P₀ := aOf x * ∏ y ∈ Finset.univ.erase x, bOf y
      have hrel_E : algebraMap R E (ψ q * Ideal.Quotient.mk I u.2) =
          algebraMap R E (∑ x : Bfin, ψ (p x) * Ideal.Quotient.mk I (uOf x).2) := by
        have hsumE := (bE.sum_repr (algebraMap R E (Ideal.Quotient.mk I u.2))).symm
        have hmul := congrArg (fun z ↦ algebraMap P₀ F₀ q • z) hsumE
        rw [Finset.smul_sum] at hmul
        have hlhs : algebraMap P₀ F₀ q • algebraMap R E (Ideal.Quotient.mk I u.2) =
            algebraMap R E (ψ q * Ideal.Quotient.mk I u.2) := by
          rw [map_mul, ← hAlgMap, ← IsScalarTower.algebraMap_apply P₀ R E,
            IsScalarTower.algebraMap_apply P₀ F₀ E, ← Algebra.smul_def]
        rw [hlhs] at hmul
        rw [hmul, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [smul_smul]
        change (algebraMap P₀ F₀ q * repr x) • bE x = _
        rw [hrepr_eq x]
        have hq_split : q = bOf x * ∏ y ∈ Finset.univ.erase x, bOf y :=
          (Finset.mul_prod_erase Finset.univ bOf (Finset.mem_univ x)).symm
        have hbx_ne : algebraMap P₀ F₀ (bOf x) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective P₀ F₀)).mpr (hb_ne x)
        have hcoeff : algebraMap P₀ F₀ q * (algebraMap P₀ F₀ (aOf x) / algebraMap P₀ F₀ (bOf x)) =
            algebraMap P₀ F₀ (p x) := by
          rw [hq_split, map_mul, show p x = aOf x * ∏ y ∈ Finset.univ.erase x, bOf y from rfl,
            map_mul]
          field_simp [hbx_ne]
        rw [hcoeff, map_mul (algebraMap R E), huOf_eq x, ← hAlgMap,
          ← IsScalarTower.algebraMap_apply P₀ R E, IsScalarTower.algebraMap_apply P₀ F₀ E,
          ← Algebra.smul_def, Module.Basis.mk_apply]
      have hrel_R : ψ q * Ideal.Quotient.mk I u.2 =
          ∑ x : Bfin, ψ (p x) * Ideal.Quotient.mk I (uOf x).2 :=
        IsFractionRing.injective R E hrel_E
      obtain ⟨D_u, hDu_ne⟩ := exists_homogeneousComponent_ne_zero hq_ne
      let q₀ : P₀ := homogeneousComponent D_u q
      let p_u (x : Bfin) : P₀ :=
        if (uOf x).1 ≤ D_u + u.1 then homogeneousComponent (D_u + u.1 - (uOf x).1) (p x) else 0
      refine ⟨D_u, q₀, p_u, homogeneousComponent_isHomogeneous D_u q, hDu_ne, fun x ↦ ?_, ?_⟩
      · by_cases hle : (uOf x).1 ≤ D_u + u.1
        · simp only [p_u, hle, ↓reduceIte]
          exact ⟨homogeneousComponent_isHomogeneous _ _, fun hlt ↦ False.elim (by omega)⟩
        · simp only [p_u, hle, ↓reduceIte]
          exact ⟨isHomogeneous_zero _ _ _, fun _ ↦ trivial⟩
      · have hdiffI : linearProjAlgHom (K := K) cNoeth q * u.2 -
            ∑ x : Bfin, linearProjAlgHom (K := K) cNoeth (p x) * (uOf x).2 ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_sum]
          have h1 : ∀ x : Bfin,
              Ideal.Quotient.mk I (linearProjAlgHom (K := K) cNoeth (p x) * (uOf x).2) =
                ψ (p x) * Ideal.Quotient.mk I (uOf x).2 := fun x ↦ by simp [ψ]
          simp_rw [h1]
          exact sub_eq_zero.mpr hrel_R
        have hcompI := homogeneousComponent_mem_ideal hIHom hdiffI (D_u + u.1)
        rw [map_sub, map_sum] at hcompI
        have hlhs_c : homogeneousComponent (D_u + u.1) (linearProjAlgHom (K := K) cNoeth q * u.2) =
            linearProjAlgHom (K := K) cNoeth q₀ * u.2 := by
          rw [(hgens_hom u hu).homogeneousComponent_mul_right _ (D_u + u.1)]
          simp [homogeneousComponent_linearProjAlgHom, q₀]
        have hrhs_c : ∀ x : Bfin,
            homogeneousComponent (D_u + u.1)
              (linearProjAlgHom (K := K) cNoeth (p x) * (uOf x).2) =
            linearProjAlgHom (K := K) cNoeth (p_u x) * (uOf x).2 := by
          intro x
          rw [(hgens_hom (uOf x) (huOf_mem x)).homogeneousComponent_mul_right _ (D_u + u.1)]
          by_cases hle : (uOf x).1 ≤ D_u + u.1
          · simp [p_u, hle, homogeneousComponent_linearProjAlgHom]
          · simp [p_u, hle]
        rw [hlhs_c, Finset.sum_congr rfl fun x _ ↦ hrhs_c x] at hcompI
        have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hcompI
        rw [map_sub, map_mul, map_sum] at h0
        have h2 : ∀ x : Bfin,
            Ideal.Quotient.mk I (linearProjAlgHom (K := K) cNoeth (p_u x) * (uOf x).2) =
              ψ (p_u x) * Ideal.Quotient.mk I (uOf x).2 := fun x ↦ by simp [ψ]
        simp_rw [h2] at h0
        exact sub_eq_zero.mp h0
    let DuOf (u : Σ _d : ℕ, MvPolynomial (Fin M) K) : ℕ :=
      if hu : u ∈ gens then (hgen_rel u hu).choose else 0
    let q₀Of (u : Σ _d : ℕ, MvPolynomial (Fin M) K) : P₀ :=
      if hu : u ∈ gens then (hgen_rel u hu).choose_spec.choose else 1
    let puOf (u : Σ _d : ℕ, MvPolynomial (Fin M) K) : Bfin → P₀ :=
      if hu : u ∈ gens then (hgen_rel u hu).choose_spec.choose_spec.choose else fun _ ↦ 0
    let H : P₀ := ∏ u ∈ gens, q₀Of u
    let D_H : ℕ := ∑ u ∈ gens, DuOf u
    have hH_ne : H ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun u hu ↦ ?_
      simp only [q₀Of, hu, ↓reduceDIte]
      exact (hgen_rel u hu).choose_spec.choose_spec.choose_spec.2.1
    have hψH_ne : ψ H ≠ 0 := fun h0 ↦ hH_ne (hψ_inj (h0.trans (map_zero ψ).symm))
    let bmax : ℕ := (Finset.univ : Finset Bfin).sup fun x ↦ (uOf x).1
    have hhilb_le : ∀ t : ℕ, bmax ≤ t + D_H →
        hilbertFunction I t ≤
          ∑ x : Bfin, hilbertFunction (⊥ : Ideal P₀) (t + D_H - (uOf x).1) := by
      intro t ht
      let Φ : (∀ x : Bfin, homogeneousSubmodule (Fin (n + 1)) K (t + D_H - (uOf x).1)) →ₗ[K] R :=
        { toFun := fun g ↦ ∑ x : Bfin, ψ (g x).1 * Ideal.Quotient.mk I (uOf x).2
          map_add' := fun a b ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r a ↦ by simp [map_smul, Finset.smul_sum] }
      let mulH : LinearMap.range (gradedQuotientToQuotient I t) →ₗ[K] LinearMap.range Φ :=
        { toFun := fun y ↦
            ⟨ψ H * y.1, by
              rcases y.2 with ⟨z, hz⟩
              obtain ⟨⟨g, hg⟩, rfl⟩ := mkGradedQuotient_surjective I t z
              rw [gradedQuotientToQuotient_mk] at hz
              rw [← hz]
              obtain ⟨coeff, hcoeff_hom, hgeq⟩ :=
                hgraded_gen t g ((mem_homogeneousSubmodule t g).mp hg)
              let g_x (x : Bfin) : P₀ :=
                ∑ u ∈ gens, coeff u * (∏ v ∈ gens.erase u, q₀Of v) * puOf u x
              have hg_x_hom : ∀ x : Bfin, (g_x x).IsHomogeneous (t + D_H - (uOf x).1) := by
                intro x
                refine IsHomogeneous.sum _ _ _ fun u hu ↦ ?_
                have hrest_hom : (∏ v ∈ gens.erase u, q₀Of v).IsHomogeneous
                    (∑ v ∈ gens.erase u, DuOf v) := by
                  refine IsHomogeneous.prod _ q₀Of DuOf fun v hv ↦ ?_
                  have hv' := (Finset.mem_erase.mp hv).2
                  simp only [q₀Of, DuOf, hv', ↓reduceDIte]
                  exact (hgen_rel v hv').choose_spec.choose_spec.choose_spec.1
                by_cases htu : t < u.1
                · rw [(hcoeff_hom u hu).2 htu, zero_mul, zero_mul]
                  exact isHomogeneous_zero _ _ _
                · by_cases hdu : DuOf u + u.1 < (uOf x).1
                  · have hpu0 : puOf u x = 0 := by
                      simp only [puOf, DuOf, hu, ↓reduceDIte] at hdu ⊢
                      exact ((hgen_rel u hu).choose_spec.choose_spec.choose_spec.2.2.1 x).2 hdu
                    rw [hpu0, mul_zero]; exact isHomogeneous_zero _ _ _
                  · have hpu_hom : (puOf u x).IsHomogeneous (DuOf u + u.1 - (uOf x).1) := by
                      simp only [puOf, DuOf, hu, ↓reduceDIte]
                      exact ((hgen_rel u hu).choose_spec.choose_spec.choose_spec.2.2.1 x).1
                    have hsum_DH : DuOf u + ∑ v ∈ gens.erase u, DuOf v = D_H :=
                      Finset.add_sum_erase gens DuOf hu
                    have hdeg_eq : (t - u.1) + (∑ v ∈ gens.erase u, DuOf v) +
                        (DuOf u + u.1 - (uOf x).1) = t + D_H - (uOf x).1 := by omega
                    rw [← hdeg_eq]
                    exact ((hcoeff_hom u hu).1.mul hrest_hom).mul hpu_hom
              refine ⟨fun x ↦ ⟨g_x x, (mem_homogeneousSubmodule _ _).mpr (hg_x_hom x)⟩, ?_⟩
              dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
              rw [hgeq, Finset.mul_sum]
              have hterm : ∀ u ∈ gens,
                  ψ H * (ψ (coeff u) * Ideal.Quotient.mk I u.2) =
                    ∑ x : Bfin, ψ (coeff u * (∏ v ∈ gens.erase u, q₀Of v) * puOf u x) *
                      Ideal.Quotient.mk I (uOf x).2 := by
                intro u hu
                have hH_split : H = q₀Of u * ∏ v ∈ gens.erase u, q₀Of v :=
                  (Finset.mul_prod_erase gens q₀Of hu).symm
                have hu_rel : ψ (q₀Of u) * Ideal.Quotient.mk I u.2 =
                    ∑ x : Bfin, ψ (puOf u x) * Ideal.Quotient.mk I (uOf x).2 := by
                  simp only [q₀Of, puOf, hu, ↓reduceDIte]
                  exact (hgen_rel u hu).choose_spec.choose_spec.choose_spec.2.2.2
                calc ψ H * (ψ (coeff u) * Ideal.Quotient.mk I u.2)
                    = ψ (coeff u * ∏ v ∈ gens.erase u, q₀Of v) *
                        (ψ (q₀Of u) * Ideal.Quotient.mk I u.2) := by
                      rw [hH_split, map_mul, map_mul]; ring
                  _ = ψ (coeff u * ∏ v ∈ gens.erase u, q₀Of v) *
                        ∑ x : Bfin, ψ (puOf u x) * Ideal.Quotient.mk I (uOf x).2 := by
                      rw [hu_rel]
                  _ = ∑ x : Bfin, ψ (coeff u * (∏ v ∈ gens.erase u, q₀Of v) * puOf u x) *
                        Ideal.Quotient.mk I (uOf x).2 := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun x _ ↦ ?_
                      simp only [map_mul]; ring
              rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.sum_mul, ← map_sum]⟩
          map_add' := fun a b ↦ Subtype.ext (mul_add _ _ _)
          map_smul' := fun r a ↦ Subtype.ext (by
            change ψ H * (r • a.1) = r • (ψ H * a.1)
            rw [mul_smul_comm]) }
      have hmulH_inj : Function.Injective mulH := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        have h0 : ψ H * a.1 = 0 := congrArg Subtype.val ha
        exact Subtype.ext ((mul_eq_zero.mp h0).resolve_left hψH_ne)
      have h1 := LinearMap.finrank_le_finrank_of_injective hmulH_inj
      have h2 := LinearMap.finrank_range_le Φ
      rw [finrank_range_gradedQuotientToQuotient] at h1
      rw [Module.finrank_pi_fintype] at h2
      refine (h1.trans h2).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hilbertFunction_def]
      exact (Submodule.quotEquivOfEqBot
        (idealHomogeneousSubmodule (⊥ : Ideal P₀) (t + D_H - (uOf x).1))
        (Submodule.ext fun q ↦ by simp [mem_idealHomogeneousSubmodule_iff])).symm.finrank_eq
    have hrhs_lim : Tendsto (fun t : ℕ ↦
        ((∑ x : Bfin, hilbertFunction (⊥ : Ideal P₀) (t + D_H - (uOf x).1) : ℕ) : ℝ) *
          (n.factorial : ℝ) / (t : ℝ) ^ n) atTop (𝓝 (Bfin.card : ℝ)) := by
      have ht := tendsto_finsetSum (Finset.univ : Finset Bfin) fun x _ ↦
        hilbertFunction_bot_add_tendsto_one (K := K) n D_H (uOf x).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one] at ht
      refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    have hreal : (deg : ℝ) ≤ (Bfin.card : ℝ) := by
      refine le_of_tendsto_of_tendsto hIDimDeg.tendsto hrhs_lim ?_
      filter_upwards [eventually_ge_atTop bmax] with t ht
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hhilb_le t (by omega))) (by positivity))
        (by positivity)
    rw [hfinrank_eq_card]
    exact_mod_cast hreal
  exact ⟨hFD, le_antisymm hfinrank_le hdeg_le, hR_finite⟩

private lemma exists_bounded_primitive_hypersurface [CharZero K] {M n deg : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIDimDeg : HasHilbertDimDeg I n deg)
    (cNoeth : Fin (n + 1) → Fin M → ℕ)
    (hcNoeth_le : ∀ i j, cNoeth i j ≤ deg)
    [IsDomain (MvPolynomial (Fin M) K ⧸ I)]
    [Algebra (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I)]
    (hAlgMap : ∀ p : MvPolynomial (Fin (n + 1)) K,
      algebraMap (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I) p =
        ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)) p)
    [FaithfulSMul (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I)]
    [Module.Finite (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I)]
    (F₀ E : Type*) [Field F₀] [Field E]
    [Algebra (MvPolynomial (Fin (n + 1)) K) F₀]
    [IsFractionRing (MvPolynomial (Fin (n + 1)) K) F₀]
    [Algebra (MvPolynomial (Fin M) K ⧸ I) E]
    [IsFractionRing (MvPolynomial (Fin M) K ⧸ I) E]
    [Algebra K F₀]
    [Algebra K E] [IsScalarTower K (MvPolynomial (Fin M) K ⧸ I) E]
    [Algebra (MvPolynomial (Fin (n + 1)) K) E]
    [IsScalarTower (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I) E]
    [Algebra F₀ E]
    [IsScalarTower (MvPolynomial (Fin (n + 1)) K) F₀ E]
    [IsScalarTower K F₀ E]
    [FiniteDimensional F₀ E]
    (hfinrank_eq : Module.finrank F₀ E = deg) :
    ∃ (cPrim : Fin M → ℕ) (f : MvPolynomial (Fin (n + 2)) K),
      (∀ i j, Fin.cons (α := fun _ ↦ Fin M → ℕ) cPrim cNoeth i j ≤ deg ^ 2) ∧
      f.IsHomogeneous deg ∧
      (finSuccEquiv K (n + 1) f).Monic ∧
      (finSuccEquiv K (n + 1) f).natDegree = deg ∧
      I.comap (linearProjAlgHom (K := K) (Fin.cons cPrim cNoeth)).toRingHom = Ideal.span {f} ∧
      pderiv (0 : Fin (n + 2)) f ∉ Ideal.span {f} := by
  classical
  let P₀ := MvPolynomial (Fin (n + 1)) K
  let R := MvPolynomial (Fin M) K ⧸ I
  have : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap K F₀).injective
  let Ω := AlgebraicClosure F₀
  have hcard_emb : Nat.card (E →ₐ[F₀] Ω) = deg := by
    rw [AlgHom.natCard_of_splits F₀ E Ω (fun _ ↦ IsAlgClosed.splits _), hfinrank_eq]
  have hfin_emb : Finite (E →ₐ[F₀] Ω) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard_emb]
      exact (Nat.pos_of_ne_zero (by have := hIDimDeg.one_le_deg; omega)).ne')
  let embs : Finset (E →ₐ[F₀] Ω) := Set.Finite.toFinset (Set.toFinite Set.univ)
  have hembs_card : embs.card = deg := by
    rw [← hcard_emb]
    have h1 : (Set.univ : Set (E →ₐ[F₀] Ω)).ncard = Nat.card (E →ₐ[F₀] Ω) := Set.ncard_univ _
    rw [← h1]
    exact (Set.ncard_eq_toFinset_card _ (Set.toFinite Set.univ)).symm
  let eqSub (p : (E →ₐ[F₀] Ω) × (E →ₐ[F₀] Ω)) : Submodule K E :=
    LinearMap.ker ((p.1.toLinearMap.restrictScalars K) - (p.2.toLinearMap.restrictScalars K))
  let S_eq : Finset (Submodule K E) :=
    ((embs ×ˢ embs).filter fun p ↦ p.1 ≠ p.2).image eqSub
  have hS_eq_card : S_eq.card ≤ deg ^ 2 := by
    calc S_eq.card ≤ ((embs ×ˢ embs).filter fun p ↦ p.1 ≠ p.2).card := Finset.card_image_le
      _ ≤ (embs ×ˢ embs).card := Finset.card_filter_le _ _
      _ = embs.card * embs.card := Finset.card_product _ _
      _ = deg ^ 2 := by rw [hembs_card, sq]
  have hS_eq_avoid : ∀ W ∈ S_eq, ∃ j : Fin M, algebraMap R E (Ideal.Quotient.mk I (X j)) ∉ W := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨⟨σ, τ⟩, hp, rfl⟩
    have hne : σ ≠ τ := (Finset.mem_filter.mp hp).2
    by_contra hall
    push Not at hall
    apply hne
    have hR : ∀ r : R, σ (algebraMap R E r) = τ (algebraMap R E r) := by
      intro r
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
      induction g using MvPolynomial.induction_on with
      | C a =>
        have ha : algebraMap R E (Ideal.Quotient.mk I (C a)) =
            algebraMap F₀ E (algebraMap K F₀ a) := by
          rw [← IsScalarTower.algebraMap_apply K F₀ E, IsScalarTower.algebraMap_apply K R E]
          rfl
        rw [ha, σ.commutes, τ.commutes]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp =>
        have hj : σ (algebraMap R E (Ideal.Quotient.mk I (X j))) =
            τ (algebraMap R E (Ideal.Quotient.mk I (X j))) := by
          have hmem : algebraMap R E (Ideal.Quotient.mk I (X j)) ∈ eqSub (σ, τ) := hall j
          rw [LinearMap.mem_ker, LinearMap.sub_apply] at hmem
          exact sub_eq_zero.mp hmem
        simp [map_mul, hp, hj]
    ext z
    obtain ⟨⟨num, ⟨den, hden⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
    change σ (IsLocalization.mk' E num ⟨den, hden⟩) = τ (IsLocalization.mk' E num ⟨den, hden⟩)
    rw [IsFractionRing.mk'_eq_div, map_div₀, map_div₀, hR num, hR den]
  obtain ⟨cPrim, hcPrim_le, hcPrim_avoid⟩ := exists_nat_linearCombo_notMem_submodules (K := K)
    (v := fun j : Fin M ↦ algebraMap R E (Ideal.Quotient.mk I (X j))) S_eq hS_eq_avoid
  let y_R : R := Ideal.Quotient.mk I (natLinearForm (K := K) cPrim)
  let y_E : E := algebraMap R E y_R
  have hy_eq_sum : y_E = ∑ j : Fin M, ((cPrim j : ℕ) : K) •
      algebraMap R E (Ideal.Quotient.mk I (X j)) := by
    simp only [y_E, y_R, natLinearForm_def, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : algebraMap R E (Ideal.Quotient.mk I (C ((cPrim j : ℕ) : K))) =
        algebraMap K E ((cPrim j : ℕ) : K) := by
      rw [IsScalarTower.algebraMap_apply K R E]; rfl
    rw [hc, Algebra.smul_def]
  have hy_inj : Function.Injective (fun φ : E →ₐ[F₀] Ω ↦ φ y_E) := by
    intro σ τ hστ
    by_contra hne
    have hmem_pair : (σ, τ) ∈ (embs ×ˢ embs).filter fun p ↦ p.1 ≠ p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [embs], by simp [embs]⟩, hne⟩
    have hnot := hcPrim_avoid (eqSub (σ, τ)) (Finset.mem_image_of_mem _ hmem_pair)
    rw [← hy_eq_sum] at hnot
    apply hnot
    rw [LinearMap.mem_ker, LinearMap.sub_apply]
    exact sub_eq_zero.mpr hστ
  have hy_deg : (minpoly F₀ y_E).natDegree = deg := by
    rw [← hfinrank_eq, ← Field.primitive_element_iff_minpoly_natDegree_eq F₀ y_E,
      Field.primitive_element_iff_algHom_eq_of_eval' F₀ Ω (fun _ ↦ IsAlgClosed.splits _) y_E]
    exact hy_inj
  have : UniqueFactorizationMonoid P₀ := MvPolynomial.uniqueFactorizationMonoid (Fin (n + 1))
  have : IsIntegrallyClosed P₀ := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hy_int : IsIntegral P₀ y_R := Algebra.IsIntegral.isIntegral y_R
  let p : Polynomial P₀ := minpoly P₀ y_R
  have hp_monic : p.Monic := minpoly.monic hy_int
  have hp_map : minpoly F₀ y_E = p.map (algebraMap P₀ F₀) :=
    minpoly.isIntegrallyClosed_eq_field_fractions F₀ E hy_int
  have hp_natDeg : p.natDegree = deg := by
    rw [← hy_deg, hp_map, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective P₀ F₀)]
  let f : MvPolynomial (Fin (n + 2)) K := (finSuccEquiv K (n + 1)).symm p
  let A : Fin (n + 2) → Fin M → ℕ := Fin.cons cPrim cNoeth
  have hA_le : ∀ i j, A i j ≤ deg ^ 2 := by
    intro i j
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · simpa [A] using le_trans (hcPrim_le j) hS_eq_card
    · have h1 := hcNoeth_le r j
      have hdeg1 : 1 ≤ deg := hIDimDeg.one_le_deg
      have hsq : deg ≤ deg ^ 2 := by nlinarith
      simpa [A] using le_trans h1 hsq
  have hcomap : I.comap (linearProjAlgHom (K := K) A).toRingHom = Ideal.span {f} := by
    ext g
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    have hsucc : (fun j : Fin (n + 1) ↦ A j.succ) = cNoeth := by funext j; simp [A]
    have h0 : A 0 = cPrim := by simp [A]
    have haeval_g : Ideal.Quotient.mk I (linearProjAlgHom (K := K) A g) =
        Polynomial.aeval y_R (finSuccEquiv K (n + 1) g) := by
      rw [eval_finSuccEquiv_eq_aeval A g, hsucc, h0, Polynomial.aeval_def]
      congr 1
      exact RingHom.ext fun q ↦ (hAlgMap q).symm
    constructor
    · intro hgI
      have hzero : Polynomial.aeval y_R (finSuccEquiv K (n + 1) g) = 0 := by
        rw [← haeval_g, Ideal.Quotient.eq_zero_iff_mem]
        exact hgI
      have hdvd : p ∣ finSuccEquiv K (n + 1) g := minpoly.isIntegrallyClosed_dvd hy_int hzero
      rcases hdvd with ⟨q, hq⟩
      refine ⟨(finSuccEquiv K (n + 1)).symm q, ?_⟩
      apply (finSuccEquiv K (n + 1)).injective
      simpa [f] using hq
    · rintro ⟨q, rfl⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk I (linearProjAlgHom (K := K) A (f * q)) = 0
      rw [haeval_g, map_mul, map_mul]
      have hf_eq : finSuccEquiv K (n + 1) f = p := (finSuccEquiv K (n + 1)).apply_symm_apply p
      rw [hf_eq, minpoly.aeval P₀ y_R, zero_mul]
  have hf_hom : f.IsHomogeneous deg := by
    let f_deg : MvPolynomial (Fin (n + 2)) K := homogeneousComponent deg f
    have hf_in : f ∈ I.comap (linearProjAlgHom (K := K) A).toRingHom := by
      rw [hcomap]; exact Ideal.subset_span (Set.mem_singleton f)
    have hf_deg_in : f_deg ∈ Ideal.span {f} := by
      rw [← hcomap]
      exact homogeneousComponent_mem_ideal (isHomogeneous_comap_linearProjAlgHom hIHom A) hf_in deg
    rcases Ideal.mem_span_singleton.mp hf_deg_in with ⟨w, hw⟩
    let q : Polynomial P₀ := finSuccEquiv K (n + 1) f_deg
    have hq_dvd : p ∣ q := ⟨finSuccEquiv K (n + 1) w, by
      have := congrArg (finSuccEquiv K (n + 1)) hw
      simpa [q, f] using this⟩
    have hq_coeff_zero : ∀ k, deg < k → q.coeff k = 0 := by
      intro k hk
      ext d
      rw [finSuccEquiv_coeff_coeff]
      change (homogeneousComponent deg f).coeff (Finsupp.cons k d) = 0
      refine (homogeneousComponent_isHomogeneous deg f).coeff_eq_zero ?_
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
      simp only [Finsupp.cons_zero, Finsupp.cons_succ]
      omega
    have hq_coeff_deg : q.coeff deg = 1 := by
      ext d
      rw [finSuccEquiv_coeff_coeff]
      by_cases hd0 : d = 0
      · subst hd0
        have hwt : (Finsupp.cons deg (0 : Fin (n + 1) →₀ ℕ)).degree = deg := by
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
          simp
        rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd hwt h,
          ← finSuccEquiv_coeff_coeff,
          show finSuccEquiv K (n + 1) f = p from (finSuccEquiv K (n + 1)).apply_symm_apply p,
          ← hp_natDeg, hp_monic.coeff_natDegree]
      · rw [(homogeneousComponent_isHomogeneous deg f).coeff_eq_zero ?_]
        · simp [coeff_one, Ne.symm hd0]
        · have hd_pos : 0 < ∑ j : Fin (n + 1), d j := by
            obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hd0
            simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
            have hle : d j ≤ ∑ r : Fin (n + 1), d r :=
              Finset.single_le_sum (f := fun r ↦ d r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
          simp only [Finsupp.cons_zero, Finsupp.cons_succ]
          omega
    have hq_natDeg : q.natDegree = deg := by
      refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hq_coeff_zero) ?_
      exact Polynomial.le_natDegree_of_ne_zero (by rw [hq_coeff_deg]; exact one_ne_zero)
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_natDeg, hq_coeff_deg]
    rcases hq_dvd with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun h0 ↦ hq_monic.ne_zero (by simp [hr, h0])
    have hr_deg0 : r.natDegree = 0 := by
      have hdeg_add := Polynomial.natDegree_mul hp_monic.ne_zero hr_ne
      rw [← hr, hq_natDeg, hp_natDeg] at hdeg_add
      omega
    have hr_lc : r.leadingCoeff = 1 := by
      have hlc := Polynomial.leadingCoeff_mul p r
      rw [← hr, hq_monic.leadingCoeff, hp_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hr_one : r = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg0]
      have : r.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hr_deg0] using hr_lc
      rw [this, map_one]
    have hqp : q = p := by rw [hr, hr_one, mul_one]
    have hf_eq : f_deg = f := (finSuccEquiv K (n + 1)).injective (by simpa [q, f] using hqp)
    rw [← hf_eq]
    exact homogeneousComponent_isHomogeneous deg f
  have hpderiv_notMem : pderiv (0 : Fin (n + 2)) f ∉ Ideal.span {f} := by
    intro hmem
    rcases Ideal.mem_span_singleton.mp hmem with ⟨w, hw⟩
    have hdvd : p ∣ p.derivative := by
      refine ⟨finSuccEquiv K (n + 1) w, ?_⟩
      have h1 := congrArg (finSuccEquiv K (n + 1)) hw
      rw [finSuccEquiv_pderiv_zero, map_mul,
        show finSuccEquiv K (n + 1) f = p from (finSuccEquiv K (n + 1)).apply_symm_apply p] at h1
      exact h1
    have hdeg_pos : 0 < p.natDegree := by rw [hp_natDeg]; exact hIDimDeg.one_le_deg
    have hpderiv_ne : p.derivative ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun g : Polynomial P₀ ↦ g.coeff (p.natDegree - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg_pos,
        hp_monic.coeff_natDegree, one_mul] at hcoeff
      have hcast_eq : ((p.natDegree - 1 : ℕ) : P₀) + 1 = ((p.natDegree : ℕ) : P₀) := by
        norm_cast; omega
      rw [hcast_eq] at hcoeff
      have hcast_ne : ((p.natDegree : ℕ) : P₀) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
      exact hcast_ne hcoeff
    rcases hdvd with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun h0 ↦ hpderiv_ne (by simp [hr, h0])
    have hle : p.natDegree ≤ p.derivative.natDegree := by
      rw [hr, Polynomial.natDegree_mul hp_monic.ne_zero hr_ne]
      exact Nat.le_add_right _ _
    exact not_lt_of_ge hle (Polynomial.natDegree_derivative_lt hdeg_pos.ne')
  exact ⟨cPrim, f, hA_le, hf_hom, by simpa [f] using hp_monic, by simpa [f] using hp_natDeg,
    hcomap, hpderiv_notMem⟩

private lemma exists_bounded_linear_projection_of_alg [CharZero K] {M n deg : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIDimDeg : HasHilbertDimDeg I n deg)
    (cNoeth : Fin (n + 1) → Fin M → ℕ)
    (hcNoeth_le : ∀ i j, cNoeth i j ≤ deg)
    (gens : Finset (Σ _d : ℕ, MvPolynomial (Fin M) K))
    (hgens_hom : ∀ u ∈ gens, u.2.IsHomogeneous u.1)
    (hgraded_gen : ∀ (t : ℕ) (g : MvPolynomial (Fin M) K), g.IsHomogeneous t →
      ∃ coeff : (Σ _d : ℕ, MvPolynomial (Fin M) K) → MvPolynomial (Fin (n + 1)) K,
        (∀ u ∈ gens, (coeff u).IsHomogeneous (t - u.1) ∧ (t < u.1 → coeff u = 0)) ∧
        Ideal.Quotient.mk I g =
          ∑ u ∈ gens,
            ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)) (coeff u) *
              Ideal.Quotient.mk I u.2)
    (hψ_inj : Function.Injective ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)))
    [IsDomain (MvPolynomial (Fin M) K ⧸ I)]
    [Algebra (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I)]
    (hAlgMap : ∀ p : MvPolynomial (Fin (n + 1)) K,
      algebraMap (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I) p =
        ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)) p)
    [IsScalarTower K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I)]
    [FaithfulSMul (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I)]
    (F₀ E : Type*) [Field F₀] [Field E]
    [Algebra (MvPolynomial (Fin (n + 1)) K) F₀]
    [IsFractionRing (MvPolynomial (Fin (n + 1)) K) F₀]
    [Algebra (MvPolynomial (Fin M) K ⧸ I) E]
    [IsFractionRing (MvPolynomial (Fin M) K ⧸ I) E]
    [Algebra K F₀] [IsScalarTower K (MvPolynomial (Fin (n + 1)) K) F₀]
    [Algebra K E] [IsScalarTower K (MvPolynomial (Fin M) K ⧸ I) E]
    [Algebra (MvPolynomial (Fin (n + 1)) K) E]
    [IsScalarTower (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin M) K ⧸ I) E] :
    ∃ (cPrim : Fin M → ℕ) (f : MvPolynomial (Fin (n + 2)) K),
      (∀ i j, Fin.cons (α := fun _ ↦ Fin M → ℕ) cPrim cNoeth i j ≤ deg ^ 2) ∧
      f.IsHomogeneous deg ∧
      (finSuccEquiv K (n + 1) f).Monic ∧
      (finSuccEquiv K (n + 1) f).natDegree = deg ∧
      I.comap (linearProjAlgHom (K := K) (Fin.cons cPrim cNoeth)).toRingHom = Ideal.span {f} ∧
      pderiv (0 : Fin (n + 2)) f ∉ Ideal.span {f} := by
  let P₀ := MvPolynomial (Fin (n + 1)) K
  let R := MvPolynomial (Fin M) K ⧸ I
  have hinjE : Function.Injective (algebraMap P₀ E) := by
    have hcomp : algebraMap P₀ E = (algebraMap R E).comp (algebraMap P₀ R) :=
      IsScalarTower.algebraMap_eq P₀ R E
    rw [hcomp]
    exact (IsFractionRing.injective R E).comp (by
      intro a b hab
      exact hψ_inj (by rwa [← hAlgMap a, ← hAlgMap b]))
  let hAlgF0E : Algebra F₀ E := (IsFractionRing.lift (K := F₀) hinjE).toAlgebra
  have hTowerP0F0E : @IsScalarTower P₀ F₀ E _ hAlgF0E.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq P₀ F₀ E _ _ _ _ hAlgF0E _
      fun x ↦ (IsFractionRing.lift_algebraMap (K := F₀) hinjE x).symm
  obtain ⟨hFD, hfinrank_eq, hR_fin⟩ :=
    @noether_fractionRing_span_and_finrank K _ M n deg I hIHom hIDimDeg cNoeth gens hgens_hom
      hgraded_gen hψ_inj inferInstance inferInstance hAlgMap
      F₀ E inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance hAlgF0E hTowerP0F0E
  have hTowerKF0E : @IsScalarTower K F₀ E _ hAlgF0E.toSMul _ := by
    refine @IsScalarTower.of_algebraMap_eq K F₀ E _ _ _ _ hAlgF0E _ fun r ↦ ?_
    rw [IsScalarTower.algebraMap_apply K P₀ F₀ r]
    have h1 := @IsScalarTower.algebraMap_apply P₀ F₀ E _ _ _ _ hAlgF0E _ hTowerP0F0E
      (algebraMap K P₀ r)
    rw [← h1, IsScalarTower.algebraMap_apply P₀ R E,
      ← IsScalarTower.algebraMap_apply K P₀ R, ← IsScalarTower.algebraMap_apply K R E]
  exact @exists_bounded_primitive_hypersurface K _ _ M n deg I hIHom hIDimDeg cNoeth hcNoeth_le
    inferInstance inferInstance hAlgMap inferInstance hR_fin
    F₀ E inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    hAlgF0E hTowerP0F0E hTowerKF0E hFD hfinrank_eq

end TheoremBHelpers

section TheoremB

variable {K : Type*} [Field K]

/-- **Bounded-Height Linear Projection**: for every relevant homogeneous prime ideal
`I ⊆ K[X_0, ..., X_{M-1}]` over a characteristic-zero field `K` with `HasHilbertDimDeg I n deg`,
there exist a matrix `A : Fin (n + 2) → Fin M → ℕ` with entries bounded by `deg ^ 2` and a
homogeneous form `f ∈ K[Y_0, ..., Y_{n+1}]` of degree `deg` such that:
1. `f` is monic of degree `deg` in `Y_0` (via `finSuccEquiv`),
2. `I.comap (linearProjAlgHom A) = Ideal.span {f}`,
3. `pderiv 0 f ∉ Ideal.span {f}`, and
4. the linear projection is base-point free on `V(I)`. -/
theorem exists_bounded_linear_projection [CharZero K] {M n deg : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, X i ∉ I)
    (hIDimDeg : HasHilbertDimDeg I n deg) :
    ∃ (A : Fin (n + 2) → Fin M → ℕ) (f : MvPolynomial (Fin (n + 2)) K),
      (∀ i j, A i j ≤ deg ^ 2) ∧
      f.IsHomogeneous deg ∧
      (finSuccEquiv K (n + 1) f).Monic ∧
      (finSuccEquiv K (n + 1) f).natDegree = deg ∧
      I.comap (linearProjAlgHom (K := K) A).toRingHom = Ideal.span {f} ∧
      pderiv (0 : Fin (n + 2)) f ∉ Ideal.span {f} ∧
      ∀ x : Fin M → K, x ≠ 0 → (∀ g ∈ I, MvPolynomial.eval x g = 0) →
        ∃ i : Fin (n + 2), MvPolynomial.eval x (natLinearForm (K := K) (A i)) ≠ 0 := by
  obtain ⟨cNoeth, t₀, hcNoeth_le, ht₀_zero⟩ :=
    exists_bounded_noether_forms hIHom hIPrime hIRel hIDimDeg
  obtain ⟨gens, hgens_hom, hgraded_gen, hψ_inj, hbase_free⟩ :=
    noether_graded_gen_and_inj hIHom hIPrime hIDimDeg cNoeth ht₀_zero
  let P₀ := MvPolynomial (Fin (n + 1)) K
  let R := MvPolynomial (Fin M) K ⧸ I
  let ψ : P₀ →ₐ[K] R := (Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)
  have hDom : IsDomain R := (Ideal.Quotient.isDomain_iff_prime I).mpr hIPrime
  let hAlg : Algebra P₀ R := ψ.toRingHom.toAlgebra
  have hAlgMap : ∀ p : P₀, @algebraMap P₀ R _ _ hAlg p = ψ p := fun _ ↦ rfl
  have hTowerKP0R : @IsScalarTower K P₀ R _ hAlg.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq K P₀ R _ _ _ _ hAlg _ fun r ↦ (ψ.commutes r).symm
  have hFaith : @FaithfulSMul P₀ R hAlg.toSMul :=
    (@faithfulSMul_iff_algebraMap_injective P₀ R _ _ hAlg).mpr hψ_inj
  let hAlgP0E : Algebra P₀ (FractionRing R) :=
    ((algebraMap R (FractionRing R)).comp ψ.toRingHom).toAlgebra
  have hTowerP0RE : @IsScalarTower P₀ R (FractionRing R) hAlg.toSMul _ hAlgP0E.toSMul :=
    @IsScalarTower.of_algebraMap_eq P₀ R (FractionRing R) _ _ _ hAlg _ hAlgP0E fun _ ↦ rfl
  obtain ⟨cPrim, f, hA_le, hf_hom, hf_monic, hf_deg, hcomap, hpderiv⟩ :=
    @exists_bounded_linear_projection_of_alg K _ _ M n deg I hIHom hIDimDeg cNoeth hcNoeth_le
      gens hgens_hom hgraded_gen hψ_inj hDom hAlg hAlgMap hTowerKP0R hFaith
      (FractionRing P₀) (FractionRing R) inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      hAlgP0E hTowerP0RE
  refine ⟨Fin.cons cPrim cNoeth, f, hA_le, hf_hom, hf_monic, hf_deg, hcomap, hpderiv, ?_⟩
  intro x hx hxI
  obtain ⟨r, hr⟩ := hbase_free x hx hxI
  exact ⟨r.succ, by simpa using hr⟩

end TheoremB

end MvPolynomial
