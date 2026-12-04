module

public import PaperLib.Geometry.RealAlgebraic.AdditiveCoordPDE
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.Combinatorics.PlanarIncidence.AlgebraicCurveIncidence
import PaperLib.Geometry.RealAlgebraic.CoprimeGridBound
import PaperLib.Geometry.RealAlgebraic.ProductFiberPDE
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Four-Variable Elekes–Szabó Grid Bound via Planar Curve Incidences

This module deduces the four-dimensional algebraic Elekes–Szabó Cartesian grid bound for any
complex-irreducible polynomial $F \in \mathbb{R}[X_0, X_1, X_2, X_3]$ with all first partial
derivatives nonzero failing divisibility of `PaperLib.RealAlgebraic.additiveRatioPDE 0 1 2 3 F`
from `PlanarIncidence.pach_sharir_real_pts_complex_curve_incidences`
(`PaperLib.Combinatorics.PlanarIncidence.AlgebraicCurveIncidence`).

Using the exceptional curve polynomials $U(X_0, X_1)$ and $V(X_2, X_3)$ extracted in
`PaperLib.Geometry.RealAlgebraic.ProductFiberPDE` and the uniform coprime grid bounds of
`PaperLib.Geometry.RealAlgebraic.CoprimeGridBound`, the complement of $\{U = 0\} \cup \{V = 0\}$
has fiber multiplicity at most $d^2$, admits a greedy conflict-graph $(d^3 + 1)$-coloring on the
point side eliminating all $K_{2, d^3 + 1}$ complete bipartite incidence subgraphs, and therefore
satisfies the uniform $O_d(n^{8/3})$ grid bound.

Proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.RealAlgebraic.elekes_szabo_four_of_not_dvd_additiveRatioPDE`:
  uniform $O_d(n^{8/3})$ Cartesian grid bound for complex-irreducible four-variable real
  polynomials with all partial derivatives nonzero and `¬ (F ∣ additiveRatioPDE 0 1 2 3 F)`.

## References

* J. Pach and M. Sharir, *On the number of incidences between points and curves*,
  Combinatorics, Probability and Computing **7**(1) (1998), 121–127.
* O. E. Raz, M. Sharir, and F. de Zeeuw, *The Elekes–Szabó Theorem in Four Dimensions*,
  Israel Journal of Mathematics **227**(2) (2018), 663–690.
-/

public section

open MvPolynomial Set
open PaperLib.Geometry.RealAlgebraic

namespace PaperLib.RealAlgebraic

section Helpers

private lemma vec2_eta (x : Fin 2 → ℂ) : ![x 0, x 1] = x :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma mem_zeroLocus_span_singleton {K : Type*} [Field K] (g : MvPolynomial (Fin 2) K)
    (x : Fin 2 → K) :
    x ∈ MvPolynomial.zeroLocus K (Ideal.span {g}) ↔ MvPolynomial.eval x g = 0 := by
  rw [MvPolynomial.zeroLocus_span]
  simp [MvPolynomial.aeval_eq_eval]

private lemma totalDegree_multiset_prod_fin2 {S : Multiset (MvPolynomial (Fin 2) ℂ)}
    (hS : ∀ p ∈ S, p ≠ 0) :
    S.prod.totalDegree = (S.map MvPolynomial.totalDegree).sum := by
  induction S using Multiset.induction with
  | empty => simp
  | @cons p S ih =>
    have hp : p ≠ 0 := hS p (Multiset.mem_cons_self p S)
    have hS' : ∀ q ∈ S, q ≠ 0 := fun q hq ↦ hS q (Multiset.mem_cons_of_mem hq)
    have hprod : S.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hS' 0 h0 rfl
    rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hp hprod,
      Multiset.map_cons, Multiset.sum_cons, ih hS']

private lemma card_factors_le_totalDegree_fin2 {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0) :
    (UniqueFactorizationMonoid.factors f).card ≤ f.totalDegree ∧
      (UniqueFactorizationMonoid.factors f).toFinset.card ≤ f.totalDegree := by
  classical
  set nf := UniqueFactorizationMonoid.factors f
  have hnf_irr : ∀ q ∈ nf, Irreducible q := fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_factor q hq
  have hnf_nz : ∀ q ∈ nf, q ≠ 0 := fun q hq ↦ (hnf_irr q hq).ne_zero
  have hnf_pos : ∀ q ∈ nf, 1 ≤ q.totalDegree := fun q hq ↦ by
    have hq_irr := hnf_irr q hq
    by_contra hlt
    exact hq_irr.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hq_irr.ne_zero).mpr (by omega))
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf
  have hprod_nz : nf.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hnf_nz 0 h0 rfl
  have hdeg_eq : f.totalDegree = nf.prod.totalDegree +
      (u : MvPolynomial (Fin 2) ℂ).totalDegree := by
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain hprod_nz u.ne_zero]
  have hcard_le : nf.card ≤ (nf.map MvPolynomial.totalDegree).sum := by
    calc nf.card = (nf.map fun _ ↦ 1).sum := by simp
      _ ≤ (nf.map MvPolynomial.totalDegree).sum :=
          Multiset.sum_map_le_sum_map _ _ fun q hq ↦ hnf_pos q hq
  have hle : nf.card ≤ f.totalDegree := by
    rw [hdeg_eq, totalDegree_multiset_prod_fin2 hnf_nz]; omega
  exact ⟨hle, (Multiset.toFinset_card_le nf).trans hle⟩

private lemma exists_mem_factors_dvd_of_irreducible_dvd {f h : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hh : Irreducible h) (hdvd : h ∣ f) :
    ∃ h₀ ∈ UniqueFactorizationMonoid.factors f, Associated h h₀ := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf
  have hprime : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh
  have hdvd_prod : h ∣ (UniqueFactorizationMonoid.factors f).prod := by
    rcases hdvd with ⟨q, hq⟩
    have hprod_dvd : h ∣ (UniqueFactorizationMonoid.factors f).prod *
        (u : MvPolynomial (Fin 2) ℂ) := by rw [hu]; exact ⟨q, hq⟩
    exact (hprime.dvd_or_dvd hprod_dvd).resolve_right fun hdu ↦
      hh.not_isUnit (isUnit_of_dvd_unit hdu u.isUnit)
  obtain ⟨h₀, hh₀_mem, hh₀_dvd⟩ := hprime.exists_mem_multiset_dvd hdvd_prod
  exact ⟨h₀, hh₀_mem, hh.associated_of_dvd
    (UniqueFactorizationMonoid.irreducible_of_factor h₀ hh₀_mem) hh₀_dvd⟩

private lemma exists_mem_factors_eval_eq_zero_fin2 {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0)
    {p : Fin 2 → ℂ} (hp : eval p f = 0) :
    ∃ g ∈ UniqueFactorizationMonoid.factors f, eval p g = 0 := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf
  have hu_ne : eval p (u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
    (u.isUnit.map (eval p : MvPolynomial (Fin 2) ℂ →+* ℂ)).ne_zero
  have hprod0 : ((UniqueFactorizationMonoid.factors f).map (eval p)).prod = 0 := by
    have hev := congrArg (eval p) hu
    rw [map_mul, hp] at hev
    simpa [map_multiset_prod] using (mul_eq_zero.mp hev).resolve_right hu_ne
  exact Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)

private lemma finSuccEquiv'_monomial_fv {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) (c : R) :
    MvPolynomial.finSuccEquiv' R r (monomial s c) = Polynomial.monomial (s r)
      (monomial (s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn) c) := by
  classical
  have hL : monomial s c =
      C c * (X r ^ s r * ∏ j : Fin n, X (r.succAbove j) ^ s (r.succAbove j)) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succAbove _ r]
  have hR : monomial (s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn) c =
      C c * ∏ j : Fin n, X j ^ s (r.succAbove j) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; simp [Finsupp.comapDomain_apply]
  have hprod : MvPolynomial.finSuccEquiv' R r
      (∏ j : Fin n, X (r.succAbove j) ^ s (r.succAbove j)) =
      Polynomial.C (∏ j : Fin n, X j ^ s (r.succAbove j)) := by
    simp [map_prod, MvPolynomial.finSuccEquiv'_X_succAbove]
  rw [hL, map_mul, map_mul, map_pow, MvPolynomial.finSuccEquiv'_C,
    MvPolynomial.finSuccEquiv'_X_self, hprod, mul_left_comm, ← Polynomial.C_mul, ← hR,
    mul_comm (Polynomial.X ^ s r), Polynomial.C_mul_X_pow_eq_monomial]

private lemma mapDomain_comapDomain_succAbove_fv {n : ℕ} (r : Fin (n + 1))
    (s : Fin (n + 1) →₀ ℕ) :
    (s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn).mapDomain r.succAbove +
      Finsupp.single r (s r) = s := by
  ext i; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove r i
  · simp [Finsupp.mapDomain_of_notMem_range]
  · simp [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
      Finsupp.comapDomain_apply]

private lemma coeff_coeff_finSuccEquiv'_fv {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) (k : ℕ) (d : Fin n →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv' R r f).coeff k).coeff d =
      f.coeff (d.mapDomain r.succAbove + Finsupp.single r k) := by
  classical
  induction f using MvPolynomial.induction_on' generalizing k d with
  | add p q hp hq => simp [hp, hq]
  | monomial s c =>
    rw [finSuccEquiv'_monomial_fv, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hsr
    · subst hsr; rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn = d ↔
          d.mapDomain r.succAbove + Finsupp.single r (s r) = s :=
        ⟨by rintro rfl; exact mapDomain_comapDomain_succAbove_fv r s, fun heq ↦ by
          ext j; simpa [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
            Finsupp.comapDomain_apply] using
            (congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g (r.succAbove j)) heq).symm⟩
      simp [hiff, eq_comm]
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial]
      symm; rw [ite_eq_right_iff]; intro heq; exfalso; apply hsr
      simpa [Finsupp.mapDomain_of_notMem_range] using
        congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g r) heq

private lemma natDegree_finSuccEquiv'_fv {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) :
    (MvPolynomial.finSuccEquiv' R r f).natDegree = f.degreeOf r := by
  classical
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun k hk ↦ MvPolynomial.ext _ _ fun d ↦ ?_
    rw [coeff_coeff_finSuccEquiv'_fv, AddMonoidAlgebra.coeff_zero]; by_contra hnz
    have hle := MvPolynomial.monomial_le_degreeOf r (MvPolynomial.mem_support_iff.mpr hnz)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hle; omega
  · rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ Polynomial.le_natDegree_of_ne_zero fun h0 ↦ ?_
    have hd_mem : s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn ∈
        ((MvPolynomial.finSuccEquiv' R r f).coeff (s r)).support := by
      simp only [MvPolynomial.mem_support_iff, coeff_coeff_finSuccEquiv'_fv,
        mapDomain_comapDomain_succAbove_fv]
      exact MvPolynomial.mem_support_iff.mp hs
    simp [h0] at hd_mem

private lemma infinite_zeroLocus_fin2_of_irreducible {g : MvPolynomial (Fin 2) ℂ}
    (hg : Irreducible g) : Set.Infinite {z : Fin 2 → ℂ | MvPolynomial.eval z g = 0} := by
  have htd_ne : g.totalDegree ≠ 0 :=
    mt (MvPolynomial.isUnit_iff_totalDegree_eq_zero hg.ne_zero).mpr hg.not_isUnit
  have hex : ∃ i : Fin 2, 0 < g.degreeOf i := by
    by_contra! hall
    exact htd_ne ((MvPolynomial.totalDegree_eq_zero_iff (Fin 2) g).mpr fun t ht i ↦
      Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf i ht).trans (hall i)))
  obtain ⟨i, hi⟩ := hex
  let e := MvPolynomial.finSuccEquiv' ℂ i
  have hdeg_e : (e g).natDegree = g.degreeOf i := natDegree_finSuccEquiv'_fv i g
  let ℓ := (e g).leadingCoeff
  have hℓ_ne : ℓ ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (e.map_ne_zero_iff.mpr hg.ne_zero)
  let ℓ_uni := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) ℓ
  have hℓ_uni_ne : ℓ_uni ≠ 0 := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).map_ne_zero_iff.mpr hℓ_ne
  let bad : Finset ℂ := ℓ_uni.roots.toFinset
  have hgood_inf : (bad : Set ℂ)ᶜ.Infinite := by
    rw [Set.compl_eq_univ_sdiff]
    exact Set.infinite_univ.sdiff bad.finite_toSet
  have hroot : ∀ t ∈ (bad : Set ℂ)ᶜ,
      ∃ z : ℂ, MvPolynomial.eval (i.insertNth z (fun _ ↦ t)) g = 0 := by
    intro t ht
    have ht_ne : MvPolynomial.eval (fun _ : Fin 1 ↦ t) ℓ ≠ 0 := by
      intro h0; apply ht
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hℓ_uni_ne).mpr ?_)
      change ℓ_uni.eval₂ (RingHom.id ℂ) t = 0
      rwa [MvPolynomial.eval₂_const_uniqueAlgEquiv]
    let pt := (e g).map (MvPolynomial.eval (fun _ : Fin 1 ↦ t))
    have hpt_deg : pt.natDegree = g.degreeOf i := by
      refine le_antisymm (Polynomial.natDegree_map_le.trans hdeg_e.le)
        (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [Polynomial.coeff_map, ← hdeg_e]; exact ht_ne
    have hdeg_pos : 0 < pt.degree := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (hpt_deg ▸ hi))]
      exact_mod_cast (hpt_deg ▸ hi)
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
    refine ⟨z, ?_⟩
    have hev := MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id ℂ) i
      (fun _ : Fin 1 ↦ t) z g
    rw [show (MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun _ : Fin 1 ↦ t) :
        MvPolynomial (Fin 1) ℂ →+* ℂ) = MvPolynomial.eval (fun _ : Fin 1 ↦ t) from
      by ext <;> simp] at hev
    exact hev.symm.trans hz
  choose z hz using fun t : {t : ℂ // t ∈ (bad : Set ℂ)ᶜ} ↦ hroot t.1 t.2
  have hinj : Function.Injective
      fun t : {t : ℂ // t ∈ (bad : Set ℂ)ᶜ} ↦
        Fin.insertNth (α := fun _ ↦ ℂ) i (z t) (fun _ : Fin 1 ↦ t.1) := by
    intro t₁ t₂ heq
    have hval := congrFun heq (i.succAbove 0)
    simp only [Fin.insertNth_apply_succAbove] at hval
    exact Subtype.ext hval
  have : Infinite {t : ℂ // t ∈ (bad : Set ℂ)ᶜ} := hgood_inf.to_subtype
  exact (Set.infinite_range_of_injective hinj).mono (by rintro x ⟨t, rfl⟩; exact hz t)

private lemma dvd_of_zeroLocus_subset {g₁ g₂ : MvPolynomial (Fin 2) ℂ}
    (hg₁ : Irreducible g₁) (hsub : ∀ x : Fin 2 → ℂ, eval x g₁ = 0 → eval x g₂ = 0) :
    g₁ ∣ g₂ := by
  refine hg₁.dvd_or_isRelPrime.resolve_right fun hrel ↦ ?_
  have hfin : {x : Fin 2 → ℂ | eval x g₁ = 0 ∧ eval x g₂ = 0}.Finite := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using
      MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hrel
  exact infinite_zeroLocus_fin2_of_irreducible hg₁ (hfin.subset fun x hx ↦ ⟨hx, hsub x hx⟩)

private lemma exists_coloring_of_deg_le {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (hadj_symm : ∀ u v, adj u v → adj v u) (K : ℕ)
    (hdeg : ∀ v ∈ V, (V.filter fun u ↦ u ≠ v ∧ adj v u).card ≤ K) :
    ∃ col : α → Fin (K + 1), ∀ u ∈ V, ∀ v ∈ V, u ≠ v → col u = col v → ¬ adj u v := by
  classical
  have hgen : ∀ W : Finset α, W ⊆ V →
      ∃ col : α → Fin (K + 1), ∀ u ∈ W, ∀ v ∈ W, u ≠ v → col u = col v → ¬ adj u v := by
    intro W
    induction W using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ ↦ 0, fun _ hu ↦ by simp at hu⟩
    | @insert v W hv ih =>
      intro hsub
      have hvV : v ∈ V := hsub (Finset.mem_insert_self v W)
      have hWV : W ⊆ V := (Finset.subset_insert v W).trans hsub
      obtain ⟨col, hcol⟩ := ih hWV
      let nbrs := W.filter fun u ↦ adj v u
      let used : Finset (Fin (K + 1)) := nbrs.image col
      have hnbrs_sub : nbrs ⊆ V.filter fun u ↦ u ≠ v ∧ adj v u := fun u hu ↦ by
        obtain ⟨huW, hadj⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨hWV huW, fun heq ↦ hv (heq ▸ huW), hadj⟩
      have hused_lt : used.card < (Finset.univ : Finset (Fin (K + 1))).card := by
        calc used.card ≤ nbrs.card := Finset.card_image_le
          _ ≤ (V.filter fun u ↦ u ≠ v ∧ adj v u).card := Finset.card_le_card hnbrs_sub
          _ ≤ K := hdeg v hvV
          _ < K + 1 := Nat.lt_succ_self K
          _ = (Finset.univ : Finset (Fin (K + 1))).card := (Finset.card_fin _).symm
      obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨Function.update col v c₀, fun u hu w hw huw heq_col hadj ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huW
      · rcases Finset.mem_insert.mp hw with rfl | hwW
        · exact huw rfl
        · have hne : w ≠ u := huw.symm
          simp only [Function.update_self, Function.update_of_ne hne] at heq_col
          exact hc₀ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwW, hadj⟩, heq_col.symm⟩)
      · rcases Finset.mem_insert.mp hw with rfl | hwW
        · have hne : u ≠ w := huw
          simp only [Function.update_self, Function.update_of_ne hne] at heq_col
          exact hc₀ (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huW, hadj_symm u w hadj⟩, heq_col⟩)
        · have hne1 : u ≠ v := fun h ↦ hv (h ▸ huW)
          have hne2 : w ≠ v := fun h ↦ hv (h ▸ hwW)
          simp only [Function.update_of_ne hne1, Function.update_of_ne hne2] at heq_col
          exact hcol u huW w hwW huw heq_col hadj
  exact hgen V Subset.rfl

private lemma finset_card_commonZeros_fin2_le {d : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf_ne : f ≠ 0) (hf_deg : f.totalDegree ≤ d)
    (T : Finset (Fin 2 → ℂ)) (hTf : ∀ y ∈ T, eval y f = 0)
    (hf_bad : ∀ q : MvPolynomial (Fin 2) ℂ, Irreducible q → q ∣ f →
      (∃ y ∈ T, eval y q = 0) →
      ∃ g : MvPolynomial (Fin 2) ℂ, g.totalDegree ≤ d ∧ ¬ (q ∣ g) ∧
        ∀ y ∈ T, eval y g = 0) :
    T.card ≤ d ^ 2 := by
  classical
  obtain ⟨w, hw_prime, u, hwu⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf_ne
  have hw_nz : ∀ q ∈ w, q ≠ 0 := fun q hq ↦ (hw_prime q hq).ne_zero
  have hw_sum_deg : (w.map MvPolynomial.totalDegree).sum ≤ f.totalDegree := by
    rw [← totalDegree_multiset_prod_fin2 hw_nz]
    have hdeg_f : f.totalDegree = w.prod.totalDegree +
        (u : MvPolynomial (Fin 2) ℂ).totalDegree := by
      rw [← hwu, MvPolynomial.totalDegree_mul_of_isDomain
        (Multiset.prod_ne_zero fun h0 ↦ hw_nz 0 h0 rfl) u.ne_zero]
    omega
  have hT_cover : T ⊆ w.toFinset.biUnion (fun q ↦ T.filter fun y ↦ eval y q = 0) := by
    intro y hyT
    have hyf := hTf y hyT
    rw [← hwu, map_mul] at hyf
    have hu_ne : eval y (u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (eval y : MvPolynomial (Fin 2) ℂ →+* ℂ)).ne_zero
    have hprod0 : (w.map (eval y)).prod = 0 := by
      simpa [map_multiset_prod] using (mul_eq_zero.mp hyf).resolve_right hu_ne
    obtain ⟨q, hqw, hqy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    exact Finset.mem_biUnion.mpr ⟨q, Multiset.mem_toFinset.mpr hqw, Finset.mem_filter.mpr ⟨hyT,
      hqy⟩⟩
  have hTq (q : MvPolynomial (Fin 2) ℂ) (hq : q ∈ w.toFinset) :
      (T.filter fun y ↦ eval y q = 0).card ≤ q.totalDegree * d := by
    by_cases hne : ∃ y ∈ T, eval y q = 0
    · have hqw := Multiset.mem_toFinset.mp hq
      have hq_irr := (hw_prime q hqw).irreducible
      have hq_dvd : q ∣ f := (Multiset.dvd_prod hqw).trans ⟨(u : MvPolynomial (Fin 2) ℂ), hwu.symm⟩
      obtain ⟨g, hg_deg, hndvd, hTg⟩ := hf_bad q hq_irr hq_dvd hne
      have hrel : _root_.IsRelPrime q g := hq_irr.dvd_or_isRelPrime.resolve_left hndvd
      have _ : Finite {y : Fin 2 → ℂ // MvPolynomial.aeval y q = 0 ∧ MvPolynomial.aeval y g = 0} :=
        (MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hrel).to_subtype
      let Tq := T.filter fun y ↦ eval y q = 0
      have hTq_le : Tq.card ≤
          Nat.card {y : Fin 2 → ℂ // MvPolynomial.aeval y q = 0 ∧ MvPolynomial.aeval y g = 0} := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
          Nat.card_le_card_of_injective (fun y : Tq ↦
            (⟨y.1, by
              have hy := Finset.mem_filter.mp y.2
              simpa [MvPolynomial.coe_aeval_eq_eval] using ⟨hy.2, hTg y.1 hy.1⟩⟩ :
              {y : Fin 2 → ℂ // MvPolynomial.aeval y q = 0 ∧ MvPolynomial.aeval y g = 0}))
            (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      exact hTq_le.trans
        ((MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℂ hrel).trans
          (Nat.mul_le_mul_left _ hg_deg))
    · push Not at hne
      have hempty : T.filter (fun y ↦ eval y q = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun y hy ↦ hne y hy
      simp [hempty]
  have hsum_dedup : ∑ q ∈ w.toFinset, q.totalDegree ≤ (w.map MvPolynomial.totalDegree).sum := by
    obtain ⟨u_d, hu_d⟩ := le_iff_exists_add.mp (Multiset.dedup_le w)
    change (w.dedup.map MvPolynomial.totalDegree).sum ≤ (w.map MvPolynomial.totalDegree).sum
    conv_rhs => rw [hu_d, Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_right _ _
  calc T.card ≤ (w.toFinset.biUnion (fun q ↦ T.filter fun y ↦ eval y q = 0)).card :=
        Finset.card_le_card hT_cover
    _ ≤ ∑ q ∈ w.toFinset, (T.filter fun y ↦ eval y q = 0).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ w.toFinset, q.totalDegree * d := Finset.sum_le_sum hTq
    _ = (∑ q ∈ w.toFinset, q.totalDegree) * d := (Finset.sum_mul _ _ _).symm
    _ ≤ f.totalDegree * d := Nat.mul_le_mul_right d (hsum_dedup.trans hw_sum_deg)
    _ ≤ d * d := Nat.mul_le_mul_right d hf_deg
    _ = d ^ 2 := by ring

private lemma head_multiplicity_le_sq {d : ℕ} {FC : MvPolynomial (Fin 4) ℂ}
    (hFC_deg : FC.totalDegree ≤ d) {U : MvPolynomial (Fin 2) ℂ} (hU_ne : U ≠ 0)
    (hprod : ∀ h g : MvPolynomial (Fin 2) ℂ, Irreducible h → Irreducible g →
      (∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 → eval ![a, b, c, d] FC = 0) →
      h ∣ U)
    {g : MvPolynomial (Fin 2) ℂ} (hg : Irreducible g) (hg_deg : g.totalDegree ≤ d)
    (T : Finset (Fin 2 → ℂ)) (hTU : ∀ y ∈ T, eval y U ≠ 0)
    (hTg : ∀ y ∈ T, g ∣ specHead (y 0) (y 1) FC) :
    T.card ≤ d ^ 2 := by
  classical
  obtain ⟨Pts, hPts_sub, hPts_card⟩ :=
    (infinite_zeroLocus_fin2_of_irreducible hg).exists_subset_card_eq (d ^ 2 + 1)
  have hT_pts : ∀ y ∈ T, ∀ p ∈ Pts, eval ![y 0, y 1, p 0, p 1] FC = 0 := by
    intro y hy p hp
    rw [← eval_specHead]
    obtain ⟨q, hq⟩ := hTg y hy
    have hp0 : eval p g = 0 := hPts_sub hp
    rw [vec2_eta p, hq, map_mul, hp0, zero_mul]
  have hex_u0 : ∃ u₀ : Fin 2 → ℂ, eval u₀ U ≠ 0 := by
    by_contra! hall; exact hU_ne (MvPolynomial.funext fun x ↦ by simp [hall x])
  obtain ⟨u₀, hu₀⟩ := hex_u0
  let h₀ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.C (u₀ 0)
  have hh₀_irr : Irreducible h₀ := by
    let e := MvPolynomial.finSuccEquiv' ℂ (0 : Fin 2)
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    have he : e.toMulEquiv h₀ = Polynomial.X - Polynomial.C (MvPolynomial.C (u₀ 0)) := by
      simp [e, h₀]
    rw [he]
    exact Polynomial.irreducible_X_sub_C _
  have hndvd_h₀U : ¬ (h₀ ∣ U) := by
    rintro ⟨q, hq⟩
    have hev := congrArg (eval u₀) hq
    dsimp only [h₀] at hev
    rw [map_mul, map_sub, eval_X, eval_C, sub_self, zero_mul] at hev
    exact hu₀ hev
  have hex_not_van : ∃ a₁ b₁ c₁ d₁ : ℂ,
      eval ![a₁, b₁] h₀ = 0 ∧ eval ![c₁, d₁] g = 0 ∧ eval ![a₁, b₁, c₁, d₁] FC ≠ 0 := by
    by_contra! hall
    exact hndvd_h₀U (hprod h₀ g hh₀_irr hg hall)
  obtain ⟨a₁, b₁, c₁, d₁, -, hcd₁, hFC_ne1⟩ := hex_not_van
  have hndvd_g_spec1 : ¬ (g ∣ specHead a₁ b₁ FC) := fun hdvd ↦ hFC_ne1 (by
    rw [← eval_specHead]; obtain ⟨q, hq⟩ := hdvd; rw [hq, map_mul, hcd₁, zero_mul])
  have hex_p0 : ∃ p₀ ∈ Pts, specTail (p₀ 0) (p₀ 1) FC ≠ 0 := by
    by_contra! hall
    have hrel := hg.dvd_or_isRelPrime.resolve_left hndvd_g_spec1
    have hfin := MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hrel
    have _ : Finite {p : Fin 2 → ℂ // MvPolynomial.aeval p g = 0 ∧
        MvPolynomial.aeval p (specHead a₁ b₁ FC) = 0} := hfin.to_subtype
    have hle : Pts.card ≤ Nat.card {p : Fin 2 → ℂ // MvPolynomial.aeval p g = 0 ∧
        MvPolynomial.aeval p (specHead a₁ b₁ FC) = 0} := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
        Nat.card_le_card_of_injective (fun p : Pts ↦
          (⟨p.1, by
            have hp2 : eval p.1 (specHead a₁ b₁ FC) = 0 := by
              rw [← vec2_eta p.1, eval_specHead, ← eval_specTail, hall p.1 p.2, map_zero]
            simpa [MvPolynomial.coe_aeval_eq_eval] using ⟨hPts_sub p.2, hp2⟩⟩ :
            {p : Fin 2 → ℂ // MvPolynomial.aeval p g = 0 ∧
              MvPolynomial.aeval p (specHead a₁ b₁ FC) = 0}))
          (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have hcard_le := hle.trans (MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℂ hrel)
    have hspec_deg : (specHead a₁ b₁ FC).totalDegree ≤ d :=
      (totalDegree_specHead_le a₁ b₁ FC).trans hFC_deg
    have hmul_le : g.totalDegree * (specHead a₁ b₁ FC).totalDegree ≤ d ^ 2 := by nlinarith
    omega
  obtain ⟨p₀, hp₀, hf₀_ne⟩ := hex_p0
  refine finset_card_commonZeros_fin2_le hf₀_ne ((totalDegree_specTail_le _ _ _).trans hFC_deg) T
    (fun y hy ↦ by rw [← vec2_eta y, eval_specTail]; exact hT_pts y hy p₀ hp₀)
    (fun q hq_irr _ ⟨y₀, hy₀T, hy₀q⟩ ↦ ?_)
  have hndvd_qU : ¬ (q ∣ U) := by
    rintro ⟨r, hr⟩
    have hev := congrArg (eval y₀) hr
    rw [map_mul, hy₀q, zero_mul] at hev
    exact hTU y₀ hy₀T hev
  have hex_p1 : ∃ p₁ ∈ Pts, ¬ (q ∣ specTail (p₁ 0) (p₁ 1) FC) := by
    by_contra! hall
    refine hndvd_qU (hprod q g hq_irr hg fun a b c' d' hab hcd ↦ ?_)
    have hspec_van : ∀ p ∈ Pts, eval p (specHead a b FC) = 0 := fun p hp ↦ by
      rw [← vec2_eta p, eval_specHead, ← eval_specTail]
      obtain ⟨r, hr⟩ := hall p hp
      rw [hr, map_mul, hab, zero_mul]
    have hgdvd : g ∣ specHead a b FC := by
      refine hg.dvd_or_isRelPrime.resolve_right fun hrel ↦ ?_
      have hfin := MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hrel
      have _ : Finite {p : Fin 2 → ℂ // MvPolynomial.aeval p g = 0 ∧
          MvPolynomial.aeval p (specHead a b FC) = 0} := hfin.to_subtype
      have hle : Pts.card ≤ Nat.card {p : Fin 2 → ℂ // MvPolynomial.aeval p g = 0 ∧
          MvPolynomial.aeval p (specHead a b FC) = 0} := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
          Nat.card_le_card_of_injective (fun p : Pts ↦
            (⟨p.1, by
              simpa [MvPolynomial.coe_aeval_eq_eval] using ⟨hPts_sub p.2, hspec_van p.1 p.2⟩⟩ :
              {p : Fin 2 → ℂ // MvPolynomial.aeval p g = 0 ∧
                MvPolynomial.aeval p (specHead a b FC) = 0}))
            (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      have hcard_le := hle.trans (MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℂ hrel)
      have hspec_deg : (specHead a b FC).totalDegree ≤ d :=
        (totalDegree_specHead_le a b FC).trans hFC_deg
      have hmul_le : g.totalDegree * (specHead a b FC).totalDegree ≤ d ^ 2 := by nlinarith
      omega
    obtain ⟨r, hr⟩ := hgdvd
    rw [← eval_specHead, hr, map_mul, hcd, zero_mul]
  obtain ⟨p₁, hp₁, hndvd_p₁⟩ := hex_p1
  exact ⟨specTail (p₁ 0) (p₁ 1) FC, (totalDegree_specTail_le _ _ _).trans hFC_deg, hndvd_p₁,
    fun y hy ↦ by rw [← vec2_eta y, eval_specTail]; exact hT_pts y hy p₁ hp₁⟩

private lemma tail_multiplicity_le_sq {d : ℕ} {FC : MvPolynomial (Fin 4) ℂ}
    (hFC_deg : FC.totalDegree ≤ d) {V : MvPolynomial (Fin 2) ℂ} (hV_ne : V ≠ 0)
    (hprod : ∀ h g : MvPolynomial (Fin 2) ℂ, Irreducible h → Irreducible g →
      (∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 → eval ![a, b, c, d] FC = 0) →
      g ∣ V)
    {h : MvPolynomial (Fin 2) ℂ} (hh : Irreducible h) (hh_deg : h.totalDegree ≤ d)
    (T : Finset (Fin 2 → ℂ)) (hTV : ∀ z ∈ T, eval z V ≠ 0)
    (hTh : ∀ z ∈ T, h ∣ specTail (z 0) (z 1) FC) :
    T.card ≤ d ^ 2 := by
  let swapPerm : Equiv.Perm (Fin 4) :=
    { toFun := ![2, 3, 0, 1]
      invFun := ![2, 3, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let FC' := MvPolynomial.rename swapPerm FC
  have hFC'_deg : FC'.totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le _ _).trans hFC_deg
  have hspec_eq (a b : ℂ) : specHead a b FC' = specTail a b FC := by
    have hcomp : (MvPolynomial.aeval ![C a, C b, X 0, X 1] :
          MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ).comp
          (MvPolynomial.rename swapPerm) =
        MvPolynomial.aeval ![X 0, X 1, C a, C b] :=
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [swapPerm]
    exact AlgHom.congr_fun hcomp FC
  have heval_eq (a b c d : ℂ) : eval ![a, b, c, d] FC' = eval ![c, d, a, b] FC := by
    rw [← eval_specHead, hspec_eq, eval_specTail]
  refine head_multiplicity_le_sq hFC'_deg hV_ne
    (fun g' h' hg' hh' hsub' ↦ hprod h' g' hh' hg' fun a b c d hab hcd ↦ ?_) hh hh_deg T hTV
    (fun z hz ↦ ?_)
  · rw [← heval_eq c d a b]; exact hsub' c d a b hcd hab
  · rw [hspec_eq]; exact hTh z hz

private lemma card_specHead_eq_zero_le_sq {d : ℕ} {FC : MvPolynomial (Fin 4) ℂ}
    (hFC_deg : FC.totalDegree ≤ d) {V : MvPolynomial (Fin 2) ℂ} (hV_ne : V ≠ 0)
    (hV_spec : ∀ c d : ℂ, eval ![c, d] V ≠ 0 → specTail c d FC ≠ 0)
    (hprod : ∀ h g : MvPolynomial (Fin 2) ℂ, Irreducible h → Irreducible g →
      (∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 → eval ![a, b, c, d] FC = 0) →
      g ∣ V)
    (T : Finset (Fin 2 → ℂ)) (hT0 : ∀ y ∈ T, specHead (y 0) (y 1) FC = 0) :
    T.card ≤ d ^ 2 := by
  have hex_v0 : ∃ v₀ : Fin 2 → ℂ, eval v₀ V ≠ 0 := by
    by_contra! hall; exact hV_ne (MvPolynomial.funext fun x ↦ by simp [hall x])
  obtain ⟨v₀, hv₀⟩ := hex_v0
  have hv₀' : eval ![v₀ 0, v₀ 1] V ≠ 0 := by rwa [vec2_eta v₀]
  have hf₀_ne : specTail (v₀ 0) (v₀ 1) FC ≠ 0 := hV_spec (v₀ 0) (v₀ 1) hv₀'
  refine finset_card_commonZeros_fin2_le hf₀_ne ((totalDegree_specTail_le _ _ _).trans hFC_deg) T
    (fun y hy ↦ by rw [← vec2_eta y, eval_specTail, ← eval_specHead, hT0 y hy, map_zero])
    (fun q hq_irr _ _ ↦ ?_)
  let g₀ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.C (v₀ 0)
  have hg₀_irr : Irreducible g₀ := by
    let e := MvPolynomial.finSuccEquiv' ℂ (0 : Fin 2)
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    have he : e.toMulEquiv g₀ = Polynomial.X - Polynomial.C (MvPolynomial.C (v₀ 0)) := by
      simp [e, g₀]
    rw [he]
    exact Polynomial.irreducible_X_sub_C _
  have hndvd_g₀V : ¬ (g₀ ∣ V) := by
    rintro ⟨r, hr⟩
    have hev := congrArg (eval v₀) hr
    dsimp only [g₀] at hev
    rw [map_mul, map_sub, eval_X, eval_C, sub_self, zero_mul] at hev
    exact hv₀ hev
  have hex_not_van : ∃ a₁ b₁ c₁ d₁ : ℂ,
      eval ![a₁, b₁] q = 0 ∧ eval ![c₁, d₁] g₀ = 0 ∧ eval ![a₁, b₁, c₁, d₁] FC ≠ 0 := by
    by_contra! hall
    exact hndvd_g₀V (hprod q g₀ hq_irr hg₀_irr hall)
  obtain ⟨a₁, b₁, c₁, d₁, ha₁b₁, -, hFC_ne1⟩ := hex_not_van
  have hndvd_q_spec : ¬ (q ∣ specTail c₁ d₁ FC) := by
    rintro ⟨r, hr⟩
    have hev := congrArg (eval ![a₁, b₁]) hr
    rw [eval_specTail, map_mul, ha₁b₁, zero_mul] at hev
    exact hFC_ne1 hev
  exact ⟨specTail c₁ d₁ FC, (totalDegree_specTail_le _ _ _).trans hFC_deg, hndvd_q_spec,
    fun y hy ↦ by rw [← vec2_eta y, eval_specTail, ← eval_specHead, hT0 y hy, map_zero]⟩

private lemma card_specTail_eq_zero_le_sq {d : ℕ} {FC : MvPolynomial (Fin 4) ℂ}
    (hFC_deg : FC.totalDegree ≤ d) {U : MvPolynomial (Fin 2) ℂ} (hU_ne : U ≠ 0)
    (hU_spec : ∀ a b : ℂ, eval ![a, b] U ≠ 0 → specHead a b FC ≠ 0)
    (hprod : ∀ h g : MvPolynomial (Fin 2) ℂ, Irreducible h → Irreducible g →
      (∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 → eval ![a, b, c, d] FC = 0) →
      h ∣ U)
    (T : Finset (Fin 2 → ℂ)) (hT0 : ∀ z ∈ T, specTail (z 0) (z 1) FC = 0) :
    T.card ≤ d ^ 2 := by
  let swapPerm : Equiv.Perm (Fin 4) :=
    { toFun := ![2, 3, 0, 1]
      invFun := ![2, 3, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let FC' := MvPolynomial.rename swapPerm FC
  have hFC'_deg : FC'.totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le _ _).trans hFC_deg
  have hspec_eq_head (a b : ℂ) : specHead a b FC' = specTail a b FC := by
    have hcomp : (MvPolynomial.aeval ![C a, C b, X 0, X 1] :
          MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ).comp
          (MvPolynomial.rename swapPerm) =
        MvPolynomial.aeval ![X 0, X 1, C a, C b] :=
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [swapPerm]
    exact AlgHom.congr_fun hcomp FC
  have hspec_eq_tail (a b : ℂ) : specTail a b FC' = specHead a b FC := by
    have hcomp : (MvPolynomial.aeval ![X 0, X 1, C a, C b] :
          MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ).comp
          (MvPolynomial.rename swapPerm) =
        MvPolynomial.aeval ![C a, C b, X 0, X 1] :=
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [swapPerm]
    exact AlgHom.congr_fun hcomp FC
  have heval_eq (a b c d : ℂ) : eval ![a, b, c, d] FC' = eval ![c, d, a, b] FC := by
    rw [← eval_specHead, hspec_eq_head a b, eval_specTail]
  refine card_specHead_eq_zero_le_sq hFC'_deg hU_ne
    (fun a b hab ↦ by rw [hspec_eq_tail]; exact hU_spec a b hab)
    (fun g' h' hg' hh' hsub' ↦ hprod h' g' hh' hg' fun a b c d hab hcd ↦ ?_)
    T (fun z hz ↦ by rw [hspec_eq_head]; exact hT0 z hz)
  rw [← heval_eq c d a b]; exact hsub' c d a b hcd hab

private lemma card_grid_bad_poly_le {d n : ℕ} {FC : MvPolynomial (Fin 4) ℂ}
    (hFC_deg : FC.totalDegree ≤ d) {U V : MvPolynomial (Fin 2) ℂ} (hU_ne : U ≠ 0) (hV_ne : V ≠ 0)
    (hU_deg : U.totalDegree ≤ 12 * d ^ 2 + d) (hV_deg : V.totalDegree ≤ 12 * d ^ 2 + d)
    (hU_spec : ∀ a b : ℂ, eval ![a, b] U ≠ 0 → specHead a b FC ≠ 0)
    (hV_spec : ∀ c d : ℂ, eval ![c, d] V ≠ 0 → specTail c d FC ≠ 0)
    (hprod : ∀ h g : MvPolynomial (Fin 2) ℂ, Irreducible h → Irreducible g →
      (∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 → eval ![a, b, c, d] FC = 0) →
      h ∣ U ∧ g ∣ V)
    (S₀₁ S₂₃ : Finset (Fin 2 → ℂ))
    (hS₀₁ : ∃ A B : Finset ℂ, A.card ≤ n ∧ B.card ≤ n ∧
      S₀₁ ⊆ (A ×ˢ B).image fun ab ↦ ![ab.fst, ab.snd])
    (hS₂₃ : ∃ C D : Finset ℂ, C.card ≤ n ∧ D.card ≤ n ∧
      S₂₃ ⊆ (C ×ˢ D).image fun cd ↦ ![cd.fst, cd.snd])
    (Gbad : Finset ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (hGbad_sub : Gbad ⊆ S₀₁ ×ˢ S₂₃)
    (hGbad_eval : ∀ ap ∈ Gbad, eval ![ap.fst 0, ap.fst 1, ap.snd 0, ap.snd 1] FC = 0)
    (hGbad_uv : ∀ ap ∈ Gbad, eval ap.fst U = 0 ∨ eval ap.snd V = 0) :
    Gbad.card ≤ (24 * d ^ 3 + 4 * d ^ 2) * n ^ 2 := by
  classical
  let G_U := Gbad.filter fun ap ↦ eval ap.1 U = 0
  let G_V := Gbad.filter fun ap ↦ eval ap.2 V = 0
  have hcov : Gbad ⊆ G_U ∪ G_V := fun ap hap ↦ by
    rcases hGbad_uv ap hap with hu | hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hap, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hap, hv⟩)
  have hS₀₁_card : S₀₁.card ≤ n ^ 2 := by
    obtain ⟨A, B, hA, hB, hsub⟩ := hS₀₁
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_product]; nlinarith))
  have hS₂₃_card : S₂₃.card ≤ n ^ 2 := by
    obtain ⟨C, D, hC, hD, hsub⟩ := hS₂₃
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_product]; nlinarith))
  have hGU_le : G_U.card ≤ (12 * d ^ 3 + 2 * d ^ 2) * n ^ 2 := by
    obtain ⟨A, B, hA, hB, hsub₀₁⟩ := hS₀₁
    obtain ⟨C, D, hC, hD, hsub₂₃⟩ := hS₂₃
    let A_U := (G_U.image Prod.fst).filter fun a ↦ specHead (a 0) (a 1) FC = 0
    let A_nz := (G_U.image Prod.fst).filter fun a ↦ specHead (a 0) (a 1) FC ≠ 0
    have hAU_le : A_U.card ≤ d ^ 2 := card_specHead_eq_zero_le_sq hFC_deg hV_ne hV_spec
      (fun h g hh hg hs ↦ (hprod h g hh hg hs).2) A_U fun y hy ↦ (Finset.mem_filter.mp hy).2
    have hAnz_pi : A_nz ⊆ Fintype.piFinset ![A, B] := fun a ha ↦ by
      obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
      have haS : ap.1 ∈ S₀₁ := (Finset.mem_product.mp (hGbad_sub (Finset.mem_filter.mp hap).1)).1
      obtain ⟨⟨x, y⟩, hxy, hxy_eq⟩ := Finset.mem_image.mp (hsub₀₁ haS)
      have h0 : ap.1 0 = x := (congrFun hxy_eq 0).symm
      have h1 : ap.1 1 = y := (congrFun hxy_eq 1).symm
      rw [Fintype.mem_piFinset]; intro i; fin_cases i
      · simpa [h0] using (Finset.mem_product.mp hxy).1
      · simpa [h1] using (Finset.mem_product.mp hxy).2
    have hAnz_sz : A_nz.card ≤ (12 * d ^ 2 + d) * n := by
      have hsz := card_piFinset_eval_eq_zero_le hU_ne (by decide : 1 ≤ 2) n ![A, B]
        (fun i ↦ by fin_cases i <;> assumption) A_nz hAnz_pi fun a ha ↦ by
          obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
          exact (Finset.mem_filter.mp hap).2
      exact hsz.trans (by simpa using Nat.mul_le_mul_right n hU_deg)
    have hfib_AU : (G_U.filter fun ap ↦ ap.1 ∈ A_U).card ≤ d ^ 2 * n ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (s := G_U.filter fun ap ↦ ap.1 ∈ A_U)
        (f := Prod.fst) (t := A_U) (fun ap hap ↦ (Finset.mem_filter.mp hap).2)]
      calc ∑ a ∈ A_U, ((G_U.filter fun ap ↦ ap.1 ∈ A_U).filter fun ap ↦ ap.1 = a).card
          ≤ ∑ _a ∈ A_U, n ^ 2 := Finset.sum_le_sum fun a _ ↦ by
              have himg : ((G_U.filter fun ap ↦ ap.1 ∈ A_U).filter fun ap ↦ ap.1 = a).image
                  Prod.snd ⊆ S₂₃ := fun p hp ↦ by
                obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp hp
                exact (Finset.mem_product.mp (hGbad_sub
                  (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hap).1).1).1)).2
              rw [← Finset.card_image_of_injOn
                (s := (G_U.filter fun ap ↦ ap.1 ∈ A_U).filter fun ap ↦ ap.1 = a)
                (f := Prod.snd) fun p₁ hp₁ p₂ hp₂ hsnd ↦
                  Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                    (Finset.mem_filter.mp hp₂).2.symm) hsnd]
              exact (Finset.card_le_card himg).trans hS₂₃_card
        _ = A_U.card * n ^ 2 := by simp
        _ ≤ d ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ hAU_le
    have hfib_Anz : (G_U.filter fun ap ↦ ap.1 ∈ A_nz).card ≤ (12 * d ^ 3 + d ^ 2) * n ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (s := G_U.filter fun ap ↦ ap.1 ∈ A_nz)
        (f := Prod.fst) (t := A_nz) (fun ap hap ↦ (Finset.mem_filter.mp hap).2)]
      have hfib_each (a : Fin 2 → ℂ) (ha : a ∈ A_nz) :
          ((G_U.filter fun ap ↦ ap.1 ∈ A_nz).filter fun ap ↦ ap.1 = a).card ≤ d * n := by
        let Pa := ((G_U.filter fun ap ↦ ap.1 ∈ A_nz).filter fun ap ↦ ap.1 = a).image Prod.snd
        have hPa_pi : Pa ⊆ Fintype.piFinset ![C, D] := fun p hp ↦ by
          obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp hp
          have hap' := (Finset.mem_filter.mp (Finset.mem_filter.mp hap).1).1
          have hpS := (Finset.mem_product.mp (hGbad_sub (Finset.mem_filter.mp hap').1)).2
          obtain ⟨⟨u, v⟩, huv, huv_eq⟩ := Finset.mem_image.mp (hsub₂₃ hpS)
          have h0 : ap.2 0 = u := (congrFun huv_eq 0).symm
          have h1 : ap.2 1 = v := (congrFun huv_eq 1).symm
          rw [Fintype.mem_piFinset]; intro i; fin_cases i
          · simpa [h0] using (Finset.mem_product.mp huv).1
          · simpa [h1] using (Finset.mem_product.mp huv).2
        have hPa_sz := card_piFinset_eval_eq_zero_le (Finset.mem_filter.mp ha).2
          (by decide : 1 ≤ 2) n ![C, D] (fun i ↦ by fin_cases i <;> assumption) Pa hPa_pi
          fun p hp ↦ by
            obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp hp
            have h1 := Finset.mem_filter.mp hap
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).1
            rw [← vec2_eta ap.2, eval_specHead, ← h1.2]
            exact hGbad_eval ap h2
        rw [← Finset.card_image_of_injOn
          (s := (G_U.filter fun ap ↦ ap.1 ∈ A_nz).filter fun ap ↦ ap.1 = a)
          (f := Prod.snd) fun p₁ hp₁ p₂ hp₂ hsnd ↦
            Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
              (Finset.mem_filter.mp hp₂).2.symm) hsnd]
        exact hPa_sz.trans (by
          simpa using Nat.mul_le_mul_right n
            ((totalDegree_specHead_le (a 0) (a 1) FC).trans hFC_deg))
      calc ∑ a ∈ A_nz, ((G_U.filter fun ap ↦ ap.1 ∈ A_nz).filter fun ap ↦ ap.1 = a).card
          ≤ ∑ _a ∈ A_nz, (d * n) := Finset.sum_le_sum hfib_each
        _ = A_nz.card * (d * n) := by simp
        _ ≤ ((12 * d ^ 2 + d) * n) * (d * n) := Nat.mul_le_mul_right _ hAnz_sz
        _ = (12 * d ^ 3 + d ^ 2) * n ^ 2 := by ring
    have hGU_cov : G_U ⊆ (G_U.filter fun ap ↦ ap.1 ∈ A_U) ∪ (G_U.filter fun ap ↦ ap.1 ∈ A_nz) := by
      intro ap hap
      by_cases h0 : specHead (ap.1 0) (ap.1 1) FC = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hap, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem Prod.fst hap, h0⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hap, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem Prod.fst hap, h0⟩⟩)
    calc G_U.card ≤ ((G_U.filter fun ap ↦ ap.1 ∈ A_U) ∪
            (G_U.filter fun ap ↦ ap.1 ∈ A_nz)).card := Finset.card_le_card hGU_cov
      _ ≤ (G_U.filter fun ap ↦ ap.1 ∈ A_U).card +
            (G_U.filter fun ap ↦ ap.1 ∈ A_nz).card := Finset.card_union_le _ _
      _ ≤ d ^ 2 * n ^ 2 + (12 * d ^ 3 + d ^ 2) * n ^ 2 := Nat.add_le_add hfib_AU hfib_Anz
      _ = (12 * d ^ 3 + 2 * d ^ 2) * n ^ 2 := by ring
  have hGV_le : G_V.card ≤ (12 * d ^ 3 + 2 * d ^ 2) * n ^ 2 := by
    obtain ⟨A, B, hA, hB, hsub₀₁⟩ := hS₀₁
    obtain ⟨C, D, hC, hD, hsub₂₃⟩ := hS₂₃
    let C_V := (G_V.image Prod.snd).filter fun p ↦ specTail (p 0) (p 1) FC = 0
    let C_nz := (G_V.image Prod.snd).filter fun p ↦ specTail (p 0) (p 1) FC ≠ 0
    have hCV_le : C_V.card ≤ d ^ 2 := card_specTail_eq_zero_le_sq hFC_deg hU_ne hU_spec
      (fun h g hh hg hs ↦ (hprod h g hh hg hs).1) C_V fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hCnz_pi : C_nz ⊆ Fintype.piFinset ![C, D] := fun p hp ↦ by
      obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
      have hpS : ap.2 ∈ S₂₃ := (Finset.mem_product.mp (hGbad_sub (Finset.mem_filter.mp hap).1)).2
      obtain ⟨⟨x, y⟩, hxy, hxy_eq⟩ := Finset.mem_image.mp (hsub₂₃ hpS)
      have h0 : ap.2 0 = x := (congrFun hxy_eq 0).symm
      have h1 : ap.2 1 = y := (congrFun hxy_eq 1).symm
      rw [Fintype.mem_piFinset]; intro i; fin_cases i
      · simpa [h0] using (Finset.mem_product.mp hxy).1
      · simpa [h1] using (Finset.mem_product.mp hxy).2
    have hCnz_sz : C_nz.card ≤ (12 * d ^ 2 + d) * n := by
      have hsz := card_piFinset_eval_eq_zero_le hV_ne (by decide : 1 ≤ 2) n ![C, D]
        (fun i ↦ by fin_cases i <;> assumption) C_nz hCnz_pi fun p hp ↦ by
          obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
          exact (Finset.mem_filter.mp hap).2
      exact hsz.trans (by simpa using Nat.mul_le_mul_right n hV_deg)
    have hfib_CV : (G_V.filter fun ap ↦ ap.2 ∈ C_V).card ≤ d ^ 2 * n ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (s := G_V.filter fun ap ↦ ap.2 ∈ C_V)
        (f := Prod.snd) (t := C_V) (fun ap hap ↦ (Finset.mem_filter.mp hap).2)]
      calc ∑ p ∈ C_V, ((G_V.filter fun ap ↦ ap.2 ∈ C_V).filter fun ap ↦ ap.2 = p).card
          ≤ ∑ _p ∈ C_V, n ^ 2 := Finset.sum_le_sum fun p _ ↦ by
              have himg : ((G_V.filter fun ap ↦ ap.2 ∈ C_V).filter fun ap ↦ ap.2 = p).image
                  Prod.fst ⊆ S₀₁ := fun a ha ↦ by
                obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp ha
                exact (Finset.mem_product.mp (hGbad_sub
                  (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hap).1).1).1)).1
              rw [← Finset.card_image_of_injOn
                (s := (G_V.filter fun ap ↦ ap.2 ∈ C_V).filter fun ap ↦ ap.2 = p)
                (f := Prod.fst) fun p₁ hp₁ p₂ hp₂ hfst ↦
                  Prod.ext hfst ((Finset.mem_filter.mp hp₁).2.trans
                    (Finset.mem_filter.mp hp₂).2.symm)]
              exact (Finset.card_le_card himg).trans hS₀₁_card
        _ = C_V.card * n ^ 2 := by simp
        _ ≤ d ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ hCV_le
    have hfib_Cnz : (G_V.filter fun ap ↦ ap.2 ∈ C_nz).card ≤ (12 * d ^ 3 + d ^ 2) * n ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (s := G_V.filter fun ap ↦ ap.2 ∈ C_nz)
        (f := Prod.snd) (t := C_nz) (fun ap hap ↦ (Finset.mem_filter.mp hap).2)]
      have hfib_each (p : Fin 2 → ℂ) (hp : p ∈ C_nz) :
          ((G_V.filter fun ap ↦ ap.2 ∈ C_nz).filter fun ap ↦ ap.2 = p).card ≤ d * n := by
        let Ap := ((G_V.filter fun ap ↦ ap.2 ∈ C_nz).filter fun ap ↦ ap.2 = p).image Prod.fst
        have hAp_pi : Ap ⊆ Fintype.piFinset ![A, B] := fun a ha ↦ by
          obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp ha
          have hap' := (Finset.mem_filter.mp (Finset.mem_filter.mp hap).1).1
          have haS := (Finset.mem_product.mp (hGbad_sub (Finset.mem_filter.mp hap').1)).1
          obtain ⟨⟨u, v⟩, huv, huv_eq⟩ := Finset.mem_image.mp (hsub₀₁ haS)
          have h0 : ap.1 0 = u := (congrFun huv_eq 0).symm
          have h1 : ap.1 1 = v := (congrFun huv_eq 1).symm
          rw [Fintype.mem_piFinset]; intro i; fin_cases i
          · simpa [h0] using (Finset.mem_product.mp huv).1
          · simpa [h1] using (Finset.mem_product.mp huv).2
        have hAp_sz := card_piFinset_eval_eq_zero_le (Finset.mem_filter.mp hp).2
          (by decide : 1 ≤ 2) n ![A, B] (fun i ↦ by fin_cases i <;> assumption) Ap hAp_pi
          fun a ha ↦ by
            obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp ha
            have h1 := Finset.mem_filter.mp hap
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).1
            rw [← vec2_eta ap.1, eval_specTail, ← h1.2]
            exact hGbad_eval ap h2
        rw [← Finset.card_image_of_injOn
          (s := (G_V.filter fun ap ↦ ap.2 ∈ C_nz).filter fun ap ↦ ap.2 = p)
          (f := Prod.fst) fun p₁ hp₁ p₂ hp₂ hfst ↦
            Prod.ext hfst ((Finset.mem_filter.mp hp₁).2.trans
              (Finset.mem_filter.mp hp₂).2.symm)]
        exact hAp_sz.trans (by
          simpa using Nat.mul_le_mul_right n
            ((totalDegree_specTail_le (p 0) (p 1) FC).trans hFC_deg))
      calc ∑ p ∈ C_nz, ((G_V.filter fun ap ↦ ap.2 ∈ C_nz).filter fun ap ↦ ap.2 = p).card
          ≤ ∑ _p ∈ C_nz, (d * n) := Finset.sum_le_sum hfib_each
        _ = C_nz.card * (d * n) := by simp
        _ ≤ ((12 * d ^ 2 + d) * n) * (d * n) := Nat.mul_le_mul_right _ hCnz_sz
        _ = (12 * d ^ 3 + d ^ 2) * n ^ 2 := by ring
    have hGV_cov : G_V ⊆ (G_V.filter fun ap ↦ ap.2 ∈ C_V) ∪ (G_V.filter fun ap ↦ ap.2 ∈ C_nz) := by
      intro ap hap
      by_cases h0 : specTail (ap.2 0) (ap.2 1) FC = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hap, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem Prod.snd hap, h0⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hap, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem Prod.snd hap, h0⟩⟩)
    calc G_V.card ≤ ((G_V.filter fun ap ↦ ap.2 ∈ C_V) ∪
            (G_V.filter fun ap ↦ ap.2 ∈ C_nz)).card := Finset.card_le_card hGV_cov
      _ ≤ (G_V.filter fun ap ↦ ap.2 ∈ C_V).card +
            (G_V.filter fun ap ↦ ap.2 ∈ C_nz).card := Finset.card_union_le _ _
      _ ≤ d ^ 2 * n ^ 2 + (12 * d ^ 3 + d ^ 2) * n ^ 2 := Nat.add_le_add hfib_CV hfib_Cnz
      _ = (12 * d ^ 3 + 2 * d ^ 2) * n ^ 2 := by ring
  calc Gbad.card ≤ (G_U ∪ G_V).card := Finset.card_le_card hcov
    _ ≤ G_U.card + G_V.card := Finset.card_union_le _ _
    _ ≤ (12 * d ^ 3 + 2 * d ^ 2) * n ^ 2 + (12 * d ^ 3 + 2 * d ^ 2) * n ^ 2 :=
        Nat.add_le_add hGU_le hGV_le
    _ = (24 * d ^ 3 + 4 * d ^ 2) * n ^ 2 := by ring

private lemma card_grid_good_le {d n : ℕ} (hn : 1 ≤ n) {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hPS : ∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
      (∀ p ∈ P, ∀ i : Fin 2, (p i).im = 0) →
      (∀ C_γ ∈ 𝒞, PlanarIncidence.IsPlaneCurveDegLe ℂ d C_γ) →
      ¬ PlanarIncidence.HasCompleteBipartiteIncidences P 𝒞 2 (d ^ 3 + 1) →
      (PlanarIncidence.curveIncidences P 𝒞 : ℝ) ≤
        C₀ * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
          (P.card : ℝ) + (𝒞.card : ℝ)))
    {FC : MvPolynomial (Fin 4) ℂ} (hFC_deg : FC.totalDegree ≤ d)
    {U V : MvPolynomial (Fin 2) ℂ} (hU_ne : U ≠ 0) (hV_ne : V ≠ 0)
    (hU_spec : ∀ a b : ℂ, eval ![a, b] U ≠ 0 → specHead a b FC ≠ 0)
    (hV_spec : ∀ c d : ℂ, eval ![c, d] V ≠ 0 → specTail c d FC ≠ 0)
    (hprod : ∀ h g : MvPolynomial (Fin 2) ℂ, Irreducible h → Irreducible g →
      (∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 → eval ![a, b, c, d] FC = 0) →
      h ∣ U ∧ g ∣ V)
    (S₀₁' S₂₃' : Finset (Fin 2 → ℂ))
    (hS₀₁'_card : S₀₁'.card ≤ n ^ 2) (hS₂₃'_card : S₂₃'.card ≤ n ^ 2)
    (hS₀₁'_U : ∀ a ∈ S₀₁', eval a U ≠ 0) (hS₂₃'_V : ∀ p ∈ S₂₃', eval p V ≠ 0)
    (hS₂₃'_im : ∀ p ∈ S₂₃', ∀ i : Fin 2, (p i).im = 0)
    (Ggood : Finset ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (hGgood_sub : Ggood ⊆ S₀₁' ×ˢ S₂₃')
    (hGgood_eval : ∀ ap ∈ Ggood, eval ![ap.fst 0, ap.fst 1, ap.snd 0, ap.snd 1] FC = 0) :
    (Ggood.card : ℝ) ≤
      ((d : ℝ) ^ 3 + 1) * (d : ℝ) ^ 2 * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + 1 + (d : ℝ)) *
        (n : ℝ) ^ (8 / 3 : ℝ) := by
  classical
  have ha_spec (a : Fin 2 → ℂ) (ha : a ∈ S₀₁') : specHead (a 0) (a 1) FC ≠ 0 :=
    hU_spec (a 0) (a 1) (by rw [vec2_eta a]; exact hS₀₁'_U a ha)
  have hp_spec (p : Fin 2 → ℂ) (hp : p ∈ S₂₃') : specTail (p 0) (p 1) FC ≠ 0 :=
    hV_spec (p 0) (p 1) (by rw [vec2_eta p]; exact hS₂₃'_V p hp)
  let adj : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Prop := fun p₁ p₂ ↦
    ∃ h : MvPolynomial (Fin 2) ℂ, Irreducible h ∧
      h ∣ specTail (p₁ 0) (p₁ 1) FC ∧ h ∣ specTail (p₂ 0) (p₂ 1) FC
  have hadj_symm : ∀ u v, adj u v → adj v u := fun _ _ ⟨h, hirr, h1, h2⟩ ↦ ⟨h, hirr, h2, h1⟩
  have hadj_deg : ∀ p₁ ∈ S₂₃', (S₂₃'.filter fun p₂ ↦ p₂ ≠ p₁ ∧ adj p₁ p₂).card ≤ d ^ 3 := by
    intro p₁ hp₁
    let f₁ := specTail (p₁ 0) (p₁ 1) FC
    have hf₁_ne : f₁ ≠ 0 := hp_spec p₁ hp₁
    let nf := UniqueFactorizationMonoid.factors f₁
    have hnf_card : nf.toFinset.card ≤ d :=
      (card_factors_le_totalDegree_fin2 hf₁_ne).2.trans
        ((totalDegree_specTail_le _ _ _).trans hFC_deg)
    have hcov : S₂₃'.filter (fun p₂ ↦ p₂ ≠ p₁ ∧ adj p₁ p₂) ⊆ nf.toFinset.biUnion
        (fun h ↦ S₂₃'.filter fun p₂ ↦ h ∣ specTail (p₂ 0) (p₂ 1) FC) := by
      intro p₂ hp₂
      obtain ⟨hp₂S, -, h, hh_irr, hh1, hh2⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨h₀, hh₀_mem, hass⟩ := exists_mem_factors_dvd_of_irreducible_dvd hf₁_ne hh_irr hh1
      exact Finset.mem_biUnion.mpr ⟨h₀, Multiset.mem_toFinset.mpr hh₀_mem,
        Finset.mem_filter.mpr ⟨hp₂S, hass.symm.dvd.trans hh2⟩⟩
    have hfib (h₀ : MvPolynomial (Fin 2) ℂ) (hh₀ : h₀ ∈ nf.toFinset) :
        (S₂₃'.filter fun p₂ ↦ h₀ ∣ specTail (p₂ 0) (p₂ 1) FC).card ≤ d ^ 2 := by
      have hh₀_mem := Multiset.mem_toFinset.mp hh₀
      have hh₀_irr := UniqueFactorizationMonoid.irreducible_of_factor h₀ hh₀_mem
      have hh₀_deg : h₀.totalDegree ≤ d := by
        obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf₁_ne
        have hdvd := (Multiset.dvd_prod hh₀_mem).trans ⟨(u : MvPolynomial (Fin 2) ℂ), hu.symm⟩
        rcases hdvd with ⟨q, hq⟩
        have hdeg_le : h₀.totalDegree ≤ f₁.totalDegree := by
          rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hh₀_irr.ne_zero
            (right_ne_zero_of_mul (hq ▸ hf₁_ne))]
          exact Nat.le_add_right _ _
        exact hdeg_le.trans ((totalDegree_specTail_le _ _ _).trans hFC_deg)
      exact tail_multiplicity_le_sq hFC_deg hV_ne (fun h g hh hg hs ↦ (hprod h g hh hg hs).2)
        hh₀_irr hh₀_deg _ (fun z hz ↦ hS₂₃'_V z (Finset.mem_filter.mp hz).1)
        (fun z hz ↦ (Finset.mem_filter.mp hz).2)
    calc (S₂₃'.filter fun p₂ ↦ p₂ ≠ p₁ ∧ adj p₁ p₂).card
        ≤ (nf.toFinset.biUnion
            (fun h ↦ S₂₃'.filter fun p₂ ↦ h ∣ specTail (p₂ 0) (p₂ 1) FC)).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ h₀ ∈ nf.toFinset, (S₂₃'.filter fun p₂ ↦ h₀ ∣ specTail (p₂ 0) (p₂ 1) FC).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _h₀ ∈ nf.toFinset, d ^ 2 := Finset.sum_le_sum hfib
      _ = nf.toFinset.card * d ^ 2 := by simp
      _ ≤ d * d ^ 2 := Nat.mul_le_mul_right _ hnf_card
      _ = d ^ 3 := by ring
  obtain ⟨col, hcol⟩ := exists_coloring_of_deg_le S₂₃' adj hadj_symm (d ^ 3) hadj_deg
  let 𝒞 : Finset (Set (Fin 2 → ℂ)) := S₀₁'.biUnion fun a ↦
    (UniqueFactorizationMonoid.factors (specHead (a 0) (a 1) FC)).toFinset.image
      fun g ↦ MvPolynomial.zeroLocus ℂ (Ideal.span {g})
  have h𝒞_card : 𝒞.card ≤ d * n ^ 2 := by
    calc 𝒞.card ≤ ∑ a ∈ S₀₁',
          ((UniqueFactorizationMonoid.factors (specHead (a 0) (a 1) FC)).toFinset.image
            fun g ↦ MvPolynomial.zeroLocus ℂ (Ideal.span {g})).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ S₀₁', d := Finset.sum_le_sum fun a ha ↦ Finset.card_image_le.trans
            ((card_factors_le_totalDegree_fin2 (ha_spec a ha)).2.trans
              ((totalDegree_specHead_le _ _ _).trans hFC_deg))
      _ = S₀₁'.card * d := by simp
      _ ≤ n ^ 2 * d := Nat.mul_le_mul_right d hS₀₁'_card
      _ = d * n ^ 2 := by ring
  have h𝒞_curves : ∀ γ ∈ 𝒞, PlanarIncidence.IsPlaneCurveDegLe ℂ d γ := by
    intro γ hγ
    obtain ⟨a, ha, hγa⟩ := Finset.mem_biUnion.mp hγ
    obtain ⟨g, hg_mem, rfl⟩ := Finset.mem_image.mp hγa
    have hg_irr := UniqueFactorizationMonoid.irreducible_of_factor g
      (Multiset.mem_toFinset.mp hg_mem)
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (ha_spec a ha)
    have hdvd := (Multiset.dvd_prod (Multiset.mem_toFinset.mp hg_mem)).trans
      ⟨(u : MvPolynomial (Fin 2) ℂ), hu.symm⟩
    rcases hdvd with ⟨q, hq⟩
    have hg_deg : g.totalDegree ≤ d := by
      have h1 : g.totalDegree ≤ (specHead (a 0) (a 1) FC).totalDegree := by
        rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hg_irr.ne_zero
          (right_ne_zero_of_mul (hq ▸ ha_spec a ha))]
        exact Nat.le_add_right _ _
      exact h1.trans ((totalDegree_specHead_le _ _ _).trans hFC_deg)
    exact PlanarIncidence.IsIrreduciblePlaneCurveDegLe.isPlaneCurveDegLe
      (PlanarIncidence.isIrreduciblePlaneCurveDegLe_iff.mpr ⟨g, hg_irr, hg_deg, rfl⟩)
  have hcolor_bound (m : Fin (d ^ 3 + 1)) :
      ((Ggood.filter fun ap ↦ col ap.2 = m).card : ℝ) ≤
        (d : ℝ) ^ 2 * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + 1 + (d : ℝ)) * (n : ℝ) ^ (8 / 3 : ℝ) := by
    let Pm := S₂₃'.filter fun p ↦ col p = m
    let Gm := Ggood.filter fun ap ↦ col ap.2 = m
    have hPm_card : Pm.card ≤ n ^ 2 := (Finset.card_filter_le _ _).trans hS₂₃'_card
    have hPm_im : ∀ p ∈ Pm, ∀ i : Fin 2, (p i).im = 0 :=
      fun p hp i ↦ hS₂₃'_im p (Finset.mem_filter.mp hp).1 i
    have hPm_free : ¬ PlanarIncidence.HasCompleteBipartiteIncidences Pm 𝒞 2 (d ^ 3 + 1) := by
      intro hK2M
      obtain ⟨A, B, hAPm, hB𝒞, hA2, hBcard, hinc⟩ :=
        PlanarIncidence.hasCompleteBipartiteIncidences_iff.mp hK2M
      obtain ⟨p₁, p₂, hp₁₂, rfl⟩ := Finset.card_eq_two.mp hA2
      have hp₁Pm : p₁ ∈ Pm := hAPm (Finset.mem_insert_self _ _)
      have hp₂Pm : p₂ ∈ Pm := hAPm (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hp₁S := (Finset.mem_filter.mp hp₁Pm).1
      have hp₂S := (Finset.mem_filter.mp hp₂Pm).1
      have hnot_adj : ¬ adj p₁ p₂ :=
        hcol p₁ hp₁S p₂ hp₂S hp₁₂
          ((Finset.mem_filter.mp hp₁Pm).2.trans (Finset.mem_filter.mp hp₂Pm).2.symm)
      have hrel : _root_.IsRelPrime (specTail (p₁ 0) (p₁ 1) FC) (specTail (p₂ 0) (p₂ 1) FC) := by
        intro w hw1 hw2; by_contra hw_nu
        obtain ⟨q, hq_irr, hqw⟩ := WfDvdMonoid.exists_irreducible_factor hw_nu
          (ne_zero_of_dvd_ne_zero (hp_spec p₁ hp₁S) hw1)
        exact hnot_adj ⟨q, hq_irr, hqw.trans hw1, hqw.trans hw2⟩
      have hwit : ∀ γ ∈ B, ∃ a ∈ S₀₁', ∃ g ∈ UniqueFactorizationMonoid.factors
          (specHead (a 0) (a 1) FC), γ = MvPolynomial.zeroLocus ℂ (Ideal.span {g}) := by
        intro γ hγB
        obtain ⟨a, ha, hγa⟩ := Finset.mem_biUnion.mp (hB𝒞 hγB)
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hγa
        exact ⟨a, ha, g, Multiset.mem_toFinset.mp hg, rfl⟩
      choose a_wit ha_wit g_wit hg_wit hγ_wit using fun γ : B ↦ hwit γ.1 γ.2
      let W : Finset (Fin 2 → ℂ) := B.attach.image a_wit
      have hW_sub_zeros : ∀ a ∈ W,
          eval a (specTail (p₁ 0) (p₁ 1) FC) = 0 ∧
          eval a (specTail (p₂ 0) (p₂ 1) FC) = 0 := by
        intro a haW
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp haW
        have hinc₁ : p₁ ∈ γ.1 := hinc p₁ (Finset.mem_insert_self _ _) γ.1 γ.2
        have hinc₂ : p₂ ∈ γ.1 := hinc p₂
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) γ.1 γ.2
        rw [hγ_wit γ, mem_zeroLocus_span_singleton] at hinc₁ hinc₂
        obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod
          (ha_spec (a_wit γ) (ha_wit γ))
        have hdvd := (Multiset.dvd_prod (hg_wit γ)).trans
          ⟨(u : MvPolynomial (Fin 2) ℂ), hu.symm⟩
        rcases hdvd with ⟨q, hq⟩
        have hev (p : Fin 2 → ℂ) (hp_mem : eval p (g_wit γ) = 0) :
            eval (a_wit γ) (specTail (p 0) (p 1) FC) = 0 := by
          rw [← vec2_eta (a_wit γ), eval_specTail, ← eval_specHead, hq, map_mul, vec2_eta p,
            hp_mem, zero_mul]
        exact ⟨hev p₁ hinc₁, hev p₂ hinc₂⟩
      have hB_fib : B.attach.card ≤ W.card * d := by
        rw [Finset.card_eq_sum_card_fiberwise (f := a_wit) (t := W)
          (fun γ _ ↦ Finset.mem_image_of_mem a_wit (Finset.mem_attach _ _))]
        calc ∑ a ∈ W, (B.attach.filter fun γ ↦ a_wit γ = a).card
            ≤ ∑ _a ∈ W, d := Finset.sum_le_sum fun a haW ↦ by
                obtain ⟨γ₀, _, rfl⟩ := Finset.mem_image.mp haW
                have haS : a_wit γ₀ ∈ S₀₁' := ha_wit γ₀
                let 𝒞a := (UniqueFactorizationMonoid.factors
                  (specHead (a_wit γ₀ 0) (a_wit γ₀ 1) FC)).toFinset.image
                    fun g ↦ MvPolynomial.zeroLocus ℂ (Ideal.span {g})
                have himg : (B.attach.filter fun γ ↦ a_wit γ = a_wit γ₀).image Subtype.val ⊆
                    𝒞a := by
                  intro γ hγ; obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
                  have ha_eq := (Finset.mem_filter.mp hγ').2
                  refine Finset.mem_image.mpr ⟨g_wit γ',
                    Multiset.mem_toFinset.mpr (ha_eq ▸ hg_wit γ'), (hγ_wit γ').symm⟩
                rw [← Finset.card_image_of_injOn (s := B.attach.filter fun γ ↦ a_wit γ = a_wit γ₀)
                  (f := Subtype.val) (fun _ _ _ _ h ↦ Subtype.ext h)]
                exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans
                  ((card_factors_le_totalDegree_fin2 (ha_spec (a_wit γ₀) haS)).2.trans
                    ((totalDegree_specHead_le _ _ _).trans hFC_deg)))
          _ = W.card * d := by simp
      let Zp := {a : Fin 2 → ℂ // MvPolynomial.aeval a (specTail (p₁ 0) (p₁ 1) FC) = 0 ∧
        MvPolynomial.aeval a (specTail (p₂ 0) (p₂ 1) FC) = 0}
      have _ : Finite Zp := (MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hrel).to_subtype
      have hW_le : W.card ≤ d ^ 2 := by
        have h1 : W.card ≤ Nat.card Zp := by
          let f : W → Zp := fun a ↦
            ⟨a.1, by simpa [MvPolynomial.coe_aeval_eq_eval] using hW_sub_zeros a.1 a.2⟩
          have hf_inj : Function.Injective f := fun _ _ h ↦
            Subtype.ext (congrArg (Subtype.val : Zp → Fin 2 → ℂ) h)
          simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
            Nat.card_le_card_of_injective f hf_inj
        have h2 := h1.trans (MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℂ hrel)
        have hdeg1 := (totalDegree_specTail_le (p₁ 0) (p₁ 1) FC).trans hFC_deg
        have hdeg2 := (totalDegree_specTail_le (p₂ 0) (p₂ 1) FC).trans hFC_deg
        nlinarith
      rw [Finset.card_attach, hBcard] at hB_fib
      nlinarith
    have hPS_m := hPS Pm 𝒞 hPm_im h𝒞_curves hPm_free
    have hPm_rpow : (Pm.card : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
      have h1 : (Pm.card : ℝ) ≤ ((n : ℝ) ^ 2) := by exact_mod_cast hPm_card
      calc (Pm.card : ℝ) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
        _ = (n : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
            norm_num
    have h𝒞_rpow : (𝒞.card : ℝ) ^ (2 / 3 : ℝ) ≤ (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by
      have h1 : (𝒞.card : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h𝒞_card
      calc (𝒞.card : ℝ) ^ (2 / 3 : ℝ) ≤ ((d : ℝ) * (n : ℝ) ^ 2) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
        _ = (d : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) :=
            Real.mul_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
            norm_num
    have hinc_real : (PlanarIncidence.curveIncidences Pm 𝒞 : ℝ) ≤
        C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + 1 + (d : ℝ)) * (n : ℝ) ^ (8 / 3 : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have hrpow_prod : (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hPm_le : (Pm.card : ℝ) ≤ (n : ℝ) ^ (8 / 3 : ℝ) :=
        (by exact_mod_cast hPm_card : (Pm.card : ℝ) ≤ (n : ℝ) ^ 2).trans hn2_le
      have h𝒞_le : (𝒞.card : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (8 / 3 : ℝ) :=
        (by exact_mod_cast h𝒞_card : (𝒞.card : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ 2).trans
          (mul_le_mul_of_nonneg_left hn2_le (Nat.cast_nonneg d))
      have hmain_term : (Pm.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) ≤
          (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (8 / 3 : ℝ) := by
        calc (Pm.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)
            ≤ (n : ℝ) ^ (4 / 3 : ℝ) * ((d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)) :=
              mul_le_mul hPm_rpow h𝒞_rpow (by positivity) (by positivity)
          _ = (d : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)) := by ring
          _ = (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (8 / 3 : ℝ) := by rw [hrpow_prod]
      have hsum_le : (Pm.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
          (Pm.card : ℝ) + (𝒞.card : ℝ) ≤
          ((d : ℝ) ^ (2 / 3 : ℝ) + 1 + (d : ℝ)) * (n : ℝ) ^ (8 / 3 : ℝ) := by
        linarith
      exact hPS_m.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_le hC₀_pos.le)
    have hGm_sub_eval : ∀ ap ∈ Gm,
        ∃ g ∈ UniqueFactorizationMonoid.factors (specHead (ap.1 0) (ap.1 1) FC),
          ap.2 ∈ MvPolynomial.zeroLocus ℂ (Ideal.span {g}) := by
      intro ap hap
      have hapG := (Finset.mem_filter.mp hap).1
      have haS := (Finset.mem_product.mp (hGgood_sub hapG)).1
      have hev0 : eval ap.2 (specHead (ap.1 0) (ap.1 1) FC) = 0 := by
        rw [← vec2_eta ap.2, eval_specHead]; exact hGgood_eval ap hapG
      obtain ⟨g, hg_mem, hgp⟩ := exists_mem_factors_eval_eq_zero_fin2 (ha_spec ap.1 haS) hev0
      exact ⟨g, hg_mem, (mem_zeroLocus_span_singleton g ap.2).mpr hgp⟩
    choose g_m hg_m_mem hg_m_loc using fun ap : Gm ↦ hGm_sub_eval ap.1 ap.2
    let Inc := (Pm ×ˢ 𝒞).filter fun pγ ↦ pγ.1 ∈ pγ.2
    let φ : Gm → (Fin 2 → ℂ) × Set (Fin 2 → ℂ) :=
      fun ap ↦ (ap.1.2, MvPolynomial.zeroLocus ℂ (Ideal.span {g_m ap}))
    have hφ_maps : ∀ ap ∈ Gm.attach, φ ap ∈ Inc := by
      intro ap _
      have hapG := (Finset.mem_filter.mp ap.2).1
      have hapS := Finset.mem_product.mp (hGgood_sub hapG)
      have hpPm : ap.1.2 ∈ Pm := Finset.mem_filter.mpr ⟨hapS.2, (Finset.mem_filter.mp ap.2).2⟩
      have hγ𝒞 : MvPolynomial.zeroLocus ℂ (Ideal.span {g_m ap}) ∈ 𝒞 :=
        Finset.mem_biUnion.mpr ⟨ap.1.1, hapS.1, Finset.mem_image.mpr
          ⟨g_m ap, Multiset.mem_toFinset.mpr (hg_m_mem ap), rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpPm, hγ𝒞⟩, hg_m_loc ap⟩
    have hGm_card_le : Gm.card ≤ d ^ 2 * PlanarIncidence.curveIncidences Pm 𝒞 := by
      rw [← Finset.card_attach (s := Gm),
        Finset.card_eq_sum_card_fiberwise (f := φ) (t := Inc) hφ_maps]
      have hfib_pγ (pγ : (Fin 2 → ℂ) × Set (Fin 2 → ℂ)) (hpγ : pγ ∈ Inc) :
          (Gm.attach.filter fun ap ↦ φ ap = pγ).card ≤ d ^ 2 := by
        have hγ𝒞 : pγ.2 ∈ 𝒞 := (Finset.mem_product.mp (Finset.mem_filter.mp hpγ).1).2
        obtain ⟨a₀, ha₀, hγa₀⟩ := Finset.mem_biUnion.mp hγ𝒞
        obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := Finset.mem_image.mp hγa₀
        have hg₀_irr := UniqueFactorizationMonoid.irreducible_of_factor g₀
          (Multiset.mem_toFinset.mp hg₀_mem)
        obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (ha_spec a₀ ha₀)
        have hg₀_deg : g₀.totalDegree ≤ d := by
          obtain ⟨q, hq⟩ := (Multiset.dvd_prod (Multiset.mem_toFinset.mp hg₀_mem)).trans
            ⟨(u : MvPolynomial (Fin 2) ℂ), hu.symm⟩
          have h1 : g₀.totalDegree ≤ (specHead (a₀ 0) (a₀ 1) FC).totalDegree := by
            rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hg₀_irr.ne_zero
              (right_ne_zero_of_mul (hq ▸ ha_spec a₀ ha₀))]
            exact Nat.le_add_right _ _
          exact h1.trans ((totalDegree_specHead_le _ _ _).trans hFC_deg)
        let T := (Gm.attach.filter fun ap ↦ φ ap = pγ).image fun ap ↦ ap.1.1
        have hinj : Set.InjOn (fun ap : Gm ↦ ap.1.1)
            ((Gm.attach.filter fun ap ↦ φ ap = pγ : Set _)) := by
          intro x hx y hy hfst
          have hx_snd : x.1.2 = pγ.1 := congrArg Prod.fst (Finset.mem_filter.mp hx).2
          have hy_snd : y.1.2 = pγ.1 := congrArg Prod.fst (Finset.mem_filter.mp hy).2
          exact Subtype.ext (Prod.ext hfst (hx_snd.trans hy_snd.symm))
        rw [← Finset.card_image_of_injOn hinj]
        refine head_multiplicity_le_sq hFC_deg hU_ne (fun h g hh hg hs ↦ (hprod h g hh hg hs).1)
          hg₀_irr hg₀_deg T (fun a ha ↦ ?_) (fun a ha ↦ ?_)
        · obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp ha
          exact hS₀₁'_U ap.1.1 (Finset.mem_product.mp (hGgood_sub (Finset.mem_filter.mp ap.2).1)).1
        · obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp ha
          have hloc_eq : MvPolynomial.zeroLocus ℂ (Ideal.span {g_m ap}) =
              MvPolynomial.zeroLocus ℂ (Ideal.span {g₀}) :=
            (congrArg Prod.snd (Finset.mem_filter.mp hap).2).trans hg₀_eq.symm
          have hg₀_dvd_gm : g₀ ∣ g_m ap := dvd_of_zeroLocus_subset hg₀_irr fun x hx ↦ by
            have hx1 : x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span {g₀}) :=
              (mem_zeroLocus_span_singleton g₀ x).mpr hx
            rw [← hloc_eq, mem_zeroLocus_span_singleton] at hx1; exact hx1
          have haS := (Finset.mem_product.mp (hGgood_sub (Finset.mem_filter.mp ap.2).1)).1
          obtain ⟨u', hu'⟩ := UniqueFactorizationMonoid.factors_prod (ha_spec ap.1.1 haS)
          exact hg₀_dvd_gm.trans ((Multiset.dvd_prod (hg_m_mem ap)).trans
            ⟨(u' : MvPolynomial (Fin 2) ℂ), hu'.symm⟩)
      calc ∑ pγ ∈ Inc, (Gm.attach.filter fun ap ↦ φ ap = pγ).card
          ≤ ∑ _pγ ∈ Inc, d ^ 2 := Finset.sum_le_sum hfib_pγ
        _ = Inc.card * d ^ 2 := by simp
        _ = d ^ 2 * PlanarIncidence.curveIncidences Pm 𝒞 := by
            rw [PlanarIncidence.curveIncidences_def Pm 𝒞, mul_comm]
    have hGm_real : (Gm.card : ℝ) ≤ (d : ℝ) ^ 2 * (PlanarIncidence.curveIncidences Pm 𝒞 : ℝ) := by
      exact_mod_cast hGm_card_le
    exact hGm_real.trans (by
      rw [mul_assoc, mul_assoc]
      rw [mul_assoc] at hinc_real
      exact mul_le_mul_of_nonneg_left hinc_real (by positivity))
  have hGgood_cov : Ggood ⊆ Finset.univ.biUnion fun m : Fin (d ^ 3 + 1) ↦
      Ggood.filter fun ap ↦ col ap.2 = m := fun ap hap ↦
    Finset.mem_biUnion.mpr ⟨col ap.2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hap, rfl⟩⟩
  have hGgood_nat : Ggood.card ≤ ∑ m : Fin (d ^ 3 + 1),
      (Ggood.filter fun ap ↦ col ap.2 = m).card :=
    (Finset.card_le_card hGgood_cov).trans Finset.card_biUnion_le
  have hGgood_real : (Ggood.card : ℝ) ≤
      ∑ m : Fin (d ^ 3 + 1), ((Ggood.filter fun ap ↦ col ap.2 = m).card : ℝ) := by
    exact_mod_cast hGgood_nat
  calc (Ggood.card : ℝ)
      ≤ ∑ m : Fin (d ^ 3 + 1), ((Ggood.filter fun ap ↦ col ap.2 = m).card : ℝ) := hGgood_real
    _ ≤ ∑ _m : Fin (d ^ 3 + 1),
          ((d : ℝ) ^ 2 * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + 1 + (d : ℝ)) * (n : ℝ) ^ (8 / 3 : ℝ)) :=
        Finset.sum_le_sum fun m _ ↦ hcolor_bound m
    _ = ((d : ℝ) ^ 3 + 1) * (d : ℝ) ^ 2 * C₀ *
          ((d : ℝ) ^ (2 / 3 : ℝ) + 1 + (d : ℝ)) * (n : ℝ) ^ (8 / 3 : ℝ) := by
        simp [Finset.sum_const]; ring

end Helpers

section MainTheorem

/-- **Four-variable algebraic Elekes–Szabó bound via Pach–Sharir.** For every degree bound
$d \in \mathbb{N}$, there exists a constant $c > 0$ depending only on $d$ such that every
polynomial $F \in \mathbb{R}[X_0, X_1, X_2, X_3]$ of total degree at most $d$ whose
complexification is irreducible, with all four first partial derivatives nonzero and
`¬ (F ∣ additiveRatioPDE 0 1 2 3 F)`, satisfies
`HasCartesianGridBound 4 {x | eval x F = 0} ((4 : ℝ) - 4 / 3) c`.
-/
theorem elekes_szabo_four_of_not_dvd_additiveRatioPDE (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : MvPolynomial (Fin 4) ℝ),
        F.totalDegree ≤ d →
        Irreducible (F.map (algebraMap ℝ ℂ)) →
        (∀ r : Fin 4, MvPolynomial.pderiv r F ≠ 0) →
        ¬ (F ∣ additiveRatioPDE 0 1 2 3 F) →
        HasCartesianGridBound 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}
          ((4 : ℝ) - 4 / 3) c := by
  classical
  obtain ⟨C₀, hC₀_pos, hPS⟩ :=
    PlanarIncidence.pach_sharir_real_pts_complex_curve_incidences d (d ^ 3 + 1)
  let c : ℝ := (24 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2) +
    ((d : ℝ) ^ 3 + 1) * (d : ℝ) ^ 2 * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + 1 + (d : ℝ)) + 1
  refine ⟨c, by positivity, fun F hdeg hFC_irr hderiv hndvd n S P hS hP_grid hP_F ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hS0 : S 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS 0))
    have hP0 : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Finset.notMem_empty _ (hS0 ▸ Fintype.mem_piFinset.mp (hP_grid hx) 0)
    rw [hP0, Finset.card_empty, Nat.cast_zero]; positivity
  let ι : ℝ →+* ℂ := algebraMap ℝ ℂ
  let FC := F.map ι
  have hFC_deg : FC.totalDegree ≤ d := by
    calc FC.totalDegree ≤ F.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset ι F)
      _ ≤ d := hdeg
  have hFC_deriv : ∀ r : Fin 4, MvPolynomial.pderiv r FC ≠ 0 := fun r hr ↦ hderiv r
    (MvPolynomial.map_injective ι (RingHom.injective ι)
      (by simpa [FC, MvPolynomial.pderiv_map] using hr))
  have hFC_ndvd : ¬ (FC ∣ additiveRatioPDEComplex 0 1 2 3 FC) := by
    rintro ⟨Q, hQ⟩
    rw [← additiveRatioPDEComplex_map_ofReal] at hQ
    let conjPoly : MvPolynomial (Fin 4) ℂ →+* MvPolynomial (Fin 4) ℂ :=
      MvPolynomial.map (starRingEnd ℂ)
    have hQ_conj : conjPoly Q = Q := by
      have hcomp : (starRingEnd ℂ).comp ι = ι := RingHom.ext fun x ↦ by simp [ι]
      have hconj_FC : conjPoly FC = FC := by
        change MvPolynomial.map (starRingEnd ℂ) (F.map ι) = F.map ι
        rw [MvPolynomial.map_map, hcomp]
      have hconj_D : conjPoly ((additiveRatioPDE 0 1 2 3 F).map ι) =
          (additiveRatioPDE 0 1 2 3 F).map ι := by
        change MvPolynomial.map (starRingEnd ℂ) ((additiveRatioPDE 0 1 2 3 F).map ι) =
          (additiveRatioPDE 0 1 2 3 F).map ι
        rw [MvPolynomial.map_map, hcomp]
      have hmul := congrArg conjPoly hQ
      rw [map_mul, hconj_D, hconj_FC] at hmul
      exact mul_left_cancel₀ hFC_irr.ne_zero (hQ.symm.trans hmul).symm
    let Q_re : MvPolynomial (Fin 4) ℝ :=
      ∑ s ∈ Q.support, MvPolynomial.monomial s (Q.coeff s).re
    have hQ_re_eq : Q_re.map ι = Q := by
      refine MvPolynomial.ext _ _ fun s ↦ ?_
      rw [MvPolynomial.coeff_map]
      dsimp only [Q_re]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
      have him : (Q.coeff s).im = 0 := by
        have hc := congrArg (fun p : MvPolynomial (Fin 4) ℂ ↦ p.coeff s) hQ_conj
        rw [MvPolynomial.coeff_map, Complex.conj_eq_iff_im] at hc; exact hc
      split_ifs with hs
      · exact Complex.ext rfl him.symm
      · rw [map_zero, not_not.mp hs]
    exact hndvd ⟨Q_re, MvPolynomial.map_injective ι (RingHom.injective ι)
      (by rw [map_mul, hQ_re_eq]; exact hQ)⟩
  obtain ⟨U, V, hU_ne, hV_ne, hU_deg_FC, hV_deg_FC, hU_spec, hV_spec, hprod⟩ :=
    exists_exceptionalCurvePolys_of_not_dvd_additiveRatioPDE hFC_irr hFC_deriv hFC_ndvd
  have hU_deg : U.totalDegree ≤ 12 * d ^ 2 + d := hU_deg_FC.trans (by nlinarith)
  have hV_deg : V.totalDegree ≤ 12 * d ^ 2 + d := hV_deg_FC.trans (by nlinarith)
  let S₀C := (S 0).image Complex.ofReal; let S₁C := (S 1).image Complex.ofReal
  let S₂C := (S 2).image Complex.ofReal; let S₃C := (S 3).image Complex.ofReal
  let S₀₁ := (S₀C ×ˢ S₁C).image fun ab : ℂ × ℂ ↦ ![ab.1, ab.2]
  let S₂₃ := (S₂C ×ˢ S₃C).image fun cd : ℂ × ℂ ↦ ![cd.1, cd.2]
  let embed : (Fin 4 → ℝ) → (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
    fun x ↦ (![(x 0 : ℂ), (x 1 : ℂ)], ![(x 2 : ℂ), (x 3 : ℂ)])
  have hembed_inj : Function.Injective embed := fun x y hxy ↦ funext fun i ↦ by
    fin_cases i
    · exact Complex.ofReal_injective (congrFun (congrArg Prod.fst hxy) 0)
    · exact Complex.ofReal_injective (congrFun (congrArg Prod.fst hxy) 1)
    · exact Complex.ofReal_injective (congrFun (congrArg Prod.snd hxy) 0)
    · exact Complex.ofReal_injective (congrFun (congrArg Prod.snd hxy) 1)
  let G := P.image embed
  have hG_sub : G ⊆ S₀₁ ×ˢ S₂₃ := fun ap hap ↦ by
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hap
    have hxS := Fintype.mem_piFinset.mp (hP_grid hxP)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨((x 0 : ℂ), (x 1 : ℂ)), Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ (hxS 0), Finset.mem_image_of_mem _ (hxS 1)⟩, rfl⟩,
       Finset.mem_image.mpr ⟨((x 2 : ℂ), (x 3 : ℂ)), Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ (hxS 2), Finset.mem_image_of_mem _ (hxS 3)⟩, rfl⟩⟩
  have hG_eval : ∀ ap ∈ G, eval ![ap.1 0, ap.1 1, ap.2 0, ap.2 1] FC = 0 := by
    intro ap hap; obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hap
    have hx_vec : ![(x 0 : ℂ), (x 1 : ℂ), (x 2 : ℂ), (x 3 : ℂ)] = fun i ↦ (x i : ℂ) :=
      funext fun i ↦ by fin_cases i <;> rfl
    change eval ![(x 0 : ℂ), (x 1 : ℂ), (x 2 : ℂ), (x 3 : ℂ)] (F.map ι) = 0
    rw [hx_vec, MvPolynomial.eval_map]
    change MvPolynomial.eval₂ ι (fun i ↦ ι (x i)) F = 0
    have hhom := (MvPolynomial.hom_eval₂ F (RingHom.id ℝ) ι x).symm
    change MvPolynomial.eval₂ ι (fun i ↦ ι (x i)) F = ι (eval x F) at hhom
    rw [hhom, hP_F hxP, map_zero]
  let Gbad := G.filter fun ap ↦ eval ap.1 U = 0 ∨ eval ap.2 V = 0
  let Ggood := G.filter fun ap ↦ eval ap.1 U ≠ 0 ∧ eval ap.2 V ≠ 0
  have hG_split : G.card = Gbad.card + Ggood.card := by
    have h := Finset.card_filter_add_card_filter_not (fun ap ↦ eval ap.1 U = 0 ∨ eval ap.2 V = 0)
      (s := G)
    simpa only [not_or, Gbad, Ggood] using h.symm
  have hGbad_le : Gbad.card ≤ (24 * d ^ 3 + 4 * d ^ 2) * n ^ 2 :=
    card_grid_bad_poly_le hFC_deg hU_ne hV_ne hU_deg hV_deg hU_spec hV_spec hprod S₀₁ S₂₃
      ⟨S₀C, S₁C, Finset.card_image_le.trans (hS 0), Finset.card_image_le.trans (hS 1), Subset.rfl⟩
      ⟨S₂C, S₃C, Finset.card_image_le.trans (hS 2), Finset.card_image_le.trans (hS 3), Subset.rfl⟩
      Gbad ((Finset.filter_subset _ _).trans hG_sub)
      (fun ap hap ↦ hG_eval ap (Finset.mem_filter.mp hap).1)
      (fun ap hap ↦ (Finset.mem_filter.mp hap).2)
  let S₀₁' := S₀₁.filter fun a ↦ eval a U ≠ 0
  let S₂₃' := S₂₃.filter fun p ↦ eval p V ≠ 0
  have hS₀₁'_card : S₀₁'.card ≤ n ^ 2 := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product]
    calc S₀C.card * S₁C.card
        ≤ n * n := Nat.mul_le_mul (Finset.card_image_le.trans (hS 0))
            (Finset.card_image_le.trans (hS 1))
      _ = n ^ 2 := by ring
  have hS₂₃'_card : S₂₃'.card ≤ n ^ 2 := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product]
    calc S₂C.card * S₃C.card
        ≤ n * n := Nat.mul_le_mul (Finset.card_image_le.trans (hS 2))
            (Finset.card_image_le.trans (hS 3))
      _ = n ^ 2 := by ring
  have hS₂₃'_im : ∀ p ∈ S₂₃', ∀ i : Fin 2, (p i).im = 0 := by
    intro p hp i
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hxS, hyS⟩ := Finset.mem_product.mp hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hyS
    fin_cases i <;> simp
  have hGgood_sub : Ggood ⊆ S₀₁' ×ˢ S₂₃' := fun ap hap ↦ by
    have h1 := Finset.mem_filter.mp hap
    have h2 := Finset.mem_product.mp (hG_sub h1.1)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h2.1, h1.2.1⟩,
      Finset.mem_filter.mpr ⟨h2.2, h1.2.2⟩⟩
  have hGgood_le := card_grid_good_le hn hC₀_pos hPS hFC_deg hU_ne hV_ne hU_spec hV_spec hprod
    S₀₁' S₂₃' hS₀₁'_card hS₂₃'_card (fun a ha ↦ (Finset.mem_filter.mp ha).2)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2) hS₂₃'_im Ggood hGgood_sub
    (fun ap hap ↦ hG_eval ap (Finset.mem_filter.mp hap).1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((4 : ℝ) - 4 / 3) := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hexp_eq : (n : ℝ) ^ (8 / 3 : ℝ) = (n : ℝ) ^ ((4 : ℝ) - 4 / 3) := by
    congr 1; norm_num
  have hP_eq : (P.card : ℝ) = (G.card : ℝ) := by
    exact_mod_cast (Finset.card_image_of_injective P hembed_inj).symm
  have hGbad_real : (Gbad.card : ℝ) ≤ (24 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2) *
      (n : ℝ) ^ ((4 : ℝ) - 4 / 3) := by
    have h1 : (Gbad.card : ℝ) ≤ (24 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
      exact_mod_cast hGbad_le
    exact h1.trans (mul_le_mul_of_nonneg_left hn2_le (by positivity))
  have hG_real : (G.card : ℝ) = (Gbad.card : ℝ) + (Ggood.card : ℝ) := by
    exact_mod_cast hG_split
  rw [hexp_eq] at hGgood_le
  have hnonneg : (0 : ℝ) ≤ 1 * (n : ℝ) ^ ((4 : ℝ) - 4 / 3) := by positivity
  rw [hP_eq, hG_real]
  linarith

end MainTheorem

end PaperLib.RealAlgebraic
