module

public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.Geometry.SemialgebraicFunction.MaximalSpectrum
public import PaperLib.RingTheory.KrullDimension.ValuativeDimension
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence

import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.SetTheory.Cardinal.Aleph
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Product

/-!
# Transcendence Degree and Krull Dimension Upper Bounds for Bounded Semialgebraic Functions

This module establishes the transcendence degree and Krull dimension upper bounds for the
$\mathbb{R}$-algebra $\mathcal{S}^*(X)$ of bounded continuous semialgebraic functions on a
semialgebraic subset $X \subseteq \mathbb{R}^n$ (`Fernando--Gamboa 2015`, Rev. Mat. Iberoam.,
Thm. 1.3; `Bochnak--Coste--Roy 1998`, Prop. 2.8.12):

1. **Transcendence degree bound**: for every prime ideal $\mathfrak{q}$ of $\mathcal{S}^*(X)$,
   the residue fraction field $K_{\mathfrak{q}} = \mathrm{Frac}(\mathcal{S}^*(X)/\mathfrak{q})$
   satisfies $\mathrm{trdeg}_{\mathbb{R}}(K_{\mathfrak{q}}) \le \dim(X) \le n$, obtained by
   homogenizing a nonzero polynomial relation on the conical image of $\mathbb{R} \times X$ in
   $\mathbb{R}^{d+2}$.
2. **Krull dimension upper bound**: combining the residue-field transcendence degree bound with
   Jaffard's valuative-dimension bound (`Ring.ringKrullDim_le_trdeg`) yields
   $\dim_{\mathrm{Krull}}(\mathcal{S}^*(X)) \le \dim(X) \le n$.

## Main declarations

- `Semialgebraic.trdeg_fractionRing_quotient_boundedSemialgebraicSubalgebra_le`
- `Semialgebraic.trdeg_fractionRing_quotient_boundedSemialgebraicSubalgebra_le_natCast`
- `Semialgebraic.ringKrullDim_boundedSemialgebraicSubalgebra_le`
- `Semialgebraic.ringKrullDim_boundedSemialgebraicSubalgebra_le_natCast`
-/

public section

open MvPolynomial Polynomial Set TauCeti
open scoped nonZeroDivisors

namespace Semialgebraic

section TranscendenceDegreeBound

private lemma semialgebraicDim_image_le_of_isSemialgebraicOn {n m : ℕ} {s : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hf : IsSemialgebraicOn f s) :
    TauCeti.semialgebraicDim (f '' s) ≤ TauCeti.semialgebraicDim s := by
  let G : Set (Fin (n + m) → ℝ) := Fin.appendEquiv n m '' s.graphOn f
  have hmem (z : Fin (n + m) → ℝ) : z ∈ G ↔
      (z ∘ Fin.castAdd m) ∈ s ∧ f (z ∘ Fin.castAdd m) = z ∘ Fin.natAdd n := by
    simp [G, Equiv.image_eq_preimage_symm, mem_graphOn, Function.comp_def]
  have hG : IsSemialgebraic G := by
    convert hf.graph.preimage_comp (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)) using 1
    ext z; rw [hmem, mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]; rfl
  have hsingle (x : Fin n → ℝ) : {z ∈ G | z ∘ Fin.castAdd m = x}.Finite :=
    (finite_singleton (Fin.append x (f x))).subset fun z ⟨hz, hzx⟩ ↦
      (Fin.append_castAdd_natAdd (f := z)).symm.trans
        (congrArg₂ Fin.append hzx (((hmem z).1 hz).2.symm.trans (congrArg f hzx)))
  have hdom : (fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.castAdd m) '' G = s := by
    simp [G, image_image, Function.comp_def]
  have himg : (fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.natAdd n) '' G = f '' s := by
    ext y; simp only [mem_image, hmem]
    refine ⟨fun ⟨z, ⟨hzs, hfz⟩, hzy⟩ ↦ ⟨z ∘ Fin.castAdd m, hzs, hfz.trans hzy⟩,
      fun ⟨x, hxs, hfx⟩ ↦ ?_⟩
    have h1 : Fin.append x (f x) ∘ Fin.castAdd m = x := by ext i; simp
    have h2 : Fin.append x (f x) ∘ Fin.natAdd n = f x := by ext i; simp
    exact ⟨Fin.append x (f x), ⟨by rwa [h1], by rw [h1, h2]⟩, h2.trans hfx⟩
  rw [← himg, ← hdom, hG.semialgebraicDim_image_comp_of_finite (Fin.castAdd m) hsingle]
  exact hG.semialgebraicDim_image_comp_le (Fin.natAdd n)

private lemma exists_nonzero_homogeneous_vanishing {k : ℕ} (P : MvPolynomial (Fin k) ℝ)
    (hP : P ≠ 0) {S : Set (Fin k → ℝ)}
    (hcone : ∀ y ∈ S, ∀ t : ℝ, eval (fun j ↦ t * y j) P = 0) :
    ∃ (r : ℕ) (H : MvPolynomial (Fin k) ℝ),
      H ≠ 0 ∧ H.IsHomogeneous r ∧ ∀ y ∈ S, eval y H = 0 := by
  classical
  have hex : ∃ r ∈ Finset.range (P.totalDegree + 1), P.homogeneousComponent r ≠ 0 := by
    by_contra! hall
    apply hP
    rw [← P.sum_homogeneousComponent]
    exact Finset.sum_eq_zero hall
  obtain ⟨r, _, hr⟩ := hex
  refine ⟨r, P.homogeneousComponent r, hr, homogeneousComponent_isHomogeneous r P, fun y hy ↦ ?_⟩
  let q : Polynomial ℝ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial i (eval y (P.homogeneousComponent i))
  have hq_eval : ∀ t : ℝ, Polynomial.eval t q = 0 := fun t ↦ by
    have heval_sum : Polynomial.eval t q =
        ∑ i ∈ Finset.range (P.totalDegree + 1),
          Polynomial.eval t (Polynomial.monomial i (eval y (P.homogeneousComponent i))) := by
      simp only [q, ← Polynomial.coe_evalRingHom, map_sum]
    have hsum : eval (fun j ↦ t * y j) P =
        ∑ i ∈ Finset.range (P.totalDegree + 1),
          eval (fun j ↦ t * y j) (P.homogeneousComponent i) := by
      conv_lhs => rw [← P.sum_homogeneousComponent]
      rw [map_sum]
    rw [hcone y hy t] at hsum
    rw [heval_sum, hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhi : eval (fun j ↦ t * y j) (P.homogeneousComponent i) =
        t ^ i * eval y (P.homogeneousComponent i) := by
      rw [(P.homogeneousComponent i).as_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdeg : ∑ j ∈ m.support, m j = i := by
        simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using
          homogeneousComponent_isHomogeneous i P (MvPolynomial.mem_support_iff.mp hm)
      simp only [MvPolynomial.eval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hdeg]
      ring
    rw [Polynomial.eval_monomial, hhi, mul_comm]
  have hq_zero : q = 0 := Polynomial.funext fun t ↦ by simp [hq_eval t]
  have hcoeff := congrArg (Polynomial.lcoeff ℝ r) hq_zero
  simp only [q, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single r] at hcoeff
  · simpa using hcoeff
  · intro i _ hir; simp [hir]
  · intro hr_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      by_contra! hlt
      exact hr (homogeneousComponent_eq_zero _ _ hlt)))) hr_not

private lemma dehomogenize_snoc_ne_zero {m r : ℕ} {H : MvPolynomial (Fin (m + 1)) ℝ}
    (hH_ne : H ≠ 0) (hH_hom : H.IsHomogeneous r) :
    (aeval (Fin.snoc X 1 : Fin (m + 1) → MvPolynomial (Fin m) ℝ) H) ≠ 0 := by
  classical
  have hsupp : H.support.Nonempty := support_nonempty.mpr hH_ne
  obtain ⟨s, hs⟩ := hsupp
  let s₀ : Fin m →₀ ℕ :=
    { support := s.support.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      toFun := fun i ↦ s i.castSucc
      mem_support_toFun := fun i ↦ by simp [Finsupp.mem_support_iff] }
  intro hzero
  have hcoeff := congrArg (fun p : MvPolynomial (Fin m) ℝ ↦ p.coeff s₀) hzero
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  conv_lhs at hcoeff => rw [H.as_sum, map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single s
    (fun t ht hts ↦ by
      have ht_deg : ∑ j : Fin (m + 1), t j = r := by
        have h1 : (t.sum fun _ a ↦ a) = r := by
          simpa [Finsupp.weight, Finsupp.linearCombination_apply] using
            hH_hom (MvPolynomial.mem_support_iff.mp ht)
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
      have hs_deg : ∑ j : Fin (m + 1), s j = r := by
        have h1 : (s.sum fun _ a ↦ a) = r := by
          simpa [Finsupp.weight, Finsupp.linearCombination_apply] using
            hH_hom (MvPolynomial.mem_support_iff.mp hs)
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
      have hne_cast : ∃ i : Fin m, t i.castSucc ≠ s i.castSucc := by
        by_contra! heq_cast
        apply hts
        ext j
        refine Fin.lastCases ?_ (fun i ↦ heq_cast i) j
        rw [Fin.sum_univ_castSucc] at ht_deg hs_deg
        have hsum_eq : ∑ i : Fin m, t i.castSucc = ∑ i : Fin m, s i.castSucc :=
          Finset.sum_congr rfl fun i _ ↦ heq_cast i
        omega
      obtain ⟨i, hi⟩ := hne_cast
      simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      have hprod : (Finsupp.prod t fun j k ↦
          (Fin.snoc MvPolynomial.X 1 : Fin (m + 1) → MvPolynomial (Fin m) ℝ) j ^ k) =
          monomial (Finsupp.equivFunOnFinite.symm fun l : Fin m ↦ t l.castSucc) 1 := by
        rw [Finsupp.prod_of_support_subset t (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
        have h_univ : ∀ S : Finset (Fin m),
            (∏ l ∈ S, (MvPolynomial.X l : MvPolynomial (Fin m) ℝ) ^ t l.castSucc) =
              monomial (∑ l ∈ S, Finsupp.single l (t l.castSucc)) 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul]
        rw [h_univ]
        refine congrArg (fun m : Fin m →₀ ℕ ↦ monomial m 1) ?_
        ext l
        simp [Finsupp.single_apply, eq_comm]
      rw [hprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right]
      · simp
      · intro heq_m
        have hli := congrArg (fun u : Fin m →₀ ℕ ↦ u i) heq_m
        exact hi (by simpa [s₀] using hli))
    (fun hs_not ↦ absurd hs hs_not)]
  simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq] at hcoeff
  have hprod : (Finsupp.prod s fun j k ↦
      (Fin.snoc MvPolynomial.X 1 : Fin (m + 1) → MvPolynomial (Fin m) ℝ) j ^ k) =
      monomial s₀ 1 := by
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
    have h_univ : ∀ S : Finset (Fin m),
        (∏ l ∈ S, (MvPolynomial.X l : MvPolynomial (Fin m) ℝ) ^ s l.castSucc) =
          monomial (∑ l ∈ S, Finsupp.single l (s l.castSucc)) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
    rw [h_univ]
    refine congrArg (fun m : Fin m →₀ ℕ ↦ monomial m 1) ?_
    ext l
    simp [s₀, Finsupp.single_apply, eq_comm]
  rw [hprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial] at hcoeff
  simp only [↓reduceIte, mul_one] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hs) hcoeff

private lemma algHom_aeval {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T) {σ : Type*} (v : σ → S)
    (P : MvPolynomial σ R) :
    φ (MvPolynomial.aeval v P) = MvPolynomial.aeval (φ ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

private lemma aeval_mul_of_isHomogeneous {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {σ : Type*} {r : ℕ} {H : MvPolynomial σ R}
    (hH : H.IsHomogeneous r) (u : S) (v : σ → S) :
    MvPolynomial.aeval (fun j ↦ u * v j) H = u ^ r * MvPolynomial.aeval v H := by
  conv_lhs => rw [H.as_sum, map_sum]
  conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ j ∈ m.support, m j = r := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using
      hH (MvPolynomial.mem_support_iff.mp hm)
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma exists_homogeneous_vanishing_on_subalgebra {n d : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X) (hd : TauCeti.semialgebraicDim X = d)
    (f : Fin (d + 1) → boundedSemialgebraicSubalgebra X hX)
    (gB : boundedSemialgebraicSubalgebra X hX) :
    ∃ (r : ℕ) (H : MvPolynomial (Fin (d + 2)) ℝ),
      H ≠ 0 ∧ H.IsHomogeneous r ∧
        MvPolynomial.aeval (Fin.snoc f gB : Fin (d + 2) → boundedSemialgebraicSubalgebra X hX) H =
          0 := by
  classical
  let A := boundedSemialgebraicSubalgebra X hX
  let X' : Set (Fin (n + 1) → ℝ) := {y | Fin.tail y ∈ X}
  have hX' : IsSemialgebraic X' := hX.preimage_tail
  have hX'_dim : TauCeti.semialgebraicDim X' ≤ (d + 1 : ℕ) := by
    let σ : Fin (n + 1) ≃ Fin (1 + n) := finCongr (Nat.add_comm n 1)
    have hX'_eq : X' = (fun z : Fin (1 + n) → ℝ ↦ z ∘ σ) ''
        (Fin.appendEquiv 1 n '' (Set.univ ×ˢ X)) := by
      ext y
      simp only [X', mem_ofPred_eq, mem_image, mem_prod, mem_univ, true_and]
      constructor
      · intro hy
        refine ⟨Fin.append (fun _ : Fin 1 ↦ y 0) (fun i : Fin n ↦ y i.succ),
          ⟨(fun _ ↦ y 0, fun i ↦ y i.succ), hy, rfl⟩, ?_⟩
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · have hidx0 : σ 0 = Fin.castAdd n 0 := by ext; rfl
          simp [hidx0, Fin.append]
        · have hidx : σ i.succ = Fin.natAdd 1 i := by ext; simp [σ]; omega
          simp [hidx, Fin.append]
      · rintro ⟨_, ⟨⟨u, x⟩, hx, rfl⟩, rfl⟩
        convert hx using 1
        ext i
        have hidx : σ i.succ = Fin.natAdd 1 i := by ext; simp [σ]; omega
        change (Fin.appendEquiv 1 n (u, x)) (σ i.succ) = x i
        rw [hidx, Fin.appendEquiv_apply, Fin.append_right]
    rw [hX'_eq, semialgebraicDim_image_comp_of_surjective σ.surjective,
      isSemialgebraic_univ.semialgebraicDim_image_appendEquiv_prod hX,
      TauCeti.semialgebraicDim_univ, hd, ← Nat.cast_add, Nat.add_comm 1 d]
  let Ψ : (Fin (n + 1) → ℝ) → Fin (d + 2) → ℝ := fun y ↦
    Fin.snoc
      (fun i : Fin (d + 1) ↦
        y 0 * @dite _ (Fin.tail y ∈ X) (Classical.propDecidable _)
          (fun hx ↦ (f i).1 ⟨Fin.tail y, hx⟩) (fun _ ↦ 0))
      (y 0 * @dite _ (Fin.tail y ∈ X) (Classical.propDecidable _)
        (fun hx ↦ gB.1 ⟨Fin.tail y, hx⟩) (fun _ ↦ 0))
  have hΨ_on : IsSemialgebraicOn Ψ X' := by
    refine IsSemialgebraicOn.pi hX' fun j ↦ ?_
    have hy0 : IsSemialgebraicOn (fun y (_ : Unit) ↦ y 0) X' := by
      convert isSemialgebraicOn_eval
        (fun _ : Unit ↦ (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℝ)) hX' using 1
      funext y _; simp
    have htail_on : IsSemialgebraicOn Fin.tail X' := by
      convert isSemialgebraicOn_eval
        (fun i : Fin n ↦ (MvPolynomial.X i.succ : MvPolynomial (Fin (n + 1)) ℝ)) hX' using 1
      funext y i; simp [Fin.tail]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hgB_on : IsSemialgebraicOn (fun y (_ : Unit) ↦
          @dite _ (Fin.tail y ∈ X) (Classical.propDecidable _)
            (fun hx ↦ gB.1 ⟨Fin.tail y, hx⟩) (fun _ ↦ 0)) X' :=
        (mem_semialgebraicSubalgebra_iff.mp gB.2.1).comp htail_on fun _ hy ↦ hy
      exact (hy0.mul hgB_on).congr fun y _ ↦ funext fun _ ↦ by simp [Ψ]
    · have hfi_on : IsSemialgebraicOn (fun y (_ : Unit) ↦
          @dite _ (Fin.tail y ∈ X) (Classical.propDecidable _)
            (fun hx ↦ (f i).1 ⟨Fin.tail y, hx⟩) (fun _ ↦ 0)) X' :=
        (mem_semialgebraicSubalgebra_iff.mp (f i).2.1).comp htail_on fun _ hy ↦ hy
      exact (hy0.mul hfi_on).congr fun y _ ↦ funext fun _ ↦ by simp [Ψ]
  have hΨ_dim : TauCeti.semialgebraicDim (Ψ '' X') ≤ (d + 1 : ℕ) :=
    (semialgebraicDim_image_le_of_isSemialgebraicOn hΨ_on).trans hX'_dim
  have hΨ_int : _root_.interior (Ψ '' X') = ∅ := by
    by_contra! hne_int
    have htop := hΨ_on.isSemialgebraic_image.semialgebraicDim_eq_natCast_iff_interior_nonempty.2
      hne_int
    rw [htop] at hΨ_dim
    have hlt : d + 2 ≤ d + 1 := by exact_mod_cast hΨ_dim
    omega
  obtain ⟨P, hP_ne, hP_van⟩ :=
    hΨ_on.isSemialgebraic_image.exists_ne_zero_polynomial_of_interior_eq_empty hΨ_int
  let S₀ : Set (Fin (d + 2) → ℝ) :=
    Set.range fun x : ↥X ↦
      (Fin.snoc (fun i : Fin (d + 1) ↦ (f i).1 x) (gB.1 x) : Fin (d + 2) → ℝ)
  have hcone : ∀ u ∈ S₀, ∀ t : ℝ, eval (fun j ↦ t * u j) P = 0 := by
    rintro _ ⟨x, rfl⟩ t
    have hy_mem : Fin.cons t x.1 ∈ X' := by simp [X', Fin.tail_cons, x.2]
    have hΨ_eq : Ψ (Fin.cons t x.1) =
        fun j : Fin (d + 2) ↦
          t * (Fin.snoc (fun i : Fin (d + 1) ↦ (f i).1 x) (gB.1 x) : Fin (d + 2) → ℝ) j := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Ψ, Fin.tail_cons, x.2]
    rw [← hΨ_eq]
    exact hP_van _ (mem_image_of_mem Ψ hy_mem)
  obtain ⟨r, H, hH_ne, hH_hom, hH_van⟩ := exists_nonzero_homogeneous_vanishing P hP_ne hcone
  refine ⟨r, H, hH_ne, hH_hom, ?_⟩
  ext x
  let evX : A →ₐ[ℝ] ℝ := (ContinuousMap.evalAlgHom ℝ ℝ x).comp A.val
  have hev_eq : evX (MvPolynomial.aeval (Fin.snoc f gB : Fin (d + 2) → A) H) =
      MvPolynomial.eval (evX ∘ (Fin.snoc f gB : Fin (d + 2) → A)) H := by
    rw [algHom_aeval]
    rfl
  change evX (MvPolynomial.aeval (Fin.snoc f gB : Fin (d + 2) → A) H) = 0
  rw [hev_eq]
  have hvec : (evX ∘ (Fin.snoc f gB : Fin (d + 2) → A)) =
      (Fin.snoc (fun i : Fin (d + 1) ↦ (f i).1 x) (gB.1 x) : Fin (d + 2) → ℝ) := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [evX]
  rw [hvec]
  exact hH_van _ ⟨x, rfl⟩

private lemma not_algebraicIndependent_of_lift_vanishing {R : Type*} [CommRing R] [Algebra ℝ R]
    {d : ℕ} (I : Ideal R) [I.IsPrime]
    (v : Fin (d + 1) → FractionRing (R ⧸ I))
    (hv : AlgebraicIndependent ℝ v)
    {B : R ⧸ I} (hB_ne : B ≠ 0)
    {c : Fin (d + 1) → R ⧸ I}
    (hvc : ∀ i : Fin (d + 1), v i * algebraMap (R ⧸ I) (FractionRing (R ⧸ I)) B =
      algebraMap (R ⧸ I) (FractionRing (R ⧸ I)) (c i))
    {f : Fin (d + 1) → R} (hf : ∀ i : Fin (d + 1), Ideal.Quotient.mk I (f i) = c i)
    {gB : R} (hgB : Ideal.Quotient.mk I gB = B)
    {r : ℕ} {H : MvPolynomial (Fin (d + 2)) ℝ}
    (hH_ne : H ≠ 0) (hH_hom : H.IsHomogeneous r)
    (hH_R : MvPolynomial.aeval (Fin.snoc f gB : Fin (d + 2) → R) H = 0) : False := by
  have _ : IsDomain (R ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr inferInstance
  let φRK : R →ₐ[ℝ] FractionRing (R ⧸ I) :=
    (IsScalarTower.toAlgHom ℝ (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mkₐ ℝ I)
  have hH_K : MvPolynomial.aeval (φRK ∘ (Fin.snoc f gB : Fin (d + 2) → R)) H = 0 := by
    rw [← algHom_aeval, hH_R, map_zero]
  let uB : FractionRing (R ⧸ I) := algebraMap (R ⧸ I) (FractionRing (R ⧸ I)) B
  have huB_ne : uB ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ I) (FractionRing (R ⧸ I)))).mpr hB_ne
  have hscale : (φRK ∘ (Fin.snoc f gB : Fin (d + 2) → R)) =
      fun j : Fin (d + 2) ↦ uB * (Fin.snoc v 1 : Fin (d + 2) → FractionRing (R ⧸ I)) j := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Function.comp_apply, Fin.snoc_last]
      change (IsScalarTower.toAlgHom ℝ (R ⧸ I) (FractionRing (R ⧸ I)))
        (Ideal.Quotient.mk I gB) = uB * 1
      rw [hgB, IsScalarTower.toAlgHom_apply, mul_one]
    · simp only [Function.comp_apply, Fin.snoc_castSucc]
      change (IsScalarTower.toAlgHom ℝ (R ⧸ I) (FractionRing (R ⧸ I)))
        (Ideal.Quotient.mk I (f i)) = uB * v i
      rw [hf i, IsScalarTower.toAlgHom_apply, ← hvc i, mul_comm]
  rw [hscale, aeval_mul_of_isHomogeneous hH_hom uB
      (Fin.snoc v 1 : Fin (d + 2) → FractionRing (R ⧸ I)),
    mul_eq_zero, pow_eq_zero_iff'] at hH_K
  have hH_v1 : MvPolynomial.aeval (Fin.snoc v 1 : Fin (d + 2) → FractionRing (R ⧸ I)) H = 0 := by
    rcases hH_K with ⟨hu0, _⟩ | h0
    · exact absurd hu0 huB_ne
    · exact h0
  let Q : MvPolynomial (Fin (d + 1)) ℝ :=
    MvPolynomial.aeval
      (Fin.snoc MvPolynomial.X 1 : Fin (d + 2) → MvPolynomial (Fin (d + 1)) ℝ) H
  have hQ_ne : Q ≠ 0 := dehomogenize_snoc_ne_zero hH_ne hH_hom
  have hQ_eval : MvPolynomial.aeval v Q = 0 := by
    dsimp only [Q]
    rw [algHom_aeval]
    have hcomp : (MvPolynomial.aeval v ∘
        (Fin.snoc MvPolynomial.X 1 : Fin (d + 2) → MvPolynomial (Fin (d + 1)) ℝ)) =
        (Fin.snoc v 1 : Fin (d + 2) → FractionRing (R ⧸ I)) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
    rw [hcomp, hH_v1]
  exact hQ_ne (algebraicIndependent_iff.mp hv Q hQ_eval)

private lemma not_algebraicIndependent_of_semialgebraicDim_lt {n d : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X) (hd : TauCeti.semialgebraicDim X = d)
    (q : PrimeSpectrum (boundedSemialgebraicSubalgebra X hX))
    (v : Fin (d + 1) → FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal)) :
    ¬ AlgebraicIndependent ℝ v := by
  classical
  intro hv
  let A := boundedSemialgebraicSubalgebra X hX
  let D := A ⧸ q.asIdeal
  let K := FractionRing D
  have _ : IsDomain D := (Ideal.Quotient.isDomain_iff_prime q.asIdeal).mpr q.isPrime
  have hab : ∀ i : Fin (d + 1), ∃ (a : D) (b : D⁰), v i * algebraMap D K b = algebraMap D K a :=
    fun i ↦ by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj D⁰ (v i)
      exact ⟨a, b, h⟩
  choose a b hab using hab
  let B : D := ∏ i : Fin (d + 1), (b i : D)
  have hB_ne : B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ mem_nonZeroDivisors_iff_ne_zero.mp (b i).2
  let c : Fin (d + 1) → D := fun i ↦ a i * ∏ j ∈ Finset.univ.erase i, (b j : D)
  have hvc : ∀ i : Fin (d + 1), v i * algebraMap D K B = algebraMap D K (c i) := fun i ↦ by
    dsimp only [B, c]
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (d + 1) ↦ (b j : D)) (Finset.mem_univ i),
      map_mul, ← mul_assoc, hab i, map_mul]
  obtain ⟨f, hf⟩ := Classical.axiom_of_choice fun i : Fin (d + 1) ↦
    Ideal.Quotient.mk_surjective (c i)
  obtain ⟨gB, hgB⟩ := Ideal.Quotient.mk_surjective B
  obtain ⟨r, H, hH_ne, hH_hom, hH_A⟩ := exists_homogeneous_vanishing_on_subalgebra hX hd f gB
  have _ : q.asIdeal.IsPrime := q.isPrime
  exact not_algebraicIndependent_of_lift_vanishing q.asIdeal v hv hB_ne hvc hf hgB hH_ne hH_hom hH_A

/-- **Transcendence degree bound (`Fernando--Gamboa 2015`, Thm. 1.3)**: for every prime ideal `q`
of `boundedSemialgebraicSubalgebra X hX` on a semialgebraic subset `X ⊆ Fin n → ℝ`, the
transcendence degree of `FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal)` over `ℝ`
is at most `TauCeti.semialgebraicDim X`. -/
theorem trdeg_fractionRing_quotient_boundedSemialgebraicSubalgebra_le
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    (q : PrimeSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    (Cardinal.toENat (Algebra.trdeg ℝ
      (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal))) : WithBot ℕ∞) ≤
      TauCeti.semialgebraicDim X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · have : Subsingleton (boundedSemialgebraicSubalgebra (∅ : Set (Fin n → ℝ)) hX) := by
      refine ⟨fun f g ↦ Subtype.ext (ContinuousMap.ext fun x ↦ x.2.elim)⟩
    exact absurd (Subsingleton.elim q.asIdeal ⊤) q.isPrime.ne_top
  · obtain ⟨d, _, hd⟩ := TauCeti.exists_natCast_eq_semialgebraicDim hne
    rw [hd]
    have htr : Algebra.trdeg ℝ
        (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal)) ≤ (d : Cardinal.{0}) := by
      by_contra! hgt
      obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℝ
        (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal))
      rw [← hs.cardinalMk_eq_trdeg] at hgt
      have hle : ((d + 1 : ℕ) : Cardinal.{0}) ≤ Cardinal.mk s := by
        by_cases hfin : Cardinal.mk s < Cardinal.aleph0
        · obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
          rw [hm] at hgt ⊢
          exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
        · push Not at hfin
          exact (Cardinal.natCast_lt_aleph0 (n := d + 1)).le.trans hfin
      obtain ⟨ι⟩ := (Cardinal.le_def (Fin (d + 1)) s).mp
        (by simpa using hle : Cardinal.mk (Fin (d + 1)) ≤ Cardinal.mk s)
      exact not_algebraicIndependent_of_semialgebraicDim_lt hX hd q
        (fun i ↦ (ι i : FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal)))
        (hs.1.comp ι ι.injective)
    have htoENat : Cardinal.toENat (Algebra.trdeg ℝ
        (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal))) ≤ (d : ℕ∞) := by
      simpa using OrderHomClass.mono Cardinal.toENat htr
    exact WithBot.coe_le_coe.mpr htoENat

/-- Ambient-dimension transcendence degree bound: for every prime ideal `q` of
`boundedSemialgebraicSubalgebra X hX` on a semialgebraic subset `X ⊆ Fin n → ℝ`,
`Algebra.trdeg ℝ (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal)) ≤ n`. -/
theorem trdeg_fractionRing_quotient_boundedSemialgebraicSubalgebra_le_natCast
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    (q : PrimeSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    Algebra.trdeg ℝ
      (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal)) ≤ n := by
  have h1 := trdeg_fractionRing_quotient_boundedSemialgebraicSubalgebra_le hX q
  have h2 := h1.trans (TauCeti.semialgebraicDim_le X)
  have h3 : Cardinal.toENat (Algebra.trdeg ℝ
      (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal))) ≤ (n : ℕ∞) :=
    WithBot.coe_le_coe.mp h2
  have hne_top : Cardinal.toENat (Algebra.trdeg ℝ
      (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) h3
  have hlt_aleph0 : Algebra.trdeg ℝ
      (FractionRing (boundedSemialgebraicSubalgebra X hX ⧸ q.asIdeal)) < Cardinal.aleph0 := by
    by_contra! hge
    exact hne_top (Cardinal.toENat_eq_top.mpr hge)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt_aleph0
  rw [hm] at h3 ⊢
  simp only [Cardinal.toENat_nat, Nat.cast_le] at h3 ⊢
  exact h3

/-- **Krull dimension upper bound (`Fernando--Gamboa 2015`, Thm. 1.3)**: for any semialgebraic
subset `X ⊆ Fin n → ℝ`, `ringKrullDim (boundedSemialgebraicSubalgebra X hX) ≤
TauCeti.semialgebraicDim X`. -/
theorem ringKrullDim_boundedSemialgebraicSubalgebra_le
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X) :
    ringKrullDim (boundedSemialgebraicSubalgebra X hX) ≤ TauCeti.semialgebraicDim X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · have : Subsingleton (boundedSemialgebraicSubalgebra (∅ : Set (Fin n → ℝ)) hX) :=
      ⟨fun f g ↦ Subtype.ext (ContinuousMap.ext fun x ↦ x.2.elim)⟩
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · refine iSup_le fun t : LTSeries (PrimeSpectrum (boundedSemialgebraicSubalgebra X hX)) ↦ ?_
    let q : PrimeSpectrum (boundedSemialgebraicSubalgebra X hX) := t 0
    let A := boundedSemialgebraicSubalgebra X hX
    have _ : IsDomain (A ⧸ q.asIdeal) :=
      (Ideal.Quotient.isDomain_iff_prime q.asIdeal).mpr q.isPrime
    let t' : LTSeries (PrimeSpectrum (A ⧸ q.asIdeal)) :=
      { length := t.length
        toFun := fun i ↦
          ⟨Ideal.map (Ideal.Quotient.mk q.asIdeal) (t i).asIdeal,
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
              rw [Ideal.mk_ker]
              exact t.monotone (Fin.zero_le i))⟩
        step := fun i ↦ by
          have hlt : t i.castSucc < t i.succ := t.step i
          refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne ?_
          ext x
          have hmem := Ideal.ext_iff.mp heq (Ideal.Quotient.mk q.asIdeal x)
          have hker : RingHom.ker (Ideal.Quotient.mk q.asIdeal) ≤ (t i.castSucc).asIdeal := by
            rw [Ideal.mk_ker]; exact t.monotone (Fin.zero_le i.castSucc)
          have hker' : RingHom.ker (Ideal.Quotient.mk q.asIdeal) ≤ (t i.succ).asIdeal := by
            rw [Ideal.mk_ker]; exact t.monotone (Fin.zero_le i.succ)
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective,
            Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
          constructor
          · intro hx
            obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩
            have hsub : x - y ∈ (t i.succ).asIdeal :=
              hker' (RingHom.mem_ker.mpr (by rw [map_sub, hyx, sub_self]))
            simpa using (t i.succ).asIdeal.add_mem hy hsub
          · intro hx
            obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩
            have hsub : x - y ∈ (t i.castSucc).asIdeal :=
              hker (RingHom.mem_ker.mpr (by rw [map_sub, hyx, sub_self]))
            simpa using (t i.castSucc).asIdeal.add_mem hy hsub }
    have ht_le : (t.length : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q.asIdeal) :=
      le_iSup (fun s : LTSeries (PrimeSpectrum (A ⧸ q.asIdeal)) ↦ (s.length : WithBot ℕ∞)) t'
    exact ht_le.trans ((Ring.ringKrullDim_le_trdeg ℝ (A ⧸ q.asIdeal)
      (FractionRing (A ⧸ q.asIdeal))).trans
      (trdeg_fractionRing_quotient_boundedSemialgebraicSubalgebra_le hX q))

/-- Ambient-dimension Krull dimension upper bound: for any semialgebraic subset
`X ⊆ Fin n → ℝ`, `ringKrullDim (boundedSemialgebraicSubalgebra X hX) ≤ n`. -/
theorem ringKrullDim_boundedSemialgebraicSubalgebra_le_natCast
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X) :
    ringKrullDim (boundedSemialgebraicSubalgebra X hX) ≤ n :=
  (ringKrullDim_boundedSemialgebraicSubalgebra_le hX).trans (TauCeti.semialgebraicDim_le X)

end TranscendenceDegreeBound

end Semialgebraic
