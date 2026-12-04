module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.CurveIncidenceReductions
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.ComplexCurvePartition
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SubspacePartitioning

import PaperLib.AlgebraicGeometry.Variety.AffineBezout
import PaperLib.AlgebraicGeometry.Variety.AffineDimension
import PaperLib.Geometry.RealAlgebraic.MilnorThom
import PaperLib.Geometry.RealAlgebraic.VarietyComponents
import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Algebra.MvPolynomial.Monad
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Sheffer–Szabó–Zahl Complex Plane Curve Incidence Theorem

Proves `O_{d, M, ε}(|P|^{2/3 + ε} |𝒞|^{2/3} + |P| + |𝒞|)` for `K_{2, M}`-free families of complex
algebraic plane curves of degree `≤ d` in `ℂ²` (irreducible and general) under standard Lean axioms
(`sheffer_szabo_zahl_complex_*`).
-/

public section

open AlgebraicGeometry Filter Finset MvPolynomial Set Topology

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

/-! ### 1. Polynomial, Algebraic Variety, and Exponent Helpers -/

section Helpers

private abbrev IHBound (d M : ℕ) (ε C : ℝ) (N : ℕ) : Prop :=
  ∀ (P' : Finset (Fin 2 → ℂ)) (𝒞' : Finset (Set (Fin 2 → ℂ))),
    P'.card < N → (∀ γ ∈ 𝒞', IsIrredAlgebraicPlaneCurve ℂ d γ) →
    ¬ HasBipartiteSubgraph P' 𝒞' 2 M → (curvePointIncidences P' 𝒞' : ℝ) ≤
      C * ((P'.card : ℝ) ^ (2 / 3 + ε) * (𝒞'.card : ℝ) ^ (2 / 3 : ℝ) +
        (P'.card : ℝ) + (𝒞'.card : ℝ))

private abbrev SubspacePart (k : ℕ) (C₁ : ℝ) : Prop :=
  ∀ (J : Finset (Fin 4)), J.card = k → ∀ (P₀ : Finset (Fin 4 → ℝ)) (D : ℕ), 1 ≤ D →
    ∃ R : MvPolynomial (Fin 4) ℝ, R.vars ⊆ J ∧ R ≠ 0 ∧ R.totalDegree ≤ D ∧
      Nat.card (ConnectedComponents {y : Fin 4 → ℝ | eval y R ≠ 0}) ≤ 2 * 3 ^ k * D ^ k ∧
      ∀ c : ConnectedComponents {y : Fin 4 → ℝ | eval y R ≠ 0},
        let _ := Classical.decPred fun p : Fin 4 → ℝ ↦
          ∃ hp : eval p R ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
        ((P₀.filter fun p ↦ ∃ hp : eval p R ≠ 0,
          ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤ C₁ * (P₀.card : ℝ) / (D : ℝ) ^ k

private structure IrrCfg (d M : ℕ) (ε C : ℝ) where
  hM : 2 ≤ M
  hε : 0 < ε
  hC_pos : 0 < C
  hC_kst : Real.sqrt ((M : ℝ) - 1) ≤ 3 * C
  hC_dual : (d : ℝ) ≤ 3 * C
  P : Finset (Fin 2 → ℂ)
  hP_pos : 1 ≤ P.card
  𝒞 : Finset (Set (Fin 2 → ℂ))
  h𝒞 : ∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℂ d γ
  hfree : ¬ HasBipartiteSubgraph P 𝒞 2 M
  hIH : IHBound d M ε C P.card

private lemma mem_zeroLocus_span_singleton {σ K : Type*} [Field K]
    (g : MvPolynomial σ K) (x : σ → K) :
    x ∈ MvPolynomial.zeroLocus K (Ideal.span {g}) ↔ MvPolynomial.eval x g = 0 := by
  rw [MvPolynomial.zeroLocus_span]; simp [MvPolynomial.aeval_eq_eval]

private lemma totalDegree_multiset_prod {σ K : Type*} [Field K]
    {m : Multiset (MvPolynomial σ K)} (hm : ∀ u ∈ m, u ≠ 0) :
    m.prod.totalDegree = (m.map MvPolynomial.totalDegree).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have hs0 : ∀ u ∈ s, u ≠ 0 := fun u hu ↦ hm u (Multiset.mem_cons_of_mem hu)
    rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain
      (hm a (Multiset.mem_cons_self a s)) (fun h0 ↦ hs0 0 (Multiset.prod_eq_zero_iff.mp h0) rfl),
      Multiset.map_cons, Multiset.sum_cons, ih hs0]

private lemma totalDegree_eq_of_associated {σ K : Type*} [Field K]
    {f g : MvPolynomial σ K} (h : Associated f g) : f.totalDegree = g.totalDegree := by
  rcases eq_or_ne f 0 with rfl | hf0
  · obtain ⟨u, hu⟩ := h; rw [zero_mul] at hu; subst hu; rfl
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.totalDegree_mul_of_isDomain hf0 u.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit, add_zero]

private lemma irreducible_of_totalDegree_eq_one {σ K : Type*} [Field K]
    {g : MvPolynomial σ K} (hg : g.totalDegree = 1) : Irreducible g := by
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
  refine ⟨fun hu ↦ by
    have := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hg0).mp hu; omega, fun u v huv ↦ ?_⟩
  have hu0 := left_ne_zero_of_mul (huv ▸ hg0); have hv0 := right_ne_zero_of_mul (huv ▸ hg0)
  have hsum : u.totalDegree + v.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0, ← huv, hg]
  rcases (show u.totalDegree = 0 ∨ v.totalDegree = 0 by omega) with h | h
  · exact Or.inl ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hu0).mpr h)
  · exact Or.inr ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hv0).mpr h)

private lemma eval_ofReal_comp {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (q.map (algebraMap ℝ ℂ)) = ((eval x q : ℝ) : ℂ) := by
  rw [MvPolynomial.eval_map]; exact (MvPolynomial.hom_eval₂ q (RingHom.id ℝ) _ x).symm

private lemma totalDegree_map_ofReal {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    (q.map (algebraMap ℝ ℂ)).totalDegree = q.totalDegree := by
  rw [MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective q (algebraMap ℝ ℂ).injective, MvPolynomial.totalDegree]

private lemma map_ofReal_ne_zero {n : ℕ} {q : MvPolynomial (Fin n) ℝ} (hq : q ≠ 0) :
    q.map (algebraMap ℝ ℂ) ≠ 0 :=
  fun h0 ↦ hq (MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective (by simpa using h0))

private lemma map_ofReal_not_isUnit {n : ℕ} {q : MvPolynomial (Fin n) ℝ} (hq : ¬ IsUnit q) :
    ¬ IsUnit (q.map (algebraMap ℝ ℂ)) := fun hu ↦ by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact hu.ne_zero (by simp)
  · have hd := (MvPolynomial.isUnit_iff_totalDegree_eq_zero (map_ofReal_ne_zero hq0)).mp hu
    rw [totalDegree_map_ofReal] at hd
    exact hq ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).mpr hd)

private lemma degreeOf_eq_zero_of_pderiv_eq_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {i : Fin n} (hp : MvPolynomial.pderiv i p = 0) : p.degreeOf i = 0 := by
  refine Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_); by_contra hpos
  let m' := m - Finsupp.single i 1
  have hm_eq : m' + Finsupp.single i 1 = m := Finsupp.ext fun j ↦ by
    by_cases hj : j = i <;> simp [m', hj]; omega
  have hc := congrArg (fun q : MvPolynomial (Fin n) ℝ ↦ q.coeff m') hp
  rw [MvPolynomial.coeff_pderiv, hm_eq] at hc
  exact (MvPolynomial.mem_support_iff.mp hm)
    ((mul_eq_zero.mp (by simpa using hc)).resolve_right (by positivity))

private lemma exists_pderiv_ne_zero_of_one_le_totalDegree {n : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (hF : 1 ≤ F.totalDegree) : ∃ i : Fin n, MvPolynomial.pderiv i F ≠ 0 := by
  by_contra hno; push Not at hno
  have hdeg0 : F.totalDegree = 0 := Nat.eq_zero_of_le_zero <| Finset.sup_le fun m hm ↦ by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Nat.le_zero.mpr <| Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero <|
      (MvPolynomial.monomial_le_degreeOf i hm).trans_eq
        (degreeOf_eq_zero_of_pderiv_eq_zero (hno i))
  omega

private lemma isAffineVariety_aeval_inter {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAffineVariety ℂ V) (f : MvPolynomial (Fin n) ℂ) :
    IsAffineVariety ℂ ({x : Fin n → ℂ | MvPolynomial.aeval x f = 0} ∩ V) := by
  let _ := affineZariskiTopology ℂ (Fin n); rw [isAffineVariety_def] at hV ⊢
  exact ((show {x : Fin n → ℂ | MvPolynomial.aeval x f = 0} =
    MvPolynomial.zeroLocus ℂ (Ideal.span {f}) from by ext x; simp [MvPolynomial.zeroLocus_span]) ▸
    isClosed_affineZariski_zeroLocus (Ideal.span {f})).inter hV

private lemma varietyDim_zeroLocus_singleton_eq_pred {n : ℕ} (hn : 1 ≤ n)
    {g : MvPolynomial (Fin n) ℂ} (hg : Irreducible g)
    (hne : (MvPolynomial.zeroLocus ℂ (Ideal.span {g})).Nonempty) :
    IsAffineVariety ℂ (MvPolynomial.zeroLocus ℂ (Ideal.span {g})) ∧
      @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n))
        (MvPolynomial.zeroLocus ℂ (Ideal.span {g})) ∧
      varietyDim ℂ (MvPolynomial.zeroLocus ℂ (Ideal.span {g})) = n - 1 ∧
      varietyDegree ℂ (MvPolynomial.zeroLocus ℂ (Ideal.span {g})) ≤ g.totalDegree := by
  let V := MvPolynomial.zeroLocus ℂ (Ideal.span {g})
  have hP := (Ideal.span_singleton_prime hg.ne_zero).mpr (irreducible_iff_prime.mp hg)
  have hV_aff : IsAffineVariety ℂ V :=
    (isAffineVariety_def V).mpr (isClosed_affineZariski_zeroLocus _)
  have hV_irr : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V := by
    rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]; exact hP
  have hU_aff : IsAffineVariety ℂ (Set.univ : Set (Fin n → ℂ)) :=
    (isAffineVariety_def _).mpr <| by
      rw [show (Set.univ : Set (Fin n → ℂ)) = MvPolynomial.zeroLocus ℂ ⊥ from
        (MvPolynomial.zeroLocus_bot (k := ℂ) (K := ℂ)).symm]
      exact isClosed_affineZariski_zeroLocus ⊥
  have hU_irr : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) Set.univ := by
    simpa using isIrreducible_affineZariski_submodule (⊤ : Submodule ℂ (Fin n → ℂ))
  have hV_eq : {x : Fin n → ℂ | MvPolynomial.aeval x g = 0} ∩ Set.univ = V := by
    ext x; simp [V, MvPolynomial.zeroLocus_span]
  have hne_univ : V ≠ Set.univ := fun heq ↦ hg.ne_zero <| MvPolynomial.funext fun z ↦
    (mem_zeroLocus_span_singleton g z).mp (show z ∈ V by rw [heq]; trivial)
  obtain ⟨hfin, hcomp, hdeg_sum, -⟩ := variety_hypersurface_slice hU_aff hU_irr
    (by rw [varietyDim_univ]; exact hn) (D := g.totalDegree) le_rfl
    (hV_eq.symm ▸ hne) (hV_eq.symm ▸ hne_univ)
  have hcomp_eq := affineZariskiIrreducibleComponents_of_isIrreducible hV_irr
  have hfin_eq : hfin.toFinset = {V} := by
    ext W; rw [Set.Finite.mem_toFinset, hV_eq, hcomp_eq]; simp
  exact ⟨hV_aff, hV_irr, by
    have h1 := (hcomp V (by rw [hV_eq, hcomp_eq]; exact Set.mem_singleton V)).2.2
    rwa [varietyDim_univ] at h1, by
    rw [hfin_eq, Finset.sum_singleton, varietyDegree_univ, mul_one] at hdeg_sum; exact hdeg_sum⟩

private lemma curvePointIncidences_biUnion_left_le {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (P_of : ι → Finset α) (𝒞 : Finset (Set α)) :
    curvePointIncidences (s.biUnion P_of) 𝒞 ≤ ∑ i ∈ s, curvePointIncidences (P_of i) 𝒞 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (curvePointIncidences_union_left_le _ _ _).trans (Nat.add_le_add_left ih _)

private lemma curvePointIncidences_split_eval (P : Finset (Fin 2 → ℂ))
    (𝒞 : Finset (Set (Fin 2 → ℂ))) (Q : MvPolynomial (Fin 4) ℝ) :
    (curvePointIncidences P 𝒞 : ℝ) ≤
      (curvePointIncidences (P.filter fun p ↦ eval (c2ToR4 p) Q ≠ 0) 𝒞 : ℝ) +
        (curvePointIncidences (P.filter fun p ↦ eval (c2ToR4 p) Q = 0) 𝒞 : ℝ) := by
  exact_mod_cast ((by ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto :
    P = (P.filter fun p ↦ eval (c2ToR4 p) Q ≠ 0) ∪
      (P.filter fun p ↦ eval (c2ToR4 p) Q = 0)) ▸ curvePointIncidences_union_left_le _ _ 𝒞)

private lemma aeval_map_ofReal_c2ToR4_eq_zero {Q : MvPolynomial (Fin 4) ℝ} {p : Fin 2 → ℂ}
    (hp : eval (c2ToR4 p) Q = 0) :
    MvPolynomial.aeval (fun i : Fin 4 ↦ (c2ToR4 p i : ℂ)) (Q.map (algebraMap ℝ ℂ)) = 0 := by
  rw [MvPolynomial.aeval_eq_eval, eval_ofReal_comp, hp, Complex.ofReal_zero]

private lemma ofReal_c2ToR4_injective :
    Function.Injective (fun p : Fin 2 → ℂ ↦ fun i : Fin 4 ↦ (c2ToR4 p i : ℂ)) := by
  intro p q hpq; apply c2ToR4.injective; ext i; exact Complex.ofReal_injective (congrFun hpq i)

private lemma exists_nat_deg_contraction {α : ℝ} (hα : α < 0) (k : ℕ) (hk : 1 ≤ k)
    (A_c C₁ δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, 1 ≤ D ∧ 2 * C₁ ≤ (D : ℝ) ^ k ∧ A_c * (D : ℝ) ^ α ≤ δ := by
  have ht1 : Tendsto (fun D : ℕ ↦ (D : ℝ) ^ α) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by linarith : 0 < -α)).comp tendsto_natCast_atTop_atTop
      using 2; simp
  have ht2 : Tendsto (fun D : ℕ ↦ A_c * (D : ℝ) ^ α) atTop (𝓝 0) := by
    simpa using ht1.const_mul A_c
  have ht3 : Tendsto (fun D : ℕ ↦ (D : ℝ) ^ k) atTop atTop := by
    convert (tendsto_rpow_atTop (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k)).comp
      tendsto_natCast_atTop_atTop using 2; simp
  exact ((Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩).and
    ((ht3.eventually (Filter.eventually_ge_atTop (2 * C₁))).and
      (ht2.eventually (Iic_mem_nhds hδ)))).exists

end Helpers

/-! ### 2. Shared Hölder + Strong-IH Cell-Sum Lemma -/

section SharedCellSum

private lemma rpow_two_thirds_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num

private lemma mul_sqrt_le_two_thirds_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 ≤ b) : a * b ^ (1 / 2 : ℝ) ≤ a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (by positivity) ?_
  calc (a * b ^ (1 / 2 : ℝ)) ^ 6 = a ^ 4 * a ^ 2 * ((b ^ (1 / 2 : ℝ)) ^ 2) ^ 3 := by ring
    _ = a ^ 4 * a ^ 2 * b ^ 3 := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hb]
    _ ≤ a ^ 4 * b * b ^ 3 := by gcongr
    _ = (a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ)) ^ 6 := by
      rw [mul_pow, show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, pow_mul,
        rpow_two_thirds_pow_three ha, rpow_two_thirds_pow_three hb]; ring

private lemma le_rpow_two_thirds_mul_two_thirds_of_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b ^ 2) : a ≤ a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
  calc a ^ 3 = a * a ^ 2 := by ring
    _ ≤ b ^ 2 * a ^ 2 := by gcongr
    _ = (a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [mul_pow, rpow_two_thirds_pow_three ha, rpow_two_thirds_pow_three hb]; ring

private lemma middle_range_linear_le_rpow {m n : ℕ} {ε : ℝ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hm_lt : m < n ^ 2) (hn_lt : n < m ^ 2) (hε : 0 < ε) :
    (m : ℝ) ≤ (m : ℝ) ^ (2 / 3 + ε) * (n : ℝ) ^ (2 / 3 : ℝ) ∧
      (n : ℝ) ≤ (m : ℝ) ^ (2 / 3 + ε) * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hm_rpow : (m : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) ^ (2 / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
  have hm23 := le_rpow_two_thirds_mul_two_thirds_of_le_sq (Nat.cast_nonneg m) (Nat.cast_nonneg n)
    (by exact_mod_cast hm_lt.le)
  have hn23 := le_rpow_two_thirds_mul_two_thirds_of_le_sq (Nat.cast_nonneg n) (Nat.cast_nonneg m)
    (by exact_mod_cast hn_lt.le)
  rw [mul_comm ((n : ℝ) ^ (2 / 3 : ℝ))] at hn23
  exact ⟨hm23.trans (mul_le_mul_of_nonneg_right hm_rpow (by positivity)),
    hn23.trans (mul_le_mul_of_nonneg_right hm_rpow (by positivity))⟩

private lemma skew_incidence_bound {d M : ℕ} (hM : 2 ≤ M) {ε K : ℝ} (hε : 0 < ε)
    (hK_kst : Real.sqrt ((M : ℝ) - 1) ≤ K) (hK_dual : (d : ℝ) ≤ K)
    {P' : Finset (Fin 2 → ℂ)} {𝒞' : Finset (Set (Fin 2 → ℂ))}
    (hP' : 1 ≤ P'.card) (h𝒞' : 1 ≤ 𝒞'.card) (h𝒞'irr : ∀ γ ∈ 𝒞', IsIrredAlgebraicPlaneCurve ℂ d γ)
    (hfree' : ¬ HasBipartiteSubgraph P' 𝒞' 2 M)
    (hskew : P'.card ^ 2 ≤ 𝒞'.card ∨ 𝒞'.card ^ 2 ≤ P'.card) :
    (curvePointIncidences P' 𝒞' : ℝ) ≤
      K * ((P'.card : ℝ) ^ (2 / 3 + ε) * (𝒞'.card : ℝ) ^ (2 / 3 : ℝ)) +
        (P'.card : ℝ) + (𝒞'.card : ℝ) := by
  have hrpow_eps : (P'.card : ℝ) ^ (2 / 3 : ℝ) ≤ (P'.card : ℝ) ^ (2 / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP') (by linarith)
  have h𝒞'_nn : 0 ≤ (𝒞'.card : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hP_nn : (0 : ℝ) ≤ P'.card := Nat.cast_nonneg _
  have h𝒞_nn : (0 : ℝ) ≤ 𝒞'.card := Nat.cast_nonneg _
  rcases hskew with hsq1 | hsq2
  · have hkst := curvePointIncidences_le_kovari_sos_turan P' 𝒞' (by omega) hfree'
    have hmul := (mul_sqrt_le_two_thirds_of_sq_le hP_nn h𝒞_nn (by exact_mod_cast hsq1)).trans
      (mul_le_mul_of_nonneg_right hrpow_eps h𝒞'_nn)
    have _ := (mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hK_kst (by positivity)); linarith
  · have hdual := curvePointIncidences_dual_kovari_sos_turan d P' 𝒞' h𝒞'irr
    have hmul := (mul_sqrt_le_two_thirds_of_sq_le h𝒞_nn hP_nn (by exact_mod_cast hsq2)).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hrpow_eps h𝒞'_nn))
    have _ := (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg d)).trans
      (mul_le_mul_of_nonneg_right hK_dual (by positivity)); linarith

private lemma partition_cells_ih_bound {d M : ℕ} {ε C : ℝ} (cfg : IrrCfg d M ε C)
    {ι : Type*} [Fintype ι] (P_cell : Finset (Fin 2 → ℂ)) (𝒞_sub : Finset (Set (Fin 2 → ℂ)))
    (P_c : ι → Finset (Fin 2 → ℂ)) (𝒞_c : ι → Finset (Set (Fin 2 → ℂ)))
    (hP_c_sub : ∀ c, P_c c ⊆ cfg.P) (h𝒞_c_sub : ∀ c, 𝒞_c c ⊆ cfg.𝒞)
    (hP_c_lt : ∀ c, (P_c c).card < cfg.P.card)
    (hinc_le : curvePointIncidences P_cell 𝒞_sub ≤ ∑ c : ι, curvePointIncidences (P_c c) (𝒞_c c))
    (hsum_Pc : ∑ c : ι, (P_c c).card ≤ cfg.P.card) {D k r : ℕ} (hD : 1 ≤ D)
    {A B C₁ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁)
    (hcard_ι : (Fintype.card ι : ℝ) ≤ A * (D : ℝ) ^ k)
    (hPc_ub : ∀ c, ((P_c c).card : ℝ) ≤ C₁ * (cfg.P.card : ℝ) / (D : ℝ) ^ k)
    (hsum_𝒞c : (∑ c : ι, ((𝒞_c c).card : ℝ)) ≤ B * (D : ℝ) ^ r * (cfg.𝒞.card : ℝ)) :
    (curvePointIncidences P_cell 𝒞_sub : ℝ) ≤
      3 * C₁ ^ (2 / 3 + ε) * A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) *
        (D : ℝ) ^ ((k : ℝ) / 3 + 2 * (r : ℝ) / 3 - (k : ℝ) * (2 / 3 + ε)) * C *
        ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
      (cfg.P.card : ℝ) + B * (D : ℝ) ^ r * (cfg.𝒞.card : ℝ) := by
  have _ := cfg.hC_pos
  have hcell_bound : ∀ c : ι, (curvePointIncidences (P_c c) (𝒞_c c) : ℝ) ≤
      3 * C * (((P_c c).card : ℝ) ^ (2 / 3 + ε) * ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ)) +
        ((P_c c).card : ℝ) + ((𝒞_c c).card : ℝ) := fun c ↦ by
    by_cases hPc0 : (P_c c).card = 0
    · rw [Finset.card_eq_zero.mp hPc0, curvePointIncidences_empty_left, Nat.cast_zero]; positivity
    by_cases h𝒞c0 : (𝒞_c c).card = 0
    · rw [Finset.card_eq_zero.mp h𝒞c0, curvePointIncidences_empty_right, Nat.cast_zero]; positivity
    have hPc1 := Nat.pos_of_ne_zero hPc0; have h𝒞c1 := Nat.pos_of_ne_zero h𝒞c0
    have h𝒞c_irr := fun γ hγ ↦ cfg.h𝒞 γ (h𝒞_c_sub c hγ)
    have hfree_c : ¬ HasBipartiteSubgraph (P_c c) (𝒞_c c) 2 M :=
      fun h ↦ cfg.hfree (h.mono (hP_c_sub c) (h𝒞_c_sub c))
    by_cases hskew : (P_c c).card ^ 2 ≤ (𝒞_c c).card ∨ (𝒞_c c).card ^ 2 ≤ (P_c c).card
    · exact skew_incidence_bound cfg.hM cfg.hε cfg.hC_kst cfg.hC_dual hPc1 h𝒞c1 h𝒞c_irr
        hfree_c hskew
    · rw [not_or] at hskew
      obtain ⟨hm_le, hn_le⟩ := middle_range_linear_le_rpow hPc1 h𝒞c1
        (not_le.mp hskew.2) (not_le.mp hskew.1) cfg.hε
      have hih := cfg.hIH (P_c c) (𝒞_c c) (hP_c_lt c) h𝒞c_irr hfree_c
      have hsum_le : ((P_c c).card : ℝ) ^ (2 / 3 + ε) * ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ) +
          (P_c c).card + (𝒞_c c).card ≤
          3 * (((P_c c).card : ℝ) ^ (2 / 3 + ε) * ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ)) := by linarith
      have _ := hih.trans (mul_le_mul_of_nonneg_left hsum_le cfg.hC_pos.le)
      have _ : (0 : ℝ) ≤ (P_c c).card := Nat.cast_nonneg _
      have _ : (0 : ℝ) ≤ (𝒞_c c).card := Nat.cast_nonneg _; linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hexp_pos : 0 < 2 / 3 + ε := by linarith [cfg.hε]
  have hPc_rpow_ub : ∀ c : ι, ((P_c c).card : ℝ) ^ (2 / 3 + ε) ≤ C₁ ^ (2 / 3 + ε) *
      (D : ℝ) ^ (-(k : ℝ) * (2 / 3 + ε)) * (cfg.P.card : ℝ) ^ (2 / 3 + ε) := fun c ↦ by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (hPc_ub c) hexp_pos.le
    rw [Real.div_rpow (mul_nonneg hC₁ (Nat.cast_nonneg _)) (pow_nonneg hD_pos.le k),
      Real.mul_rpow hC₁ (Nat.cast_nonneg _), ← Real.rpow_natCast (D : ℝ) k,
      ← Real.rpow_mul hD_pos.le, div_eq_mul_inv _ ((D : ℝ) ^ ((k : ℝ) * (2 / 3 + ε))),
      ← Real.rpow_neg hD_pos.le] at h1
    refine h1.trans_eq ?_; rw [neg_mul]; ring
  have hholder : ∑ c : ι, ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ) ≤
      (Fintype.card ι : ℝ) ^ (1 / 3 : ℝ) * (∑ c : ι, ((𝒞_c c).card : ℝ)) ^ (2 / 3 : ℝ) := by
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset ι)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
        (3 : ℝ).HolderConjugate (3 / 2 : ℝ)) (f := fun _ ↦ (1 : ℝ))
      (g := fun c ↦ ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ)) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2s : ∀ c : ι, (((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ((𝒞_c c).card : ℝ) :=
      fun c ↦ by rw [← Real.rpow_mul (Nat.cast_nonneg _),
        show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    simpa [h2s, show (1 : ℝ) / (3 / 2 : ℝ) = (2 / 3 : ℝ) by norm_num] using hh
  have hholder_bd : ∑ c : ι, ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ) ≤ A ^ (1 / 3 : ℝ) *
      B ^ (2 / 3 : ℝ) * (D : ℝ) ^ ((k : ℝ) / 3 + 2 * (r : ℝ) / 3) *
      (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_ι (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow hA (by positivity), ← Real.rpow_natCast (D : ℝ) k,
      ← Real.rpow_mul hD_pos.le, mul_one_div] at h1
    have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      hsum_𝒞c (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (mul_nonneg hB (by positivity)) (Nat.cast_nonneg _),
      Real.mul_rpow hB (by positivity), ← Real.rpow_natCast (D : ℝ) r,
      ← Real.rpow_mul hD_pos.le, show (r : ℝ) * (2 / 3 : ℝ) = 2 * (r : ℝ) / 3 by ring] at h2
    refine hholder.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_)
    rw [show (A ^ (1 / 3 : ℝ) * (D : ℝ) ^ ((k : ℝ) / 3)) * (B ^ (2 / 3 : ℝ) *
        (D : ℝ) ^ (2 * (r : ℝ) / 3) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) = A ^ (1 / 3 : ℝ) *
        B ^ (2 / 3 : ℝ) * ((D : ℝ) ^ ((k : ℝ) / 3) * (D : ℝ) ^ (2 * (r : ℝ) / 3)) *
        (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ) by ring, ← Real.rpow_add hD_pos]
  have hmain_sum :
      3 * C * ∑ c : ι, ((P_c c).card : ℝ) ^ (2 / 3 + ε) * ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ) ≤
        3 * C₁ ^ (2 / 3 + ε) * A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) *
          (D : ℝ) ^ ((k : ℝ) / 3 + 2 * (r : ℝ) / 3 - (k : ℝ) * (2 / 3 + ε)) * C *
          ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by
    have hsum1 : ∑ c : ι, ((P_c c).card : ℝ) ^ (2 / 3 + ε) * ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ) ≤
        (C₁ ^ (2 / 3 + ε) * (D : ℝ) ^ (-(k : ℝ) * (2 / 3 + ε)) * (cfg.P.card : ℝ) ^ (2 / 3 + ε)) *
          ∑ c : ι, ((𝒞_c c).card : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hPc_rpow_ub c) (by positivity)
    refine (mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hholder_bd
      (by positivity))) (by linarith)).trans_eq ?_
    rw [show (D : ℝ) ^ ((k : ℝ) / 3 + 2 * (r : ℝ) / 3 - (k : ℝ) * (2 / 3 + ε)) =
        (D : ℝ) ^ ((k : ℝ) / 3 + 2 * (r : ℝ) / 3) * (D : ℝ) ^ (-(k : ℝ) * (2 / 3 + ε)) by
      rw [← Real.rpow_add hD_pos, neg_mul, sub_eq_add_neg]]; ring
  refine ((by exact_mod_cast hinc_le : (curvePointIncidences P_cell 𝒞_sub : ℝ) ≤ _).trans
    (Finset.sum_le_sum fun c _ ↦ hcell_bound c)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (add_le_add hmain_sum (by exact_mod_cast hsum_Pc)) hsum_𝒞c

private lemma connectedComponents_partition_ih_bound {d M : ℕ} {ε C : ℝ} (cfg : IrrCfg d M ε C)
    (P_sub : Finset (Fin 2 → ℂ)) (hP_sub : P_sub ⊆ cfg.P)
    (𝒞_sub : Finset (Set (Fin 2 → ℂ))) (h𝒞_sub : 𝒞_sub ⊆ cfg.𝒞)
    (R : MvPolynomial (Fin 4) ℝ) (S_curve : Set (Fin 2 → ℂ) → Set (Fin 4 → ℝ))
    (hS_mem : ∀ p ∈ P_sub, ∀ γ ∈ 𝒞_sub, p ∈ γ → c2ToR4 p ∈ S_curve γ)
    {D k r : ℕ} (hD : 1 ≤ D) {A_nat B_nat : ℕ} {C₁ : ℝ} (hC₁ : 1 ≤ C₁)
    (hC₁_lt : 2 * C₁ ≤ (D : ℝ) ^ k)
    (hcomp_card : Nat.card (ConnectedComponents {y : Fin 4 → ℝ | eval y R ≠ 0}) ≤ A_nat * D ^ k)
    (hcell_pt : ∀ c : ConnectedComponents {y : Fin 4 → ℝ | eval y R ≠ 0},
      let _ := Classical.decPred fun p : Fin 4 → ℝ ↦
        ∃ hp : eval p R ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
      (((P_sub.image c2ToR4).filter fun p ↦ ∃ hp : eval p R ≠ 0,
        ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤
        C₁ * ((P_sub.image c2ToR4).card : ℝ) / (D : ℝ) ^ k)
    (hcross : ∀ γ ∈ 𝒞_sub,
      ({c : ConnectedComponents {y : Fin 4 → ℝ | eval y R ≠ 0} |
        ∃ y ∈ S_curve γ, ∃ hy : eval y R ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard ≤
        B_nat * D ^ r) :
    (curvePointIncidences (P_sub.filter fun p ↦ eval (c2ToR4 p) R ≠ 0) 𝒞_sub : ℝ) ≤
      3 * C₁ ^ (2 / 3 + ε) * (A_nat : ℝ) ^ (1 / 3 : ℝ) * (B_nat : ℝ) ^ (2 / 3 : ℝ) *
        (D : ℝ) ^ ((k : ℝ) / 3 + 2 * (r : ℝ) / 3 - (k : ℝ) * (2 / 3 + ε)) * C *
        ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
      (cfg.P.card : ℝ) + (B_nat : ℝ) * (D : ℝ) ^ r * (cfg.𝒞.card : ℝ) := by
  classical
  let U := {y : Fin 4 → ℝ | eval y R ≠ 0}
  have _ : Finite (ConnectedComponents U) :=
    PaperLib.MvPolynomial.finite_connectedComponents_eval_ne_zero R
  let _ : Fintype (ConnectedComponents U) := Fintype.ofFinite (ConnectedComponents U)
  let P_cell := P_sub.filter fun p ↦ eval (c2ToR4 p) R ≠ 0
  let P_c : ConnectedComponents U → Finset (Fin 2 → ℂ) := fun c ↦
    P_sub.filter fun p ↦ ∃ hp : eval (c2ToR4 p) R ≠ 0, ConnectedComponents.mk ⟨c2ToR4 p, hp⟩ = c
  let 𝒞_c : ConnectedComponents U → Finset (Set (Fin 2 → ℂ)) := fun c ↦
    𝒞_sub.filter fun γ ↦ ∃ y ∈ S_curve γ, ∃ hy : eval y R ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ConnectedComponents U)) P_c :=
    fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.2.symm.trans (Finset.mem_filter.mp hp₂).2.2)
  have hbi : (Finset.univ : Finset (ConnectedComponents U)).biUnion P_c = P_cell := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_c, P_cell, Finset.mem_filter]
    exact ⟨fun ⟨_, hpP, hpR, _⟩ ↦ ⟨hpP, hpR⟩,
      fun ⟨hpP, hpR⟩ ↦ ⟨ConnectedComponents.mk ⟨c2ToR4 p, hpR⟩, hpP, hpR, rfl⟩⟩
  have hinc_le : curvePointIncidences P_cell 𝒞_sub ≤
      ∑ c : ConnectedComponents U, curvePointIncidences (P_c c) (𝒞_c c) := by
    rw [curvePointIncidences_eq_sum_points P_cell 𝒞_sub, ← hbi, Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [curvePointIncidences_eq_sum_points]; refine Finset.sum_le_sum fun p hp ↦
      Finset.card_le_card fun γ hγ ↦ ?_
    rw [Finset.mem_filter] at hγ hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hγ.1, c2ToR4 p, hS_mem p hp.1 γ hγ.1 hγ.2, hp.2.1, hp.2.2⟩, hγ.2⟩
  have hsum_Pc : ∑ c : ConnectedComponents U, (P_c c).card ≤ cfg.P.card := by
    rw [← Finset.card_biUnion hdisj, hbi]
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans hP_sub)
  have hPc_ub : ∀ c, ((P_c c).card : ℝ) ≤ C₁ * (cfg.P.card : ℝ) / (D : ℝ) ^ k := fun c ↦ by
    have himg : (P_c c).image c2ToR4 = (P_sub.image c2ToR4).filter fun x ↦
        ∃ hx : eval x R ≠ 0, ConnectedComponents.mk ⟨x, hx⟩ = c := by
      ext x; simp only [P_c, Finset.mem_image, Finset.mem_filter]
      exact ⟨by rintro ⟨p, ⟨hpS, hpc⟩, rfl⟩; exact ⟨⟨p, hpS, rfl⟩, hpc⟩,
        by rintro ⟨⟨p, hpS, rfl⟩, hxc⟩; exact ⟨p, ⟨hpS, hxc⟩, rfl⟩⟩
    have h0 : ((P_c c).card : ℝ) ≤ C₁ * ((P_sub.image c2ToR4).card : ℝ) / (D : ℝ) ^ k := by
      rw [← Finset.card_image_of_injective _ c2ToR4.injective, himg]; convert hcell_pt c
    exact h0.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card hP_sub))
      (by linarith)) (by positivity))
  have hP_c_lt : ∀ c, (P_c c).card < cfg.P.card := fun c ↦ by
    have hdiv : C₁ / (D : ℝ) ^ k ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    have hle := hPc_ub c; rw [mul_div_right_comm] at hle
    have hP_pos_r : (0 : ℝ) < cfg.P.card := by exact_mod_cast cfg.hP_pos
    have h1 : ((P_c c).card : ℝ) ≤ (cfg.P.card : ℝ) / 2 :=
      hle.trans ((mul_le_mul_of_nonneg_right hdiv hP_pos_r.le).trans_eq (by ring))
    exact_mod_cast (by linarith : ((P_c c).card : ℝ) < cfg.P.card)
  have hsum_𝒞c_nat : ∑ c : ConnectedComponents U, (𝒞_c c).card ≤ B_nat * D ^ r * cfg.𝒞.card := by
    have hswap : ∑ c : ConnectedComponents U, (𝒞_c c).card =
        ∑ γ ∈ 𝒞_sub, (Finset.univ.filter fun c : ConnectedComponents U ↦ γ ∈ 𝒞_c c).card := by
      conv_lhs => arg 2; ext c; rw [Finset.card_filter]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun c _ ↦ by simp [𝒞_c, hγ]
    rw [hswap]; refine (Finset.sum_le_sum fun γ hγ ↦ ?_).trans (by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card h𝒞_sub))
    have hset : (Finset.univ.filter fun c : ConnectedComponents U ↦ γ ∈ 𝒞_c c :
        Set (ConnectedComponents U)) = {c : ConnectedComponents U | ∃ y ∈ S_curve γ,
          ∃ hy : eval y R ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c} := by ext c; simp [𝒞_c, hγ]
    simpa [← Set.ncard_coe_finset, hset] using hcross γ hγ
  exact partition_cells_ih_bound cfg P_cell 𝒞_sub P_c 𝒞_c
    (fun c ↦ (Finset.filter_subset _ _).trans hP_sub)
    (fun c ↦ (Finset.filter_subset _ _).trans h𝒞_sub) hP_c_lt hinc_le hsum_Pc hD
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith)
    (by exact_mod_cast (by rw [← Nat.card_eq_fintype_card]; exact hcomp_card :
      Fintype.card (ConnectedComponents U) ≤ A_nat * D ^ k))
    hPc_ub (by exact_mod_cast hsum_𝒞c_nat)

end SharedCellSum

/-! ### 3. Incidence Bound on One- and Zero-Dimensional Varieties -/

section LowDimVarietyIncidences

private lemma card_incidences_varietyDim_le_one {d : ℕ}
    (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ)))
    (h𝒞 : ∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℂ d γ)
    (P_sub : Finset (Fin 2 → ℂ)) (hP_sub : P_sub ⊆ P)
    (W : Set (Fin 4 → ℂ)) (hW_aff : IsAffineVariety ℂ W)
    (hW_irr : @IsIrreducible (Fin 4 → ℂ) (affineZariskiTopology ℂ (Fin 4)) W)
    (hW_dim : varietyDim ℂ W ≤ 1)
    (hPW : ∀ p ∈ P_sub, (fun i : Fin 4 ↦ (c2ToR4 p i : ℂ)) ∈ W) :
    (curvePointIncidences P_sub 𝒞 : ℝ) ≤
      (P.card : ℝ) + ((d : ℝ) ^ 2 + (d : ℝ) * (varietyDegree ℂ W : ℝ) + 1) * (𝒞.card : ℝ) := by
  classical
  let ι : (Fin 2 → ℂ) → (Fin 4 → ℂ) := fun p i ↦ (c2ToR4 p i : ℂ)
  rcases Nat.eq_zero_or_pos (varietyDim ℂ W) with hW0 | hW1
  · obtain ⟨x₀, hx₀⟩ := exists_eq_singleton_of_varietyDim_eq_zero hW_aff hW_irr hW0
    have hP_le : P_sub.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq ↦
      ofReal_c2ToR4_injective ((Set.mem_singleton_iff.mp (hx₀ ▸ hPW p hp)).trans
        (Set.mem_singleton_iff.mp (hx₀ ▸ hPW q hq)).symm)
    have hinc_real : (curvePointIncidences P_sub 𝒞 : ℝ) ≤ 𝒞.card := by
      exact_mod_cast (curvePointIncidences_le_card_mul_card P_sub 𝒞).trans (by nlinarith)
    have _ : 0 ≤ (P.card : ℝ) + ((d : ℝ) ^ 2 + d * (varietyDegree ℂ W : ℝ)) * 𝒞.card := by
      positivity
    linarith
  have hW_eq1 : varietyDim ℂ W = 1 := by omega
  by_cases hP_small : P_sub.card ≤ d ^ 2
  · have hinc_real : (curvePointIncidences P_sub 𝒞 : ℝ) ≤ (d : ℝ) ^ 2 * 𝒞.card := by
      exact_mod_cast (curvePointIncidences_le_card_mul_card P_sub 𝒞).trans
        (Nat.mul_le_mul_right _ hP_small)
    have _ : 0 ≤ (P.card : ℝ) + ((d : ℝ) * (varietyDegree ℂ W : ℝ) + 1) * 𝒞.card := by positivity
    linarith
  let 𝒞_full := 𝒞.filter fun γ ↦ ∀ p ∈ P_sub, p ∈ γ; let 𝒞_other := 𝒞 \ 𝒞_full
  have h𝒞_union : 𝒞 = 𝒞_full ∪ 𝒞_other :=
    (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have hfull_card : 𝒞_full.card ≤ 1 := by
    by_contra hgt
    obtain ⟨A, hAP, hAcard⟩ := Finset.exists_subset_card_eq (by omega : d ^ 2 + 1 ≤ P_sub.card)
    obtain ⟨B, hB𝒞, hBcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ 𝒞_full.card by omega)
    exact not_hasBipartiteSubgraph_of_irred_curves d P 𝒞 h𝒞 ⟨A, B, hAP.trans hP_sub,
      hB𝒞.trans (Finset.filter_subset _ _), hAcard, hBcard,
      fun p hp γ hγ ↦ (Finset.mem_filter.mp (hB𝒞 hγ)).2 p (hAP hp)⟩
  have hfull_inc : (curvePointIncidences P_sub 𝒞_full : ℝ) ≤ P.card := Nat.cast_le.mpr
    ((curvePointIncidences_le_card_mul_card P_sub 𝒞_full).trans
      ((Nat.mul_le_mul_left _ hfull_card).trans (by simpa using Finset.card_le_card hP_sub)))
  let substC2R4 : Fin 2 → MvPolynomial (Fin 4) ℂ :=
    ![X 0 + C Complex.I * X 1, X 2 + C Complex.I * X 3]
  have hsub_deg : ∀ j : Fin 2, (substC2R4 j).totalDegree ≤ 1 := fun j ↦ by
    fin_cases j <;> exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (MvPolynomial.totalDegree_X _).le ((MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])))
  have hother_per : ∀ γ ∈ 𝒞_other, (P_sub.filter fun p ↦ p ∈ γ).card ≤ d * varietyDegree ℂ W :=
    fun γ hγ ↦ by
      obtain ⟨hγ𝒞, hγ_nfull⟩ := Finset.mem_sdiff.mp hγ
      have hex_out : ∃ p₀ ∈ P_sub, p₀ ∉ γ := by
        by_contra hno; push Not at hno; exact hγ_nfull (Finset.mem_filter.mpr ⟨hγ𝒞, hno⟩)
      obtain ⟨p₀, hp₀_sub, hp₀_out⟩ := hex_out; obtain ⟨g, _, hg_deg, hγ_eq⟩ := h𝒞 γ hγ𝒞
      let G : MvPolynomial (Fin 4) ℂ := MvPolynomial.bind₁ substC2R4 g
      have hG_deg : G.totalDegree ≤ d :=
        ((MvPolynomial.totalDegree_bind₁_le hsub_deg g).trans (by simp)).trans hg_deg
      have heval_G (p : Fin 2 → ℂ) : MvPolynomial.eval (ι p) G = MvPolynomial.eval p g := by
        rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁,
          show (fun i : Fin 2 ↦ MvPolynomial.aeval (ι p) (substC2R4 i)) = p from funext fun i ↦ by
            fin_cases i <;> exact Complex.ext (by simp [ι, substC2R4, c2ToR4_apply])
              (by simp [ι, substC2R4, c2ToR4_apply]), MvPolynomial.aeval_eq_eval]
      let Z_γ : Set (Fin 4 → ℂ) := {x : Fin 4 → ℂ | MvPolynomial.aeval x G = 0} ∩ W
      by_cases hZ_ne : Z_γ.Nonempty
      · have hZ_prop : Z_γ ≠ W := fun heq ↦ by
          have h0 : MvPolynomial.eval (ι p₀) G = 0 := by
            simpa [Z_γ, MvPolynomial.aeval_eq_eval] using (heq.symm ▸ hPW p₀ hp₀_sub).1
          rw [heval_G] at h0; exact hp₀_out (hγ_eq ▸ (mem_zeroLocus_span_singleton g p₀).mpr h0)
        obtain ⟨hfin, hcomp, _, hcard_le⟩ := variety_hypersurface_slice
          hW_aff hW_irr (by omega) hG_deg hZ_ne hZ_prop
        obtain ⟨_, _, hcov⟩ := finite_affineZariskiIrreducibleComponents_of_isAffineVariety
          (isAffineVariety_aeval_inter hW_aff G)
        have hpt_of : ∀ U ∈ hfin.toFinset, ∃ x_U : Fin 4 → ℂ, U = {x_U} := fun U hU ↦
          let ⟨hU_aff, hU_irr, hU_dim⟩ := hcomp U (hfin.mem_toFinset.mp hU)
          exists_eq_singleton_of_varietyDim_eq_zero hU_aff hU_irr (by rw [hU_dim, hW_eq1])
        choose ptOf hptOf using hpt_of
        let pts : Finset (Fin 4 → ℂ) := hfin.toFinset.attach.image fun U ↦ ptOf U.1 U.2
        have hsub_pts : (P_sub.filter fun p ↦ p ∈ γ).image ι ⊆ pts := fun x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hp_sub, hpγ⟩ := Finset.mem_filter.mp hp
          have hxZ : ι p ∈ Z_γ := ⟨by
            change MvPolynomial.aeval (ι p) G = 0
            rw [MvPolynomial.aeval_eq_eval, heval_G]
            exact (mem_zeroLocus_span_singleton g p).mp (hγ_eq ▸ hpγ), hPW p hp_sub⟩
          dsimp only [Z_γ] at hxZ; rw [hcov] at hxZ
          obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp hxZ
          have hU_fin := hfin.mem_toFinset.mpr hU
          exact Finset.mem_image.mpr ⟨⟨U, hU_fin⟩, Finset.mem_attach _ _,
            (Set.mem_singleton_iff.mp (hptOf U hU_fin ▸ hxU)).symm⟩
        exact ((Finset.card_image_of_injective _ ofReal_c2ToR4_injective).symm.trans_le
          (Finset.card_le_card hsub_pts)).trans
          ((Finset.card_image_le.trans (Finset.card_attach.le)).trans hcard_le)
      · have hfilt_empty : (P_sub.filter fun p ↦ p ∈ γ) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
            let ⟨hp_sub, hpγ⟩ := Finset.mem_filter.mp hp
            hZ_ne ⟨ι p, by simpa [MvPolynomial.aeval_eq_eval, heval_G] using
              (mem_zeroLocus_span_singleton g p).mp (hγ_eq ▸ hpγ), hPW p hp_sub⟩
        rw [hfilt_empty, Finset.card_empty]; exact Nat.zero_le _
  have hother_nat : curvePointIncidences P_sub 𝒞_other ≤ (d * varietyDegree ℂ W) * 𝒞.card := by
    rw [curvePointIncidences_eq_sum_curves]
    exact (Finset.sum_le_sum hother_per).trans (by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset))
  have hother_inc : (curvePointIncidences P_sub 𝒞_other : ℝ) ≤
      d * (varietyDegree ℂ W : ℝ) * 𝒞.card := by exact_mod_cast hother_nat
  have hsplit : (curvePointIncidences P_sub 𝒞 : ℝ) ≤
      (curvePointIncidences P_sub 𝒞_full : ℝ) + (curvePointIncidences P_sub 𝒞_other : ℝ) := by
    exact_mod_cast (h𝒞_union ▸ curvePointIncidences_union_right_le P_sub 𝒞_full 𝒞_other)
  have _ := mul_nonneg (add_nonneg (sq_nonneg (d : ℝ)) zero_le_one)
    (Nat.cast_nonneg 𝒞.card); linarith

end LowDimVarietyIncidences

/-! ### 4. Two-Dimensional Variety Slicing Step -/

section SurfacePartition

private lemma surface_partition_step {d M D₄ D₂ : ℕ} {ε C C₁_2 : ℝ} (cfg : IrrCfg d M ε C)
    (hD₂ : 1 ≤ D₂) (hC₁_2 : 1 ≤ C₁_2) (hC₁_2_lt : 2 * C₁_2 ≤ (D₂ : ℝ) ^ 2)
    (hpart2 : SubspacePart 2 C₁_2) (P_S : Finset (Fin 2 → ℂ)) (hP_S_sub : P_S ⊆ cfg.P)
    (𝒞_prop : Finset (Set (Fin 2 → ℂ))) (h𝒞_prop_sub : 𝒞_prop ⊆ cfg.𝒞)
    {F : MvPolynomial (Fin 4) ℝ} (hF_deg : F.totalDegree ≤ D₄)
    (hP_S_F : ∀ p ∈ P_S, eval (c2ToR4 p) F = 0)
    (h𝒞_prop_F : ∀ γ ∈ 𝒞_prop, ∃ z ∈ γ, eval (c2ToR4 z) F ≠ 0)
    (S : Set (Fin 4 → ℂ)) (hS_aff : IsAffineVariety ℂ S)
    (hS_irr : @IsIrreducible (Fin 4 → ℂ) (affineZariskiTopology ℂ (Fin 4)) S)
    (hS_dim : varietyDim ℂ S = 2)
    (hP_S_mem : ∀ p ∈ P_S, (fun i : Fin 4 ↦ (c2ToR4 p i : ℂ)) ∈ S) :
    (curvePointIncidences P_S 𝒞_prop : ℝ) ≤
      3 * C₁_2 ^ (2 / 3 + ε) * (18 : ℝ) ^ (1 / 3 : ℝ) *
        ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ) ^
          (2 / 3 : ℝ) *
        (D₂ : ℝ) ^ (-2 * ε) * C *
        ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
      (1 + (D₂ : ℝ) * (varietyDegree ℂ S : ℝ)) * (cfg.P.card : ℝ) +
      ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) * (D₂ : ℝ) +
        (D₂ : ℝ) * (varietyDegree ℂ S : ℝ) * ((d : ℝ) ^ 2 + d + 1)) * cfg.𝒞.card := by
  classical
  obtain ⟨j₀, j₁, hj_ne, hj_alg⟩ :=
    exists_two_algIndep_coords_of_varietyDim_eq_two hS_irr hS_dim
  obtain ⟨T, hT_vars, hT_ne, hT_deg, hcomp_card, hcell_pt⟩ :=
    hpart2 {j₀, j₁} (Finset.card_pair hj_ne) (P_S.image c2ToR4) D₂ hD₂
  let P_alg := P_S.filter fun p ↦ eval (c2ToR4 p) T = 0
  have hcell_bd := connectedComponents_partition_ih_bound cfg P_S hP_S_sub 𝒞_prop h𝒞_prop_sub T
    (fun γ ↦ c2ToR4 '' γ ∩ {x : Fin 4 → ℝ | eval x F = 0})
    (fun p hp _ _ hpγ ↦ ⟨⟨p, hpγ, rfl⟩, hP_S_F p hp⟩) hD₂ (k := 2) (r := 1)
    (A_nat := 18) (B_nat := 2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄))
    hC₁_2 hC₁_2_lt
    (hcomp_card.trans (by ring_nf; exact le_rfl)) hcell_pt fun γ hγ ↦ by
      simpa only [pow_one] using ncard_connectedComponents_realTraceCurve_inter_ne_zero_le
        hD₂ (cfg.h𝒞 γ (h𝒞_prop_sub hγ)) hF_deg (h𝒞_prop_F γ hγ) T hT_deg
  rw [show (((2 : ℕ) : ℝ) / 3 + 2 * ((1 : ℕ) : ℝ) / 3 - ((2 : ℕ) : ℝ) * (2 / 3 + ε)) = -2 * ε by
      norm_num; ring, show ((18 : ℕ) : ℝ) = 18 by norm_num, pow_one] at hcell_bd
  have halg_bd : (curvePointIncidences P_alg 𝒞_prop : ℝ) ≤
      (D₂ : ℝ) * (varietyDegree ℂ S : ℝ) * cfg.P.card +
        D₂ * (varietyDegree ℂ S : ℝ) * ((d : ℝ) ^ 2 + d + 1) * cfg.𝒞.card := by
    by_cases hPal_ne : P_alg.Nonempty
    · let ι : (Fin 2 → ℂ) → (Fin 4 → ℂ) := fun p i ↦ (c2ToR4 p i : ℂ)
      let Tc := T.map (algebraMap ℝ ℂ)
      let Z : Set (Fin 4 → ℂ) := {x : Fin 4 → ℂ | MvPolynomial.aeval x Tc = 0} ∩ S
      obtain ⟨p₀, hp₀⟩ := hPal_ne; obtain ⟨hp₀_S, hp₀_T⟩ := Finset.mem_filter.mp hp₀
      have hZ_ne : Z.Nonempty := ⟨ι p₀, aeval_map_ofReal_c2ToR4_eq_zero hp₀_T, hP_S_mem p₀ hp₀_S⟩
      have hZ_prop : Z ≠ S := fun heq ↦ let ⟨s, hsS, hsT⟩ := hj_alg T hT_ne hT_vars
        hsT (by rw [← MvPolynomial.aeval_eq_eval]; exact (heq ▸ hsS).1)
      obtain ⟨hfin, hcomp, hdeg_sum, hcard_le⟩ := variety_hypersurface_slice hS_aff hS_irr
        (by omega) ((totalDegree_map_ofReal T).trans_le hT_deg) hZ_ne hZ_prop
      obtain ⟨_, _, hcov⟩ := finite_affineZariskiIrreducibleComponents_of_isAffineVariety
        (isAffineVariety_aeval_inter hS_aff Tc)
      let P_W : Set (Fin 4 → ℂ) → Finset (Fin 2 → ℂ) := fun W ↦ P_alg.filter fun p ↦ ι p ∈ W
      have hP_cov : P_alg ⊆ hfin.toFinset.biUnion P_W := fun p hp ↦ by
        obtain ⟨hpS, hpT⟩ := Finset.mem_filter.mp hp
        have hpZ : ι p ∈ Z := ⟨aeval_map_ofReal_c2ToR4_eq_zero hpT, hP_S_mem p hpS⟩
        dsimp only [Z] at hpZ; rw [hcov] at hpZ
        obtain ⟨W, hW, hpW⟩ := Set.mem_iUnion₂.mp hpZ
        exact Finset.mem_biUnion.mpr
          ⟨W, hfin.mem_toFinset.mpr hW, Finset.mem_filter.mpr ⟨hp, hpW⟩⟩
      have hinc_alg : (curvePointIncidences P_alg 𝒞_prop : ℝ) ≤
          ∑ W ∈ hfin.toFinset, (curvePointIncidences (P_W W) cfg.𝒞 : ℝ) := by
        exact_mod_cast (curvePointIncidences_mono hP_cov h𝒞_prop_sub).trans
          (curvePointIncidences_biUnion_left_le hfin.toFinset P_W cfg.𝒞)
      have hper_W : ∀ W ∈ hfin.toFinset, (curvePointIncidences (P_W W) cfg.𝒞 : ℝ) ≤
          cfg.P.card + ((d : ℝ) ^ 2 + d * (varietyDegree ℂ W : ℝ) + 1) * cfg.𝒞.card := fun W hW ↦
        let ⟨hW_aff, hW_irr, hW_dim⟩ := hcomp W (hfin.mem_toFinset.mp hW)
        card_incidences_varietyDim_le_one cfg.P cfg.𝒞 cfg.h𝒞 (P_W W)
          ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hP_S_sub))
          W hW_aff hW_irr (by rw [hW_dim, hS_dim]) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      have hsum_deg_r : (∑ W ∈ hfin.toFinset, (varietyDegree ℂ W : ℝ)) ≤
          D₂ * varietyDegree ℂ S := by exact_mod_cast hdeg_sum
      have hcard_r : (hfin.toFinset.card : ℝ) ≤ D₂ * varietyDegree ℂ S := by
        exact_mod_cast hcard_le
      have hsum_W_eq : ∑ W ∈ hfin.toFinset, ((cfg.P.card : ℝ) +
            ((d : ℝ) ^ 2 + d * (varietyDegree ℂ W : ℝ) + 1) * cfg.𝒞.card) =
          (hfin.toFinset.card : ℝ) * cfg.P.card + ((hfin.toFinset.card : ℝ) * ((d : ℝ) ^ 2 + 1) +
            d * ∑ W ∈ hfin.toFinset, (varietyDegree ℂ W : ℝ)) * cfg.𝒞.card := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_mul, ← Finset.mul_sum]; ring
      have ht1 := mul_le_mul_of_nonneg_right hcard_r (Nat.cast_nonneg cfg.P.card)
      have ht2 := mul_le_mul_of_nonneg_right (by
        have _ := mul_le_mul_of_nonneg_right hcard_r (add_nonneg (sq_nonneg (d : ℝ)) zero_le_one)
        have _ := mul_le_mul_of_nonneg_left hsum_deg_r (Nat.cast_nonneg d); linarith :
          (hfin.toFinset.card : ℝ) * ((d : ℝ) ^ 2 + 1) +
            d * ∑ W ∈ hfin.toFinset, (varietyDegree ℂ W : ℝ) ≤
          D₂ * (varietyDegree ℂ S : ℝ) * ((d : ℝ) ^ 2 + d + 1)) (Nat.cast_nonneg cfg.𝒞.card)
      exact (hinc_alg.trans ((Finset.sum_le_sum hper_W).trans_eq hsum_W_eq)).trans
        (add_le_add ht1 ht2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hPal_ne, curvePointIncidences_empty_left,
        Nat.cast_zero]; positivity
  have hsplit := curvePointIncidences_split_eval P_S 𝒞_prop T; linarith

end SurfacePartition

/-! ### 5. Hypersurface Factor Step and Irreducible Sheffer–Szabó–Zahl Theorem -/

section IrreducibleShefferSzaboZahl

private noncomputable def mapCRRe {σ : Type*} (f : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s).re

private lemma coeff_mapCRRe {σ : Type*} (f : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (mapCRRe f).coeff m = (f.coeff m).re := by
  classical
  rw [mapCRRe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm <;> [rfl; rw [MvPolynomial.notMem_support_iff.mp hm, Complex.zero_re]]

private lemma eq_map_mapCRRe_of_conjPoly_eq {σ : Type*} {G : MvPolynomial σ ℂ}
    (hG : conjPoly G = G) : (mapCRRe G).map (algebraMap ℝ ℂ) = G := by
  ext m; have hm := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff m) hG
  rw [conjPoly_def, MvPolynomial.coeff_map] at hm; rw [MvPolynomial.coeff_map, coeff_mapCRRe]
  have him : -(G.coeff m).im = (G.coeff m).im := by simpa using congrArg Complex.im hm
  exact Complex.ext (by simp) (by simp [show (G.coeff m).im = 0 by linarith])

private lemma conjPoly_map_ofReal {n : ℕ} (T : MvPolynomial (Fin n) ℝ) :
    conjPoly (T.map (algebraMap ℝ ℂ)) = T.map (algebraMap ℝ ℂ) := by
  ext m; rw [conjPoly_def, MvPolynomial.coeff_map, MvPolynomial.coeff_map]; simp

private lemma real_irred_complex_reducible_surface_cover {D₄ : ℕ}
    {F : MvPolynomial (Fin 4) ℝ} (hF_irr : Irreducible F) (hF_deg : F.totalDegree ≤ D₄)
    (hFc_nirr : ¬ Irreducible (F.map (algebraMap ℝ ℂ)))
    {P_F : Finset (Fin 2 → ℂ)} (hP_F_ne : P_F.Nonempty)
    (hP_F : ∀ p ∈ P_F, eval (c2ToR4 p) F = 0) :
    ∃ Z : Set (Fin 4 → ℂ), IsAffineVariety ℂ Z ∧
      (∀ p ∈ P_F, (fun i : Fin 4 ↦ (c2ToR4 p i : ℂ)) ∈ Z) ∧
      ∃ hfin : (affineZariskiIrreducibleComponents Z).Finite,
        (∀ S ∈ affineZariskiIrreducibleComponents Z, IsAffineVariety ℂ S ∧
          @IsIrreducible (Fin 4 → ℂ) (affineZariskiTopology ℂ (Fin 4)) S ∧ varietyDim ℂ S = 2) ∧
        ∑ S ∈ hfin.toFinset, varietyDegree ℂ S ≤ D₄ ^ 2 ∧ hfin.toFinset.card ≤ D₄ ^ 2 := by
  let Fc : MvPolynomial (Fin 4) ℂ := F.map (algebraMap ℝ ℂ)
  have hFc_ne := map_ofReal_ne_zero hF_irr.ne_zero
  obtain ⟨H, hH_irr, hH_dvd⟩ :=
    WfDvdMonoid.exists_irreducible_factor (map_ofReal_not_isUnit hF_irr.not_isUnit) hFc_ne
  have hH_deg : H.totalDegree ≤ D₄ := by
    obtain ⟨q, hq⟩ := hH_dvd
    have hle : (H * q).totalDegree ≤ D₄ := by rw [← hq, totalDegree_map_ofReal]; exact hF_deg
    rw [MvPolynomial.totalDegree_mul_of_isDomain hH_irr.ne_zero
      (right_ne_zero_of_mul (hq ▸ hFc_ne))] at hle; omega
  have hnot_assoc : ¬ Associated H (conjPoly H) := fun ⟨u, hu⟩ ↦ by
    let u₀ : ℂ := (u : MvPolynomial (Fin 4) ℂ).coeff 0
    have huC : (u : MvPolynomial (Fin 4) ℂ) = MvPolynomial.C u₀ :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.isUnit_iff_totalDegree_eq_zero u.isUnit.ne_zero).mp u.isUnit)
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hH_irr.ne_zero
    let c₀ := H.coeff m₀; have hc₀ : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
    let G := MvPolynomial.C c₀⁻¹ * H
    have hGm₀ : G.coeff m₀ = 1 := by simp [G, c₀, inv_mul_cancel₀ hc₀]
    have hH_eq : H = MvPolynomial.C c₀ * G := by
      simp [G, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc₀]
    have hG_conj_eq : conjPoly G = MvPolynomial.C (star c₀⁻¹ * u₀ * c₀) * G := by
      change conjPoly (MvPolynomial.C c₀⁻¹ * H) = _
      rw [conjPoly_mul, conjPoly_def (MvPolynomial.C c₀⁻¹), MvPolynomial.map_C, ← hu]
      conv_lhs => rw [huC, hH_eq]
      rw [show (starRingEnd ℂ) c₀⁻¹ = star c₀⁻¹ from rfl]; simp only [MvPolynomial.C_mul]; ring
    have h1 : (1 : ℂ) = star c₀⁻¹ * u₀ * c₀ := by
      have hm := congrArg (fun q : MvPolynomial (Fin 4) ℂ ↦ q.coeff m₀) hG_conj_eq
      rwa [conjPoly_def, MvPolynomial.coeff_map, hGm₀, map_one, MvPolynomial.coeff_C_mul,
        hGm₀, mul_one] at hm
    have hG_conj : conjPoly G = G := by rw [hG_conj_eq, ← h1, map_one, one_mul]
    obtain ⟨W, hW⟩ := (associated_unit_mul_left H (MvPolynomial.C c₀⁻¹)
      (IsUnit.map MvPolynomial.C (IsUnit.mk0 c₀⁻¹ (inv_ne_zero hc₀)))).dvd_iff_dvd_left.mpr
        hH_dvd
    have hW_conj : conjPoly W = W := by
      have hcW := congrArg conjPoly hW; rw [conjPoly_map_ofReal, conjPoly_mul, hG_conj] at hcW
      exact mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr (inv_ne_zero hc₀))
        hH_irr.ne_zero) (hcW.symm.trans hW)
    have hF_eq : F = mapCRRe G * mapCRRe W := MvPolynomial.map_injective _
      (algebraMap ℝ ℂ).injective (by rw [map_mul, eq_map_mapCRRe_of_conjPoly_eq hG_conj,
        eq_map_mapCRRe_of_conjPoly_eq hW_conj, ← hW])
    rcases hF_irr.isUnit_or_isUnit hF_eq with hGu | hWu
    · exact hH_irr.not_isUnit (isUnit_of_mul_isUnit_right
        (eq_map_mapCRRe_of_conjPoly_eq hG_conj ▸ hGu.map (MvPolynomial.map (algebraMap ℝ ℂ))))
    · have hWuC : IsUnit W :=
        eq_map_mapCRRe_of_conjPoly_eq hW_conj ▸ hWu.map (MvPolynomial.map (algebraMap ℝ ℂ))
      exact hFc_nirr (Associated.irreducible ⟨((IsUnit.map MvPolynomial.C
        (IsUnit.mk0 c₀⁻¹ (inv_ne_zero hc₀))).mul hWuC).unit,
        by rw [IsUnit.unit_spec, hW]; ring⟩ hH_irr)
  have hHc_irr : Irreducible (conjPoly H) := irreducible_conjPoly_iff.mpr hH_irr
  have hHc_dvd : conjPoly H ∣ Fc := let ⟨q, hq⟩ := hH_dvd; ⟨conjPoly q, by
    have h := congrArg conjPoly hq; rwa [conjPoly_map_ofReal, conjPoly_mul] at h⟩
  obtain ⟨q₀, hq₀⟩ := hH_dvd
  obtain ⟨W, hW_eq⟩ : conjPoly H ∣ q₀ := ((irreducible_iff_prime.mp hHc_irr).dvd_or_dvd
    (hq₀ ▸ hHc_dvd)).resolve_left fun hHcH ↦ hnot_assoc ((irreducible_iff_prime.mp
      hHc_irr).associated_of_dvd (irreducible_iff_prime.mp hH_irr) hHcH).symm
  have hFc_fac : Fc = (H * conjPoly H) * W := by dsimp only [Fc]; rw [hq₀, hW_eq]; ring
  have hHHc_conj : conjPoly (H * conjPoly H) = H * conjPoly H := by
    rw [conjPoly_mul, conjPoly_conjPoly, mul_comm]
  have hW_conj : conjPoly W = W := by
    have hcW := congrArg conjPoly hFc_fac
    rw [conjPoly_map_ofReal, conjPoly_mul, hHHc_conj] at hcW
    exact mul_left_cancel₀ (mul_ne_zero hH_irr.ne_zero hHc_irr.ne_zero) (hcW.symm.trans hFc_fac)
  have hF_eq : F = mapCRRe (H * conjPoly H) * mapCRRe W := MvPolynomial.map_injective _
    (algebraMap ℝ ℂ).injective (by rw [map_mul, eq_map_mapCRRe_of_conjPoly_eq hHHc_conj,
      eq_map_mapCRRe_of_conjPoly_eq hW_conj, ← hFc_fac])
  have hHHc_nu : ¬ IsUnit (mapCRRe (H * conjPoly H)) := fun hu ↦
    hH_irr.not_isUnit (isUnit_of_mul_isUnit_left (eq_map_mapCRRe_of_conjPoly_eq hHHc_conj ▸
      hu.map (MvPolynomial.map (algebraMap ℝ ℂ))))
  have hWu : IsUnit W := eq_map_mapCRRe_of_conjPoly_eq hW_conj ▸ ((hF_irr.isUnit_or_isUnit
    hF_eq).resolve_left hHHc_nu).map (MvPolynomial.map (algebraMap ℝ ℂ))
  let ι : (Fin 2 → ℂ) → (Fin 4 → ℂ) := fun p i ↦ (c2ToR4 p i : ℂ)
  let V_H := MvPolynomial.zeroLocus ℂ (Ideal.span {H})
  let Z : Set (Fin 4 → ℂ) := {x : Fin 4 → ℂ | MvPolynomial.aeval x (conjPoly H) = 0} ∩ V_H
  have hP_Z : ∀ p ∈ P_F, ι p ∈ Z := fun p hp ↦ by
    have hF0 : MvPolynomial.eval (ι p) Fc = 0 := by
      rw [eval_ofReal_comp, hP_F p hp, Complex.ofReal_zero]
    rw [hFc_fac, map_mul, map_mul] at hF0
    have hp0 := (mul_eq_zero.mp hF0).resolve_right (hWu.map (MvPolynomial.eval (ι p))).ne_zero
    have hcev : MvPolynomial.eval (ι p) (conjPoly H) = star (MvPolynomial.eval (ι p) H) := by
      rw [eval_conjPoly, show star ∘ ι p = ι p from _root_.funext fun i ↦ by simp [ι]]
    have hH0 : MvPolynomial.eval (ι p) H = 0 :=
      (mul_eq_zero.mp hp0).elim id fun h ↦ by rwa [hcev, star_eq_zero] at h
    exact ⟨by change MvPolynomial.aeval (ι p) (conjPoly H) = 0; rw [MvPolynomial.aeval_eq_eval,
      hcev, hH0, star_zero], (mem_zeroLocus_span_singleton H (ι p)).mpr hH0⟩
  obtain ⟨p₀, hp₀⟩ := hP_F_ne
  obtain ⟨hVH_aff, hVH_irr, hVH_dim, hVH_deg⟩ :=
    varietyDim_zeroLocus_singleton_eq_pred (n := 4) (by omega) hH_irr ⟨ι p₀, (hP_Z p₀ hp₀).2⟩
  have hZ_prop : Z ≠ V_H := fun heq ↦ by
    have hmem : conjPoly H ∈ MvPolynomial.vanishingIdeal ℂ V_H := fun x hx ↦ (heq.symm ▸ hx).1
    have _ := (Ideal.span_singleton_prime hH_irr.ne_zero).mpr (irreducible_iff_prime.mp hH_irr)
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus, Ideal.mem_span_singleton] at hmem
    exact hnot_assoc ((irreducible_iff_prime.mp hH_irr).associated_of_dvd
      (irreducible_iff_prime.mp hHc_irr) hmem)
  obtain ⟨hfin, hcomp, hdeg_sum, hcard_le⟩ := variety_hypersurface_slice hVH_aff hVH_irr
    (by rw [hVH_dim]; omega) ((totalDegree_conjPoly H).le.trans hH_deg) ⟨ι p₀, hP_Z p₀ hp₀⟩
    hZ_prop
  have hD4_le : D₄ * varietyDegree ℂ V_H ≤ D₄ ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left D₄ (hVH_deg.trans hH_deg)
  refine ⟨Z, isAffineVariety_aeval_inter hVH_aff (conjPoly H), hP_Z, hfin,
    fun S hS ↦ let ⟨ha, hi, hd⟩ := hcomp S hS; ⟨ha, hi, by rw [hd, hVH_dim]⟩,
    hdeg_sum.trans hD4_le, hcard_le.trans hD4_le⟩

private lemma sum_surface_partition_step {d M D₄ D₂ : ℕ} {ε C C₁_2 : ℝ} (cfg : IrrCfg d M ε C)
    (hD₂ : 1 ≤ D₂) (hC₁_2 : 1 ≤ C₁_2) (hC₁_2_lt : 2 * C₁_2 ≤ (D₂ : ℝ) ^ 2)
    (hpart2 : SubspacePart 2 C₁_2) (P_base : Finset (Fin 2 → ℂ)) (hP_base_sub : P_base ⊆ cfg.P)
    (𝒞_prop : Finset (Set (Fin 2 → ℂ))) (h𝒞_prop_sub : 𝒞_prop ⊆ cfg.𝒞)
    {F : MvPolynomial (Fin 4) ℝ} (hF_deg : F.totalDegree ≤ D₄)
    (hP_base_F : ∀ p ∈ P_base, eval (c2ToR4 p) F = 0)
    (h𝒞_prop_F : ∀ γ ∈ 𝒞_prop, ∃ z ∈ γ, eval (c2ToR4 z) F ≠ 0)
    (Z : Set (Fin 4 → ℂ)) (hZ_aff : IsAffineVariety ℂ Z)
    (hP_base_Z : ∀ p ∈ P_base, (fun i : Fin 4 ↦ (c2ToR4 p i : ℂ)) ∈ Z)
    (hfin : (affineZariskiIrreducibleComponents Z).Finite)
    (hcomp : ∀ S ∈ affineZariskiIrreducibleComponents Z, IsAffineVariety ℂ S ∧
      @IsIrreducible (Fin 4 → ℂ) (affineZariskiTopology ℂ (Fin 4)) S ∧ varietyDim ℂ S = 2)
    {M₂ : ℕ} (hdeg_sum : ∑ S ∈ hfin.toFinset, varietyDegree ℂ S ≤ M₂)
    (hcard_le : hfin.toFinset.card ≤ M₂) :
    (curvePointIncidences P_base 𝒞_prop : ℝ) ≤
      (M₂ : ℝ) * (3 * C₁_2 ^ (2 / 3 + ε) * (18 : ℝ) ^ (1 / 3 : ℝ) *
        ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ) ^
          (2 / 3 : ℝ) *
        (D₂ : ℝ) ^ (-2 * ε)) * C *
        ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
      ((M₂ : ℝ) + (D₂ : ℝ) * (M₂ : ℝ)) * (cfg.P.card : ℝ) +
      ((M₂ : ℝ) *
          ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) * (D₂ : ℝ)) +
        (D₂ : ℝ) * (M₂ : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) * (cfg.𝒞.card : ℝ) := by
  classical
  let ι : (Fin 2 → ℂ) → (Fin 4 → ℂ) := fun p i ↦ (c2ToR4 p i : ℂ)
  obtain ⟨_, _, hcov⟩ := finite_affineZariskiIrreducibleComponents_of_isAffineVariety hZ_aff
  let P_S : Set (Fin 4 → ℂ) → Finset (Fin 2 → ℂ) := fun S ↦ P_base.filter fun p ↦ ι p ∈ S
  have hinc_le : (curvePointIncidences P_base 𝒞_prop : ℝ) ≤
      ∑ S ∈ hfin.toFinset, (curvePointIncidences (P_S S) 𝒞_prop : ℝ) := by
    have hsub : P_base ⊆ hfin.toFinset.biUnion P_S := fun p hp ↦ by
      have hpZ : ι p ∈ Z := hP_base_Z p hp; rw [hcov] at hpZ
      obtain ⟨S, hS, hpS⟩ := Set.mem_iUnion₂.mp hpZ
      exact Finset.mem_biUnion.mpr
        ⟨S, hfin.mem_toFinset.mpr hS, Finset.mem_filter.mpr ⟨hp, hpS⟩⟩
    exact_mod_cast (curvePointIncidences_mono hsub Finset.Subset.rfl).trans
      (curvePointIncidences_biUnion_left_le hfin.toFinset P_S 𝒞_prop)
  let B₃ : ℝ := ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ)
  let δ₂ : ℝ :=
    3 * C₁_2 ^ (2 / 3 + ε) * (18 : ℝ) ^ (1 / 3 : ℝ) * B₃ ^ (2 / 3 : ℝ) * (D₂ : ℝ) ^ (-2 * ε)
  have hper_S : ∀ S ∈ hfin.toFinset, (curvePointIncidences (P_S S) 𝒞_prop : ℝ) ≤
      δ₂ * C * ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
        (1 + D₂ * (varietyDegree ℂ S : ℝ)) * cfg.P.card +
        (B₃ * D₂ + D₂ * (varietyDegree ℂ S : ℝ) * ((d : ℝ) ^ 2 + d + 1)) * cfg.𝒞.card :=
    fun S hS ↦ let ⟨hS_aff, hS_irr, hS_dim⟩ := hcomp S (hfin.mem_toFinset.mp hS)
    surface_partition_step cfg hD₂ hC₁_2 hC₁_2_lt hpart2 (P_S S)
      ((Finset.filter_subset _ _).trans hP_base_sub) 𝒞_prop h𝒞_prop_sub hF_deg
      (fun p hp ↦ hP_base_F p (Finset.mem_filter.mp hp).1) h𝒞_prop_F S hS_aff hS_irr hS_dim
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hsum_deg_r : (∑ S ∈ hfin.toFinset, (varietyDegree ℂ S : ℝ)) ≤ M₂ := by
    exact_mod_cast hdeg_sum
  have hcard_r : (hfin.toFinset.card : ℝ) ≤ M₂ := by exact_mod_cast hcard_le
  have hsum_S_eq : ∑ S ∈ hfin.toFinset, (δ₂ * C * ((cfg.P.card : ℝ) ^ (2 / 3 + ε) *
        (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) + (1 + D₂ * (varietyDegree ℂ S : ℝ)) * cfg.P.card +
        (B₃ * D₂ + D₂ * (varietyDegree ℂ S : ℝ) * ((d : ℝ) ^ 2 + d + 1)) * cfg.𝒞.card) =
      (hfin.toFinset.card : ℝ) * δ₂ * C *
        ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
        ((hfin.toFinset.card : ℝ) + D₂ * ∑ S ∈ hfin.toFinset, (varietyDegree ℂ S : ℝ)) *
          cfg.P.card + ((hfin.toFinset.card : ℝ) * (B₃ * D₂) + D₂ *
          (∑ S ∈ hfin.toFinset, (varietyDegree ℂ S : ℝ)) * ((d : ℝ) ^ 2 + d + 1)) *
          cfg.𝒞.card := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hrpow_nn : 0 ≤ (cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have ht1 : (hfin.toFinset.card : ℝ) * δ₂ * C *
      ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) ≤
      M₂ * δ₂ * C * ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard_r (by positivity)) cfg.hC_pos.le) hrpow_nn
  have ht2 := mul_le_mul_of_nonneg_right (add_le_add hcard_r
    (mul_le_mul_of_nonneg_left hsum_deg_r (Nat.cast_nonneg D₂))) (Nat.cast_nonneg cfg.P.card)
  have ht3 := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hcard_r
    (by positivity : 0 ≤ B₃ * D₂)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      hsum_deg_r (Nat.cast_nonneg D₂)) (by positivity : 0 ≤ (d : ℝ) ^ 2 + d + 1)))
    (Nat.cast_nonneg cfg.𝒞.card)
  exact (hinc_le.trans ((Finset.sum_le_sum hper_S).trans_eq hsum_S_eq)).trans
    (add_le_add (add_le_add ht1 ht2) ht3)

private lemma factors_deg_card_le {σ K : Type*} [Field K] {Q : MvPolynomial σ K} {D : ℕ}
    (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D) :
    let fac := UniqueFactorizationMonoid.factors Q
    Associated fac.prod Q ∧
      (∀ F ∈ fac, Irreducible F ∧ F ≠ 0 ∧ 1 ≤ F.totalDegree ∧ F.totalDegree ≤ D) ∧
      fac.card ≤ D := by
  intro fac
  have hassoc := UniqueFactorizationMonoid.factors_prod hQ_ne
  have hfac_irr : ∀ F ∈ fac, Irreducible F ∧ F ≠ 0 ∧ 1 ≤ F.totalDegree := fun F hF ↦ by
    have hi := UniqueFactorizationMonoid.irreducible_of_factor F hF
    refine ⟨hi, hi.ne_zero, ?_⟩; by_contra h0; exact hi.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hi.ne_zero).mpr (by omega))
  have hsum_deg : (fac.map MvPolynomial.totalDegree).sum ≤ D := by
    rw [← totalDegree_multiset_prod fun F hF ↦ (hfac_irr F hF).2.1]
    exact (totalDegree_eq_of_associated hassoc).trans_le hQ_deg
  exact ⟨hassoc, fun F hF ↦ let ⟨hi, h0, hd⟩ := hfac_irr F hF
    ⟨hi, h0, hd, (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hF)).trans hsum_deg⟩,
    (by simp : fac.card = (fac.map fun _ ↦ 1).sum).symm ▸
      (Multiset.sum_map_le_sum_map _ _ fun F hF ↦ (hfac_irr F hF).2.2).trans hsum_deg⟩

private lemma hypersurface_factor_step {d M D₄ D₃ D₂ : ℕ} {ε C C₁_3 C₁_2 : ℝ}
    (cfg : IrrCfg d M ε C) (hD₃ : 1 ≤ D₃) (hD₂ : 1 ≤ D₂)
    (hC₁_3 : 1 ≤ C₁_3) (hC₁_3_lt : 2 * C₁_3 ≤ (D₃ : ℝ) ^ 3) (hpart3 : SubspacePart 3 C₁_3)
    (hC₁_2 : 1 ≤ C₁_2) (hC₁_2_lt : 2 * C₁_2 ≤ (D₂ : ℝ) ^ 2) (hpart2 : SubspacePart 2 C₁_2)
    (P_F : Finset (Fin 2 → ℂ)) (hP_F_sub : P_F ⊆ cfg.P)
    {F : MvPolynomial (Fin 4) ℝ} (hF_irr : Irreducible F) (hF_deg : F.totalDegree ≤ D₄)
    (hP_F : ∀ p ∈ P_F, eval (c2ToR4 p) F = 0) :
    (curvePointIncidences P_F cfg.𝒞 : ℝ) ≤
      (3 * C₁_3 ^ (2 / 3 + ε) * (54 : ℝ) ^ (1 / 3 : ℝ) *
        ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ) ^
          (2 / 3 : ℝ) *
        (D₃ : ℝ) ^ (-1 / 3 - 3 * ε) +
      ((D₄ : ℝ) ^ 2 + (D₃ : ℝ) * (D₄ : ℝ)) *
        (3 * C₁_2 ^ (2 / 3 + ε) * (18 : ℝ) ^ (1 / 3 : ℝ) *
          ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ) ^
            (2 / 3 : ℝ) *
          (D₂ : ℝ) ^ (-2 * ε))) * C *
        ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
      (1 + ((D₄ : ℝ) ^ 2 + (D₃ : ℝ) * (D₄ : ℝ)) * (1 + (D₂ : ℝ)) +
        ((d : ℝ) * (D₄ : ℝ) + 1 + (D₄ : ℝ))) * (cfg.P.card : ℝ) +
      (((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ) * (D₃ : ℝ) +
        ((D₄ : ℝ) ^ 2 + (D₃ : ℝ) * (D₄ : ℝ)) *
          (((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ) *
              (D₂ : ℝ) +
            (D₂ : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1)) +
        (d : ℝ) * (D₄ : ℝ)) * (cfg.𝒞.card : ℝ) := by
  classical
  let 𝒞_subF := cfg.𝒞.filter fun γ ↦ ∀ z ∈ γ, eval (c2ToR4 z) F = 0
  let 𝒞_prop := cfg.𝒞 \ 𝒞_subF
  have h𝒞_union : cfg.𝒞 = 𝒞_subF ∪ 𝒞_prop :=
    (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have h𝒞_prop_F : ∀ γ ∈ 𝒞_prop, ∃ z ∈ γ, eval (c2ToR4 z) F ≠ 0 := fun γ hγ ↦ by
    by_contra hno; push Not at hno
    exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, hno⟩)
  have hsubF_bd : (curvePointIncidences P_F 𝒞_subF : ℝ) ≤
      (d * D₄ + 1 + D₄) * cfg.P.card + d * D₄ * cfg.𝒞.card := by
    have _ := card_incidences_complexCurves_subset_realHypersurface_le hF_irr.ne_zero hF_deg P_F
      𝒞_subF fun γ hγ ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hγ; ⟨cfg.h𝒞 γ h1, h2⟩
    have hPF_le : (P_F.card : ℝ) ≤ cfg.P.card := Nat.cast_le.mpr (Finset.card_le_card hP_F_sub)
    have hPF_sqrt : (P_F.card : ℝ) ^ (1 / 2 : ℝ) ≤ cfg.P.card := by
      by_cases h0 : P_F.card = 0 <;> [simp [h0]; exact (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.pos_of_ne_zero h0) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
        (by simpa using hPF_le)]
    have h𝒞s_le : (𝒞_subF.card : ℝ) ≤ cfg.𝒞.card :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have _ := mul_le_mul_of_nonneg_left hPF_sqrt (by positivity : (0 : ℝ) ≤ d * D₄)
    have _ := mul_le_mul_of_nonneg_left h𝒞s_le (by positivity : (0 : ℝ) ≤ d * D₄)
    have _ := mul_le_mul_of_nonneg_left hPF_le (Nat.cast_nonneg D₄); linarith
  let B₃ : ℝ := ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ)
  let δ₂ : ℝ :=
    3 * C₁_2 ^ (2 / 3 + ε) * (18 : ℝ) ^ (1 / 3 : ℝ) * B₃ ^ (2 / 3 : ℝ) * (D₂ : ℝ) ^ (-2 * ε)
  let δ₃ : ℝ := 3 * C₁_3 ^ (2 / 3 + ε) * (54 : ℝ) ^ (1 / 3 : ℝ) * B₃ ^ (2 / 3 : ℝ) *
    (D₃ : ℝ) ^ (-1 / 3 - 3 * ε)
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  have hδ₃_nn : 0 ≤ δ₃ := by positivity
  have hrpow_nn : 0 ≤ (cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let R_alg : ℝ := ((D₄ ^ 2 + D₃ * D₄ : ℕ) : ℝ) * δ₂ * C *
      ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
    (((D₄ ^ 2 + D₃ * D₄ : ℕ) : ℝ) + D₂ * ((D₄ ^ 2 + D₃ * D₄ : ℕ) : ℝ)) * cfg.P.card +
    (((D₄ ^ 2 + D₃ * D₄ : ℕ) : ℝ) * (B₃ * D₂) +
      D₂ * ((D₄ ^ 2 + D₃ * D₄ : ℕ) : ℝ) * ((d : ℝ) ^ 2 + d + 1)) * cfg.𝒞.card
  have hR_alg_nn : 0 ≤ R_alg := add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ₂_nn) cfg.hC_pos.le) hrpow_nn)
    (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
      (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have hR_cell_nn : 0 ≤ δ₃ * C * ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ))
      + cfg.P.card + B₃ * D₃ * cfg.𝒞.card :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hδ₃_nn cfg.hC_pos.le) hrpow_nn)
      (Nat.cast_nonneg _)) (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have hprop_bd : (curvePointIncidences P_F 𝒞_prop : ℝ) ≤
      δ₃ * C * ((cfg.P.card : ℝ) ^ (2 / 3 + ε) * (cfg.𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
        cfg.P.card + B₃ * D₃ * cfg.𝒞.card + R_alg := by
    by_cases hPF_ne : P_F.Nonempty
    · by_cases hirrC : Irreducible (F.map (algebraMap ℝ ℂ))
      · have hF_deg1 : 1 ≤ F.totalDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hF_irr.not_isUnit
          ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hF_irr.ne_zero).mpr h0)
        obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_one_le_totalDegree hF_deg1
        let J : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase i₀
        obtain ⟨R, hR_vars, hR_ne, hR_deg, hcomp_card, hcell_pt⟩ :=
          hpart3 J (by simp [J]) (P_F.image c2ToR4) D₃ hD₃
        have hRp : MvPolynomial.pderiv i₀ R = 0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars
          fun hi ↦ by have := hR_vars hi; simp [J] at this
        let P_alg := P_F.filter fun p ↦ eval (c2ToR4 p) R = 0
        have hcell_bd := connectedComponents_partition_ih_bound cfg P_F hP_F_sub 𝒞_prop
          Finset.sdiff_subset R (fun γ ↦ c2ToR4 '' γ ∩ {x : Fin 4 → ℝ | eval x F = 0})
          (fun p hp _ _ hpγ ↦ ⟨⟨p, hpγ, rfl⟩, hP_F p hp⟩) hD₃ (k := 3) (r := 1)
          (A_nat := 54)
          (B_nat := 2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄))
          hC₁_3 hC₁_3_lt
          (hcomp_card.trans (by ring_nf; exact le_rfl)) hcell_pt fun γ hγ ↦ by
            simpa only [pow_one] using ncard_connectedComponents_realTraceCurve_inter_ne_zero_le
              hD₃ (cfg.h𝒞 γ (Finset.sdiff_subset hγ)) hF_deg (h𝒞_prop_F γ hγ) R hR_deg
        rw [show (((3 : ℕ) : ℝ) / 3 + 2 * ((1 : ℕ) : ℝ) / 3 - ((3 : ℕ) : ℝ) * (2 / 3 + ε)) =
            -1 / 3 - 3 * ε by norm_num; ring,
          show ((54 : ℕ) : ℝ) = 54 by norm_num, pow_one] at hcell_bd
        have halg_bd : (curvePointIncidences P_alg 𝒞_prop : ℝ) ≤ R_alg := by
          by_cases hPal_ne : P_alg.Nonempty
          · let ι : (Fin 2 → ℂ) → (Fin 4 → ℂ) := fun p i ↦ (c2ToR4 p i : ℂ)
            let Fc := F.map (algebraMap ℝ ℂ); let Rc := R.map (algebraMap ℝ ℂ)
            let V_F := MvPolynomial.zeroLocus ℂ (Ideal.span {Fc})
            have hP_VF : ∀ p ∈ P_alg, ι p ∈ V_F := fun p hp ↦ (mem_zeroLocus_span_singleton Fc
              (ι p)).mpr (by rw [eval_ofReal_comp, hP_F p (Finset.mem_filter.mp hp).1,
                Complex.ofReal_zero])
            obtain ⟨p₀, hp₀⟩ := hPal_ne
            obtain ⟨hVF_aff, hVF_irr, hVF_dim, hVF_deg⟩ := varietyDim_zeroLocus_singleton_eq_pred
              (n := 4) (by omega) hirrC ⟨ι p₀, hP_VF p₀ hp₀⟩
            let Z : Set (Fin 4 → ℂ) := {x : Fin 4 → ℂ | MvPolynomial.aeval x Rc = 0} ∩ V_F
            have hZ_prop : Z ≠ V_F := fun heq ↦ by
              have hmem : Rc ∈ MvPolynomial.vanishingIdeal ℂ V_F := fun x hx ↦ (heq.symm ▸ hx).1
              have _ :=
                (Ideal.span_singleton_prime hirrC.ne_zero).mpr (irreducible_iff_prime.mp hirrC)
              rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus, Ideal.mem_span_singleton] at hmem
              exact hirrC.not_isUnit ((isRelPrime_complex_of_real_irred_pderiv_ne_zero hF_irr hi₀
                hR_ne hRp) dvd_rfl hmem)
            obtain ⟨hfin, hcomp, hdeg_sum, hcard_le⟩ := variety_hypersurface_slice hVF_aff hVF_irr
              (by rw [hVF_dim]; omega) ((totalDegree_map_ofReal R).trans_le hR_deg)
              ⟨ι p₀, aeval_map_ofReal_c2ToR4_eq_zero (Finset.mem_filter.mp hp₀).2, hP_VF p₀ hp₀⟩
              hZ_prop
            have hVF_deg_D₄ := hVF_deg.trans ((totalDegree_map_ofReal F).trans_le hF_deg)
            exact sum_surface_partition_step cfg hD₂ hC₁_2 hC₁_2_lt hpart2 P_alg
              ((Finset.filter_subset _ _).trans hP_F_sub) 𝒞_prop Finset.sdiff_subset hF_deg
              (fun p hp ↦ hP_F p (Finset.mem_filter.mp hp).1) h𝒞_prop_F Z
              (isAffineVariety_aeval_inter hVF_aff Rc) (fun p hp ↦
                ⟨aeval_map_ofReal_c2ToR4_eq_zero (Finset.mem_filter.mp hp).2, hP_VF p hp⟩)
              hfin (fun S hS ↦ let ⟨ha, hi, hd⟩ := hcomp S hS; ⟨ha, hi, by rw [hd, hVF_dim]⟩)
              (M₂ := D₄ ^ 2 + D₃ * D₄)
              (hdeg_sum.trans ((Nat.mul_le_mul_left D₃ hVF_deg_D₄).trans (Nat.le_add_left _ _)))
              (hcard_le.trans ((Nat.mul_le_mul_left D₃ hVF_deg_D₄).trans (Nat.le_add_left _ _)))
          · rw [Finset.not_nonempty_iff_eq_empty.mp hPal_ne, curvePointIncidences_empty_left,
              Nat.cast_zero]; exact hR_alg_nn
        have hsplit := curvePointIncidences_split_eval P_F 𝒞_prop R
        dsimp only [δ₃, δ₂, B₃, R_alg] at hcell_bd halg_bd ⊢; linarith
      · obtain ⟨Z, hZ_aff, hP_Z, hfin, hcomp, hdeg_sum, hcard_le⟩ :=
          real_irred_complex_reducible_surface_cover hF_irr hF_deg hirrC hPF_ne hP_F
        have hsum := sum_surface_partition_step cfg hD₂ hC₁_2 hC₁_2_lt hpart2 P_F hP_F_sub 𝒞_prop
          Finset.sdiff_subset hF_deg hP_F h𝒞_prop_F Z hZ_aff hP_Z hfin hcomp
          (M₂ := D₄ ^ 2 + D₃ * D₄)
          (hdeg_sum.trans (Nat.le_add_right _ _)) (hcard_le.trans (Nat.le_add_right _ _))
        dsimp only [δ₃, δ₂, B₃, R_alg] at hsum hR_cell_nn ⊢; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hPF_ne, curvePointIncidences_empty_left,
        Nat.cast_zero]; exact add_nonneg hR_cell_nn hR_alg_nn
  have hsplit : (curvePointIncidences P_F cfg.𝒞 : ℝ) ≤
      (curvePointIncidences P_F 𝒞_subF : ℝ) + (curvePointIncidences P_F 𝒞_prop : ℝ) := by
    exact_mod_cast (h𝒞_union ▸ curvePointIncidences_union_right_le P_F 𝒞_subF 𝒞_prop)
  dsimp only [δ₃, δ₂, B₃, R_alg] at hprop_bd
  rw [show ((D₄ ^ 2 + D₃ * D₄ : ℕ) : ℝ) = D₄ ^ 2 + D₃ * D₄ by push_cast; rfl] at hprop_bd
  linarith

/-- **Sheffer–Szabó–Zahl incidence bound for irreducible complex plane curves.**
For any `d, M : ℕ` and `ε > 0`, there exists `C > 0` such that every `K_{2, M}`-free finite
point set `P ⊆ ℂ²` and finite family `𝒞` of irreducible complex algebraic plane curves of degree
at most `d` satisfies `I(P, 𝒞) ≤ C · (|P|^{2/3 + ε} |𝒞|^{2/3} + |P| + |𝒞|)`. -/
theorem sheffer_szabo_zahl_complex_irr_curve_incidences_core (d M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
        (∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℂ d γ) →
        ¬ HasBipartiteSubgraph P 𝒞 2 M →
        (curvePointIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨1, one_pos, fun P 𝒞 h𝒞 _ ↦ ?_⟩
    rw [curvePointIncidences_eq_zero_of_deg_zero P 𝒞
      (fun γ hγ ↦ (h𝒞 γ hγ).isAlgebraicPlaneCurve), Nat.cast_zero]; positivity
  by_cases hM1 : M ≤ 1
  · refine ⟨1, one_pos, fun P 𝒞 _ hfree ↦ ?_⟩
    have hle : (curvePointIncidences P 𝒞 : ℝ) ≤ 𝒞.card :=
      Nat.cast_le.mpr (curvePointIncidences_le_card_curves_of_le_one P 𝒞 hM1 hfree)
    have : 0 ≤ (P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + P.card := by positivity
    linarith
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0; have hM : 2 ≤ M := by omega
  obtain ⟨C₁_4, hC₁_4, hpart4⟩ := guth_point_polynomial_partitioning 4
  obtain ⟨C₁_3, hC₁_3, hpart3⟩ := subspace_point_polynomial_partitioning 4 3 (by norm_num)
  obtain ⟨C₁_2, hC₁_2, hpart2⟩ := subspace_point_polynomial_partitioning 4 2 (by norm_num)
  let B₄ : ℝ := ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 d : ℕ) : ℝ)
  let A₄_c : ℝ := 3 * C₁_4 ^ (2 / 3 + ε) * (162 : ℝ) ^ (1 / 3 : ℝ) * B₄ ^ (2 / 3 : ℝ)
  obtain ⟨D₄, hD₄, hC₁_4_lt, hδ₄_le⟩ := exists_nat_deg_contraction (α := -4 * ε)
    (by linarith) 4 (by norm_num) A₄_c C₁_4 (1 / 4) (by norm_num)
  let B₃ : ℝ := ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D₄) : ℕ) : ℝ)
  let A₃_c : ℝ := D₄ * (3 * C₁_3 ^ (2 / 3 + ε) * (54 : ℝ) ^ (1 / 3 : ℝ) * B₃ ^ (2 / 3 : ℝ))
  obtain ⟨D₃, hD₃, hC₁_3_lt, hδ₃_le⟩ := exists_nat_deg_contraction (α := -1 / 3 - 3 * ε)
    (by linarith) 3 (by norm_num) A₃_c C₁_3 (1 / 4) (by norm_num)
  let A₂_c : ℝ := D₄ * ((D₄ : ℝ) ^ 2 + D₃ * D₄) *
    (3 * C₁_2 ^ (2 / 3 + ε) * (18 : ℝ) ^ (1 / 3 : ℝ) * B₃ ^ (2 / 3 : ℝ))
  obtain ⟨D₂, hD₂, hC₁_2_lt, hδ₂_le⟩ := exists_nat_deg_contraction (α := -2 * ε)
    (by linarith) 2 (by norm_num) A₂_c C₁_2 (1 / 4) (by norm_num)
  let A_F : ℝ := 1 + ((D₄ : ℝ) ^ 2 + D₃ * D₄) * (1 + D₂) + (d * D₄ + 1 + D₄)
  let B_F : ℝ :=
    B₃ * D₃ + ((D₄ : ℝ) ^ 2 + D₃ * D₄) * (B₃ * D₂ + D₂ * ((d : ℝ) ^ 2 + d + 1)) + d * D₄
  let A_lin : ℝ := 1 + D₄ * A_F; let B_lin : ℝ := B₄ * (D₄ : ℝ) ^ 2 + D₄ * B_F
  have hAlin_nn : 0 ≤ A_lin := by positivity
  have hBlin_nn : 0 ≤ B_lin := by positivity
  let C : ℝ := 1 + Real.sqrt ((M : ℝ) - 1) + d + 4 * (A_lin + B_lin)
  have hC_pos : 0 < C := by positivity
  have _ := Real.sqrt_nonneg ((M : ℝ) - 1); have _ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC_ge1 : 1 ≤ C := by dsimp only [C]; linarith
  have hC_sqrt : Real.sqrt ((M : ℝ) - 1) ≤ C := by dsimp only [C]; linarith
  have hC_d : (d : ℝ) ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun P 𝒞 h𝒞 hfree ↦ ?_⟩
  suffices hmain : ∀ N : ℕ, ∀ (P' : Finset (Fin 2 → ℂ)) (𝒞' : Finset (Set (Fin 2 → ℂ))),
      P'.card = N → (∀ γ ∈ 𝒞', IsIrredAlgebraicPlaneCurve ℂ d γ) →
      ¬ HasBipartiteSubgraph P' 𝒞' 2 M → (curvePointIncidences P' 𝒞' : ℝ) ≤
        C * ((P'.card : ℝ) ^ (2 / 3 + ε) * (𝒞'.card : ℝ) ^ (2 / 3 : ℝ) +
          P'.card + 𝒞'.card) from hmain P.card P 𝒞 rfl h𝒞 hfree
  intro N; induction N using Nat.strong_induction_on with
  | ind N hIH_N =>
    intro P 𝒞 hP_eq h𝒞 hfree
    have hIH : IHBound d M ε C P.card := fun P' 𝒞' hlt h𝒞' hfree' ↦
      hIH_N P'.card (hP_eq ▸ hlt) P' 𝒞' rfl h𝒞' hfree'
    have hrpow_nn : 0 ≤ (P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hP0 : P.card = 0
    · rw [Finset.card_eq_zero.mp hP0, curvePointIncidences_empty_left, Nat.cast_zero]; positivity
    by_cases h𝒞0 : 𝒞.card = 0
    · rw [Finset.card_eq_zero.mp h𝒞0, curvePointIncidences_empty_right, Nat.cast_zero]; positivity
    have hP_pos := Nat.pos_of_ne_zero hP0; have h𝒞_pos := Nat.pos_of_ne_zero h𝒞0
    by_cases hskew : P.card ^ 2 ≤ 𝒞.card ∨ 𝒞.card ^ 2 ≤ P.card
    · have hbd := skew_incidence_bound hM hε hC_sqrt hC_d hP_pos h𝒞_pos h𝒞 hfree hskew
      have _ := le_mul_of_one_le_left (Nat.cast_nonneg P.card) hC_ge1
      have _ := le_mul_of_one_le_left (Nat.cast_nonneg 𝒞.card) hC_ge1
      simp only [mul_add]; linarith
    rw [not_or] at hskew
    obtain ⟨hm_le, hn_le⟩ := middle_range_linear_le_rpow hP_pos h𝒞_pos
      (not_le.mp hskew.2) (not_le.mp hskew.1) hε
    let cfg : IrrCfg d M ε C := ⟨hM, hε, hC_pos, hC_sqrt.trans (by linarith),
      hC_d.trans (by linarith), P, hP_pos, 𝒞, h𝒞, hfree, hIH⟩
    obtain ⟨Q, hQ_ne, hQ_deg, hcomp_card, hcell_pt⟩ := hpart4 (P.image c2ToR4) D₄ hD₄
    let P_alg := P.filter fun p ↦ eval (c2ToR4 p) Q = 0
    have hcell_bd := connectedComponents_partition_ih_bound cfg P Finset.Subset.rfl 𝒞
      Finset.Subset.rfl Q (fun γ ↦ c2ToR4 '' γ) (fun p _ _ _ hpγ ↦ ⟨p, hpγ, rfl⟩) hD₄
      (k := 4) (r := 2) (A_nat := 162)
      (B_nat := 2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 d) hC₁_4
      hC₁_4_lt (hcomp_card.trans (by ring_nf; exact le_rfl)) hcell_pt fun γ hγ ↦
        ncard_connectedComponents_complexCurve_inter_ne_zero_le hD₄ (h𝒞 γ hγ) Q hQ_deg
    rw [show (((4 : ℕ) : ℝ) / 3 + 2 * ((2 : ℕ) : ℝ) / 3 - ((4 : ℕ) : ℝ) * (2 / 3 + ε)) =
        -4 * ε by norm_num; ring, show ((162 : ℕ) : ℝ) = 162 by norm_num] at hcell_bd
    let δ₃ : ℝ := 3 * C₁_3 ^ (2 / 3 + ε) * (54 : ℝ) ^ (1 / 3 : ℝ) * B₃ ^ (2 / 3 : ℝ) *
      (D₃ : ℝ) ^ (-1 / 3 - 3 * ε)
    let δ₂ : ℝ :=
      3 * C₁_2 ^ (2 / 3 + ε) * (18 : ℝ) ^ (1 / 3 : ℝ) * B₃ ^ (2 / 3 : ℝ) * (D₂ : ℝ) ^ (-2 * ε)
    let R_F : ℝ := (δ₃ + ((D₄ : ℝ) ^ 2 + D₃ * D₄) * δ₂) * C *
        ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) + A_F * P.card + B_F * 𝒞.card
    have hRF_nn : 0 ≤ R_F := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (by positivity))) hC_pos.le)
      hrpow_nn) (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
      (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    have halg_bd : (curvePointIncidences P_alg 𝒞 : ℝ) ≤ D₄ * R_F := by
      by_cases hQu : IsUnit Q
      · rw [show P_alg = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
            (hQu.map (MvPolynomial.eval (c2ToR4 p))).ne_zero (Finset.mem_filter.mp hp).2,
          curvePointIncidences_empty_left, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hRF_nn
      · classical
        obtain ⟨hassoc, hfac_irr, hfac_card⟩ := factors_deg_card_le hQ_ne hQ_deg
        let fac := UniqueFactorizationMonoid.factors Q
        let P_F : MvPolynomial (Fin 4) ℝ → Finset (Fin 2 → ℂ) :=
          fun F ↦ P_alg.filter fun p ↦ eval (c2ToR4 p) F = 0
        have hP_cov : P_alg ⊆ fac.toFinset.biUnion P_F := fun p hp ↦ by
          obtain ⟨u, hu⟩ := hassoc
          have hp0 := (mul_eq_zero.mp (by rw [← map_mul, hu]; exact (Finset.mem_filter.mp hp).2 :
            eval (c2ToR4 p) fac.prod * eval (c2ToR4 p) (u : MvPolynomial (Fin 4) ℝ) =
              0)).resolve_right (u.isUnit.map (MvPolynomial.eval (c2ToR4 p))).ne_zero
          rw [map_multiset_prod] at hp0
          obtain ⟨F, hF, hFp0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hp0)
          exact Finset.mem_biUnion.mpr
            ⟨F, Multiset.mem_toFinset.mpr hF, Finset.mem_filter.mpr ⟨hp, hFp0⟩⟩
        have hinc_alg : (curvePointIncidences P_alg 𝒞 : ℝ) ≤
            ∑ F ∈ fac.toFinset, (curvePointIncidences (P_F F) 𝒞 : ℝ) := by
          exact_mod_cast (curvePointIncidences_mono hP_cov Finset.Subset.rfl).trans
            (curvePointIncidences_biUnion_left_le fac.toFinset P_F 𝒞)
        have hper_F : ∀ F ∈ fac.toFinset, (curvePointIncidences (P_F F) 𝒞 : ℝ) ≤ R_F := fun F hF ↦
          let hFm := Multiset.mem_toFinset.mp hF
          hypersurface_factor_step cfg hD₃ hD₂ hC₁_3 hC₁_3_lt hpart3 hC₁_2 hC₁_2_lt hpart2 (P_F F)
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (hfac_irr F hFm).1
            (hfac_irr F hFm).2.2.2 (fun p hp ↦ (Finset.mem_filter.mp hp).2)
        exact hinc_alg.trans ((Finset.sum_le_sum hper_F).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Multiset.toFinset_card_le _).trans hfac_card) hRF_nn))
    have hsplit := curvePointIncidences_split_eval P 𝒞 Q
    have hcoeff_le : A₄_c * (D₄ : ℝ) ^ (-4 * ε) +
        D₄ * (δ₃ + ((D₄ : ℝ) ^ 2 + D₃ * D₄) * δ₂) ≤ 3 / 4 := by
      have h23 : D₄ * (δ₃ + ((D₄ : ℝ) ^ 2 + D₃ * D₄) * δ₂) =
          A₃_c * (D₃ : ℝ) ^ (-1 / 3 - 3 * ε) + A₂_c * (D₂ : ℝ) ^ (-2 * ε) := by
        dsimp only [A₃_c, A₂_c, δ₃, δ₂]; ring
      linarith
    have hcoeff_bd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff_le hC_pos.le) hrpow_nn
    have hlin_bd : A_lin * P.card + B_lin * 𝒞.card ≤
        (1 / 4 : ℝ) * C * ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by
      have _ := add_le_add (mul_le_mul_of_nonneg_left hm_le hAlin_nn)
        (mul_le_mul_of_nonneg_left hn_le hBlin_nn)
      have _ := mul_le_mul_of_nonneg_right (show A_lin + B_lin ≤ (1 / 4 : ℝ) * C by
        dsimp only [C]; linarith) hrpow_nn; linarith
    have hcell_bd' : (curvePointIncidences (P.filter fun p ↦ eval (c2ToR4 p) Q ≠ 0) 𝒞 : ℝ) ≤
        A₄_c * (D₄ : ℝ) ^ (-4 * ε) * C *
          ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) + P.card +
          B₄ * (D₄ : ℝ) ^ 2 * 𝒞.card := by
      dsimp only [cfg, A₄_c, B₄] at hcell_bd ⊢; exact hcell_bd
    have hcell_alg_eq : (A₄_c * (D₄ : ℝ) ^ (-4 * ε) * C *
          ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) + P.card +
          B₄ * (D₄ : ℝ) ^ 2 * 𝒞.card) + D₄ * R_F =
        (A₄_c * (D₄ : ℝ) ^ (-4 * ε) + D₄ * (δ₃ + ((D₄ : ℝ) ^ 2 + D₃ * D₄) * δ₂)) *
          C * ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) +
          (A_lin * P.card + B_lin * 𝒞.card) := by dsimp only [R_F, A_lin, B_lin]; ring
    refine hsplit.trans ((add_le_add hcell_bd' halg_bd).trans ?_)
    rw [hcell_alg_eq]; refine (add_le_add hcoeff_bd hlin_bd).trans ?_
    rw [← add_mul, show (3 / 4 : ℝ) * C + 1 / 4 * C = C by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg le_rfl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hC_pos.le

end IrreducibleShefferSzaboZahl

/-! ### 6. General Complex Plane Curves and Complexified Elekes Witness -/

section GeneralComplexCurves

private lemma exists_irreducible_components_of_isAlgebraicPlaneCurve {K : Type*} [Field K]
    {d : ℕ} {C : Set (Fin 2 → K)} (hC : IsAlgebraicPlaneCurve K d C) :
    ∃ comp : Finset (Set (Fin 2 → K)), comp.card ≤ d ∧
      (∀ γ ∈ comp, γ ⊆ C ∧ IsIrredAlgebraicPlaneCurve K d γ) ∧
      ∀ x ∈ C, ∃ γ ∈ comp, x ∈ γ := by
  classical
  rcases hC with ⟨g, hnonconst, hdeg_le, hC_eq⟩
  obtain ⟨hassoc, hu_irr, hcard⟩ :=
    factors_deg_card_le (fun h0 ↦ hnonconst ⟨0, by simpa using h0.symm⟩) hdeg_le
  let fac := UniqueFactorizationMonoid.factors g
  refine ⟨fac.toFinset.image fun u ↦ MvPolynomial.zeroLocus K (Ideal.span {u}),
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans hcard), fun γ hγ ↦ ?_,
    fun x hxC ↦ ?_⟩
  · obtain ⟨u, hu_fin, rfl⟩ := Finset.mem_image.mp hγ; have hu := Multiset.mem_toFinset.mp hu_fin
    refine ⟨fun x hx ↦ ?_, ⟨u, (hu_irr u hu).1, (hu_irr u hu).2.2.2, rfl⟩⟩
    rw [mem_zeroLocus_span_singleton] at hx; rw [hC_eq, mem_zeroLocus_span_singleton]
    obtain ⟨q, hq⟩ := dvd_trans (Multiset.dvd_prod hu) hassoc.dvd; rw [hq, map_mul, hx, zero_mul]
  · rw [hC_eq, mem_zeroLocus_span_singleton] at hxC; obtain ⟨v, hv⟩ := hassoc
    have hprod : MvPolynomial.eval x fac.prod = 0 := by
      have h := congrArg (MvPolynomial.eval x) hv; rw [hxC, map_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (v.isUnit.map (MvPolynomial.eval x)).ne_zero
    rw [map_multiset_prod] at hprod
    obtain ⟨u, hu, huy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
    exact ⟨MvPolynomial.zeroLocus K (Ideal.span {u}),
      Finset.mem_image.mpr ⟨u, Multiset.mem_toFinset.mpr hu, rfl⟩,
      (mem_zeroLocus_span_singleton u x).mpr huy⟩

private lemma exists_heavy_irreducible_reduction {K : Type*} [Field K] {d M : ℕ}
    (hM : 2 ≤ M) (P : Finset (Fin 2 → K)) (𝒞 : Finset (Set (Fin 2 → K)))
    (h𝒞 : ∀ C ∈ 𝒞, IsAlgebraicPlaneCurve K d C) (hfree : ¬ HasBipartiteSubgraph P 𝒞 2 M) :
    ∃ Γ : Finset (Set (Fin 2 → K)), (∀ γ ∈ Γ, IsIrredAlgebraicPlaneCurve K d γ) ∧
      Γ.card ≤ d * 𝒞.card ∧ ¬ HasBipartiteSubgraph P Γ 2 (d * M + 1) ∧
      curvePointIncidences P 𝒞 ≤ d * 𝒞.card + (M - 1) * curvePointIncidences P Γ := by
  classical
  let comp : Set (Fin 2 → K) → Finset (Set (Fin 2 → K)) := fun C ↦
    if h : IsAlgebraicPlaneCurve K d C then
      (exists_irreducible_components_of_isAlgebraicPlaneCurve h).choose else ∅
  have hcomp {C : Set (Fin 2 → K)} (hC : C ∈ 𝒞) : (comp C).card ≤ d ∧
      (∀ γ ∈ comp C, γ ⊆ C ∧ IsIrredAlgebraicPlaneCurve K d γ) ∧
      ∀ x ∈ C, ∃ γ ∈ comp C, x ∈ γ := by
    simp only [comp, h𝒞 C hC, ↓reduceDIte]
    exact (exists_irreducible_components_of_isAlgebraicPlaneCurve (h𝒞 C hC)).choose_spec
  let Γ := (𝒞.biUnion comp).filter fun γ ↦ 2 ≤ (P.filter fun p ↦ p ∈ γ).card
  have hparent (γ : Set (Fin 2 → K)) (hγ : γ ∈ Γ) :
      (𝒞.filter fun C ↦ γ ∈ comp C).card ≤ M - 1 := by
    obtain ⟨A, hAF, hA2⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hγ).2
    by_contra hgt
    obtain ⟨B, hBF, hBM⟩ :=
      Finset.exists_subset_card_eq (show M ≤ (𝒞.filter fun C ↦ γ ∈ comp C).card by omega)
    exact hfree ⟨A, B, hAF.trans (Finset.filter_subset _ _), hBF.trans (Finset.filter_subset _ _),
      hA2, hBM, fun p hp C hCB ↦ let ⟨hC𝒞, hγc⟩ := Finset.mem_filter.mp (hBF hCB)
        ((hcomp hC𝒞).2.1 γ hγc).1 (Finset.mem_filter.mp (hAF hp)).2⟩
  refine ⟨Γ, fun γ hγ ↦ let ⟨C, hC, hγC⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hγ).1
      ((hcomp hC).2.1 γ hγC).2, (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun C hC ↦ (hcomp hC).1).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]))), ?_, ?_⟩
  · rintro ⟨A, B, hAP, hBΓ, hA2, hBcard, hinc⟩
    let par (γ : Set (Fin 2 → K)) := if h : ∃ C ∈ 𝒞, γ ∈ comp C then h.choose else ∅
    have hpar {γ : Set (Fin 2 → K)} (hγ : γ ∈ B) : par γ ∈ 𝒞 ∧ γ ∈ comp (par γ) := by
      have hex : ∃ C ∈ 𝒞, γ ∈ comp C := Finset.mem_biUnion.mp (Finset.mem_filter.mp (hBΓ hγ)).1
      simp only [par, hex, ↓reduceDIte]; exact hex.choose_spec
    let 𝒞' := B.image par
    have h𝒞'_sub : 𝒞' ⊆ 𝒞 := Finset.image_subset_iff.mpr fun γ hγ ↦ (hpar hγ).1
    have h𝒞'_card : 𝒞'.card ≤ M - 1 := by
      by_contra hgt
      obtain ⟨B₀, hB₀, hB₀M⟩ := Finset.exists_subset_card_eq (show M ≤ 𝒞'.card by omega)
      refine hfree ⟨A, B₀, hAP, hB₀.trans h𝒞'_sub, hA2, hB₀M, fun p hp C hCB₀ ↦ ?_⟩
      obtain ⟨γ, hγB, rfl⟩ := Finset.mem_image.mp (hB₀ hCB₀)
      exact ((hcomp (hpar hγB).1).2.1 γ (hpar hγB).2).1 (hinc p hp γ hγB)
    have hB_le : B.card ≤ d * (M - 1) := (Finset.card_le_card fun γ hγB ↦ Finset.mem_biUnion.mpr
      ⟨par γ, Finset.mem_image_of_mem par hγB, (hpar hγB).2⟩).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun C hC ↦ (hcomp (h𝒞'_sub hC)).1).trans (by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          exact Nat.mul_le_mul_left d h𝒞'_card)))
    exact absurd hBcard (ne_of_lt (hB_le.trans_lt
      ((Nat.mul_le_mul_left d (Nat.sub_le M 1)).trans_lt (Nat.lt_succ_self _))))
  · have hC_split (C : Set (Fin 2 → K)) (hC : C ∈ 𝒞) : (P.filter fun p ↦ p ∈ C).card ≤
        d + ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card := by
      let f : Set (Fin 2 → K) → ℕ := fun γ ↦ (P.filter fun p ↦ p ∈ γ).card
      have hheavy_eq : (comp C).filter (fun γ ↦ 2 ≤ f γ) = Γ.filter fun γ ↦ γ ∈ comp C := by
        ext γ; simp only [Γ, f, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨⟨C, hC, h1⟩, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
      have hlight_le : ∑ γ ∈ (comp C).filter (fun γ ↦ ¬ 2 ≤ f γ), f γ ≤ d :=
        (Finset.sum_le_sum fun _ hγ ↦ Nat.lt_of_not_le
          (Finset.mem_filter.mp hγ).2 |> Nat.le_of_lt_succ).trans
          (by simpa using (Finset.card_filter_le _ _).trans (hcomp hC).1)
      have hsub_bi : P.filter (fun p ↦ p ∈ C) ⊆ (comp C).biUnion fun γ ↦ P.filter (· ∈ γ) :=
        fun p hp ↦ let ⟨hpP, hpC⟩ := Finset.mem_filter.mp hp
        let ⟨γ, hγc, hpγ⟩ := (hcomp hC).2.2 p hpC
        Finset.mem_biUnion.mpr ⟨γ, hγc, Finset.mem_filter.mpr ⟨hpP, hpγ⟩⟩
      refine (Finset.card_le_card hsub_bi).trans (Finset.card_biUnion_le.trans ?_)
      rw [← Finset.sum_filter_add_sum_filter_not (comp C) (fun γ ↦ 2 ≤ f γ) f,
        hheavy_eq, add_comm]
      exact Nat.add_le_add_right hlight_le _
    rw [curvePointIncidences_eq_sum_curves, curvePointIncidences_eq_sum_curves]
    have hswap : ∑ C ∈ 𝒞, ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card =
        ∑ γ ∈ Γ, (𝒞.filter fun C ↦ γ ∈ comp C).card * (P.filter fun p ↦ p ∈ γ).card := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine (Finset.sum_le_sum hC_split).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm, hswap]
    rw [Finset.mul_sum]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun γ hγ ↦
      Nat.mul_le_mul_right _ (hparent γ hγ)) _

private lemma combine_heavy_rpow_bound_eps {d M m n I I_Γ k : ℕ} {ε C₀ : ℝ}
    (hC₀ : 0 < C₀) (hk : k ≤ d * n) (hI_le : I ≤ d * n + (M - 1) * I_Γ)
    (hIΓ : (I_Γ : ℝ) ≤ C₀ * ((m : ℝ) ^ (2 / 3 + ε) * (k : ℝ) ^ (2 / 3 : ℝ) + m + k)) :
    (I : ℝ) ≤ ((d : ℝ) + M * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + d + 1)) *
      ((m : ℝ) ^ (2 / 3 + ε) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n) := by
  have hk_rpow : (k : ℝ) ^ (2 / 3 : ℝ) ≤ (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk) (by norm_num)).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg n))
  let S : ℝ := (m : ℝ) ^ (2 / 3 + ε) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n
  have h1 : (m : ℝ) ^ (2 / 3 + ε) * (k : ℝ) ^ (2 / 3 : ℝ) ≤
      (d : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) ^ (2 / 3 + ε) * (n : ℝ) ^ (2 / 3 : ℝ)) :=
    (mul_le_mul_of_nonneg_left hk_rpow (by positivity)).trans_eq (by ring)
  have hk_real : (k : ℝ) ≤ d * n := by exact_mod_cast hk
  have _ : (0 : ℝ) ≤ m := Nat.cast_nonneg m; have _ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (m : ℝ) ^ (2 / 3 + ε) * (k : ℝ) ^ (2 / 3 : ℝ) + m + k ≤
      ((d : ℝ) ^ (2 / 3 : ℝ) + d + 1) * S := by
    have : 0 ≤ ((d : ℝ) + 1) * ((m : ℝ) ^ (2 / 3 + ε) * (n : ℝ) ^ (2 / 3 : ℝ)) +
      ((d : ℝ) ^ (2 / 3 : ℝ) + d) * m + ((d : ℝ) ^ (2 / 3 : ℝ) + 1) * n := by positivity
    dsimp only [S]; linarith
  have hIΓ' := hIΓ.trans (mul_le_mul_of_nonneg_left h2 hC₀.le)
  have hI_cast : (I : ℝ) ≤ d * n + ((M - 1 : ℕ) : ℝ) * I_Γ := by exact_mod_cast hI_le
  have hM_mul := mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le M 1 : ((M - 1 : ℕ) : ℝ) ≤ M) (Nat.cast_nonneg I_Γ)
  have hM_IΓ : (M : ℝ) * I_Γ ≤ M * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + d + 1) * S :=
    (mul_le_mul_of_nonneg_left hIΓ' (Nat.cast_nonneg M)).trans_eq (by ring)
  have hdn_le : (d : ℝ) * n ≤ d * S := mul_le_mul_of_nonneg_left (by
    have := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) (2 / 3 + ε))
      (Real.rpow_nonneg (Nat.cast_nonneg n) (2 / 3 : ℝ))
    dsimp only [S]; linarith) (Nat.cast_nonneg d)
  exact hI_cast.trans ((add_le_add hdn_le (hM_mul.trans hM_IΓ)).trans_eq
    (by dsimp only [S]; ring))

/-- **Sheffer–Szabó–Zahl incidence bound for general complex algebraic plane curves.** -/
theorem sheffer_szabo_zahl_complex_curve_incidences_core (d M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
        (∀ γ ∈ 𝒞, IsAlgebraicPlaneCurve ℂ d γ) →
        ¬ HasBipartiteSubgraph P 𝒞 2 M →
        (curvePointIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨1, one_pos, fun P 𝒞 h𝒞 _ ↦ ?_⟩
    rw [curvePointIncidences_eq_zero_of_deg_zero P 𝒞 h𝒞, Nat.cast_zero]; positivity
  by_cases hM1 : M ≤ 1
  · refine ⟨1, one_pos, fun P 𝒞 _ hfree ↦ ?_⟩
    have hle : (curvePointIncidences P 𝒞 : ℝ) ≤ 𝒞.card :=
      Nat.cast_le.mpr (curvePointIncidences_le_card_curves_of_le_one P 𝒞 hM1 hfree)
    have : 0 ≤ (P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + P.card := by positivity
    linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    sheffer_szabo_zahl_complex_irr_curve_incidences_core d (d * M + 1) hε
  refine ⟨(d : ℝ) + (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + d + 1), by positivity,
    fun P 𝒞 h𝒞 hfree ↦ ?_⟩
  obtain ⟨Γ, hΓ_irr, hΓ_card, hΓ_free, hinc⟩ :=
    exists_heavy_irreducible_reduction (by omega) P 𝒞 h𝒞 hfree
  exact combine_heavy_rpow_bound_eps hC₀_pos hΓ_card hinc (hC₀ P Γ hΓ_irr hΓ_free)

example :
    ∃ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
      P.Nonempty ∧ P.card = 2 ∧ 𝒞.card = 1 ∧
        (∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℂ 1 γ) ∧
        ¬ HasBipartiteSubgraph P 𝒞 2 2 ∧ curvePointIncidences P 𝒞 = 2 := by
  classical
  let g : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  let γ : Set (Fin 2 → ℂ) := MvPolynomial.zeroLocus ℂ (Ideal.span {g})
  have hg_deg : g.totalDegree = 1 := MvPolynomial.totalDegree_X 0
  have hP_card : ({![0, 0], ![0, 1]} : Finset (Fin 2 → ℂ)).card = 2 :=
    Finset.card_pair fun h ↦ by simpa using congrFun h 1
  have hinc : curvePointIncidences ({![0, 0], ![0, 1]} : Finset (Fin 2 → ℂ)) {γ} = 2 := by
    rw [curvePointIncidences_singleton_right, Finset.filter_true_of_mem fun p hp ↦ ?_, hP_card]
    simp only [γ, mem_zeroLocus_span_singleton, g]
    rcases Finset.mem_insert.mp hp with rfl | h1 <;> [skip; rw [Finset.mem_singleton.mp h1]] <;>
      simp
  have hirr : ∀ C ∈ ({γ} : Finset (Set (Fin 2 → ℂ))), IsIrredAlgebraicPlaneCurve ℂ 1 C := by
    intro C hC; rw [Finset.mem_singleton.mp hC]
    exact ⟨g, irreducible_of_totalDegree_eq_one hg_deg, hg_deg.le, rfl⟩
  exact ⟨{![0, 0], ![0, 1]}, {γ}, Finset.card_pos.mp (by omega), hP_card, Finset.card_singleton γ,
    hirr, by simpa using not_hasBipartiteSubgraph_of_irred_curves 1 _ _ hirr, hinc⟩

end GeneralComplexCurves

end PaperLib.PlanarIncidence.PolynomialPartitionCore
