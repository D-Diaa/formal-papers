module

public import PaperLib.RepresentationTheory.Reductive.UnitaryDiscrete.MatsushimaCohomology
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vogan--Zuckerman Cohomological Representations `A_𝔮(λ)`
Standalone textbook formalization of the closed-form combinatorial invariants of `A_𝔮(λ)` for
`U(p, q)` attached to `θ`-stable parabolics `𝔮(x) = 𝔩(x) ⊕ 𝔲(x)`: degree shifts (`R = R^+ + R^-`,
`R + d_L^+ = pq`), Grassmannian/Levi Poincare polynomials, cohomology degree range, minimal `K`-type
multiplicity one and uniqueness via the generalized Blattner formula, parabolic Casimir eigenvalues,
and general Matsushima bridge. Refs: Vogan--Zuckerman (1984), MR0762307; Borel--Wallach (2000),
MR1721403; Matsushima (1962), MR0158411.
-/

public section

namespace PaperLib.RepresentationTheory.UnitaryDiscrete

universe u

/-! ### Vogan--Zuckerman Parameter Data and Admissibility Predicates -/
section ParameterData
/-- Data-only carrier for a Vogan--Zuckerman representation `A_𝔮(λ)` of `U(p, q)`. -/
structure VoganZuckermanModule where
  /-- Positive signature index `p`. -/
  sigP : ℕ
  /-- Negative signature index `q`. -/
  sigQ : ℕ
  /-- Grading element `x : Fin (p + q) → ℤ` defining `𝔮(x) = 𝔩(x) ⊕ 𝔲(x)`. -/
  grading : Fin (sigP + sigQ) → ℤ
  /-- Integral weight `λ : Fin (p + q) → ℤ` of the one-dimensional Levi character `ℂ_λ`. -/
  weight : Fin (sigP + sigQ) → ℤ
/-- Textbook alias for `VoganZuckermanModule`. -/
abbrev VoganZuckermanDatum := VoganZuckermanModule
/-- `K`-dominance of a weight `ν` for `K = U(p) × U(q)`. -/
@[expose] def IsKDominantWeight (p q : ℕ) (ν : Fin (p + q) → ℤ) : Prop :=
  ∀ i j : Fin (p + q), i < j → unitarySignature p q i = unitarySignature p q j → ν j ≤ ν i
/-- `K`-ordering of `x`: `x` is `K`-dominant. -/
@[expose] def IsKOrdered (D : VoganZuckermanDatum) : Prop :=
  IsKDominantWeight D.sigP D.sigQ D.grading
/-- Levi-character condition: `λ` is constant on each eigenspace of `x`. -/
@[expose] def IsLeviCharacter (D : VoganZuckermanDatum) : Prop :=
  ∀ i j : Fin (D.sigP + D.sigQ), D.grading i = D.grading j → D.weight i = D.weight j
/-- Good-range (dominant) condition for `(𝔮(x), λ)`: `x_j < x_i → λ_j ≤ λ_i`. -/
@[expose] def IsGoodRange (D : VoganZuckermanDatum) : Prop :=
  ∀ i j : Fin (D.sigP + D.sigQ), D.grading j < D.grading i → D.weight j ≤ D.weight i
/-- Vogan--Zuckerman admissibility: `K`-ordered, Levi character, and good range. -/
@[expose] def IsVZAdmissible (D : VoganZuckermanDatum) : Prop :=
  IsKOrdered D ∧ IsLeviCharacter D ∧ IsGoodRange D
end ParameterData

/-! ### `θ`-Stable Parabolic Subalgebra `𝔮(x) = 𝔩(x) ⊕ 𝔲(x)` and Degree Shifts -/
section ParabolicStructure
/-- Holomorphic noncompact nilradical roots `Δ(𝔲 ∩ 𝔭^+)`. -/
@[expose] def nilradicalHolRoots (D : VoganZuckermanDatum) :
    Finset (Fin (D.sigP + D.sigQ) × Fin (D.sigP + D.sigQ)) :=
  Finset.univ.filter fun α ↦ D.grading α.2 < D.grading α.1 ∧
    unitarySignature D.sigP D.sigQ α.1 = 1 ∧ unitarySignature D.sigP D.sigQ α.2 = -1
/-- Antiholomorphic noncompact nilradical roots `Δ(𝔲 ∩ 𝔭^-)`. -/
@[expose] def nilradicalAntiholRoots (D : VoganZuckermanDatum) :
    Finset (Fin (D.sigP + D.sigQ) × Fin (D.sigP + D.sigQ)) :=
  Finset.univ.filter fun α ↦ D.grading α.2 < D.grading α.1 ∧
    unitarySignature D.sigP D.sigQ α.1 = -1 ∧ unitarySignature D.sigP D.sigQ α.2 = 1
/-- All noncompact nilradical roots `Δ(𝔲 ∩ 𝔭)`. -/
@[expose] def nilradicalNoncompactRoots (D : VoganZuckermanDatum) :
    Finset (Fin (D.sigP + D.sigQ) × Fin (D.sigP + D.sigQ)) :=
  Finset.univ.filter fun α ↦ D.grading α.2 < D.grading α.1 ∧
    unitarySignature D.sigP D.sigQ α.1 ≠ unitarySignature D.sigP D.sigQ α.2
/-- Holomorphic noncompact Levi roots `Δ(𝔩 ∩ 𝔭^+)`. -/
@[expose] def leviHolRoots (D : VoganZuckermanDatum) :
    Finset (Fin (D.sigP + D.sigQ) × Fin (D.sigP + D.sigQ)) :=
  Finset.univ.filter fun α ↦ D.grading α.1 = D.grading α.2 ∧
    unitarySignature D.sigP D.sigQ α.1 = 1 ∧ unitarySignature D.sigP D.sigQ α.2 = -1
/-- Holomorphic degree shift `R^+ = dim_ℂ (𝔲 ∩ 𝔭^+)`. -/
@[expose] def vzHolShift (D : VoganZuckermanDatum) : ℕ := (nilradicalHolRoots D).card
/-- Antiholomorphic degree shift `R^- = dim_ℂ (𝔲 ∩ 𝔭^-)`. -/
@[expose] def vzAntiholShift (D : VoganZuckermanDatum) : ℕ := (nilradicalAntiholRoots D).card
/-- Bottom cohomology degree `R = dim_ℂ (𝔲 ∩ 𝔭)`. -/
@[expose] def vzBottomDegree (D : VoganZuckermanDatum) : ℕ := (nilradicalNoncompactRoots D).card
/-- Complex dimension `d_L^+ = dim_ℂ (𝔩 ∩ 𝔭^+)` of `L / (L ∩ K)`. -/
@[expose] def vzLeviComplexDim (D : VoganZuckermanDatum) : ℕ := (leviHolRoots D).card
/-- Positive signature count `p_c` in the `c`-eigenspace of `x`. -/
@[expose] def vzBlockP (D : VoganZuckermanDatum) (c : ℤ) : ℕ :=
  (Finset.univ.filter fun i ↦ D.grading i = c ∧ unitarySignature D.sigP D.sigQ i = 1).card
/-- Negative signature count `q_c` in the `c`-eigenspace of `x`. -/
@[expose] def vzBlockQ (D : VoganZuckermanDatum) (c : ℤ) : ℕ :=
  (Finset.univ.filter fun i ↦ D.grading i = c ∧ unitarySignature D.sigP D.sigQ i = -1).card
/-- Distinct grading levels `im(x) ⊆ ℤ`. -/
@[expose] def vzGradingLevels (D : VoganZuckermanDatum) : Finset ℤ := Finset.univ.image D.grading
private lemma sig_one_iff (p q : ℕ) (i : Fin (p + q)) :
    unitarySignature p q i = 1 ↔ i.val < p := by
  change (if i.val < p then (1 : ℤˣ) else -1) = 1 ↔ i.val < p; split_ifs with h <;> simp [h]
private lemma sig_neg_one_iff (p q : ℕ) (i : Fin (p + q)) :
    unitarySignature p q i = -1 ↔ ¬ i.val < p := by
  change (if i.val < p then (1 : ℤˣ) else -1) = -1 ↔ ¬ i.val < p; split_ifs with h <;> simp [h]
private lemma sig_cases (p q : ℕ) (i : Fin (p + q)) :
    unitarySignature p q i = 1 ∨ unitarySignature p q i = -1 :=
  if h : i.val < p then Or.inl ((sig_one_iff p q i).mpr h)
  else Or.inr ((sig_neg_one_iff p q i).mpr h)
/-- `R = R^+ + R^-`. -/
@[simp] theorem vzBottomDegree_eq_hol_add_antihol (D : VoganZuckermanDatum) :
    vzBottomDegree D = vzHolShift D + vzAntiholShift D := by
  unfold vzBottomDegree vzHolShift vzAntiholShift
  have hdisj : Disjoint (nilradicalHolRoots D) (nilradicalAntiholRoots D) :=
    Finset.disjoint_left.mpr fun α h1 h2 ↦ by
      simp only [nilradicalHolRoots, nilradicalAntiholRoots, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      have : (1 : ℤˣ) = -1 := h1.2.1.symm.trans h2.2.1; revert this; decide
  have hu : nilradicalNoncompactRoots D = nilradicalHolRoots D ∪ nilradicalAntiholRoots D := by
    ext α; simp only [nilradicalNoncompactRoots, nilradicalHolRoots, nilradicalAntiholRoots,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases sig_cases D.sigP D.sigQ α.1 with h1 | h1 <;>
      rcases sig_cases D.sigP D.sigQ α.2 with h2 | h2 <;> simp [h1, h2]
  rw [hu, Finset.card_union_of_disjoint hdisj]
/-- `R + d_L^+ = pq`. -/
theorem vzBottomDegree_add_leviComplexDim (D : VoganZuckermanDatum) :
    vzBottomDegree D + vzLeviComplexDim D = symmetricSpaceComplexDim D.sigP D.sigQ := by
  let S_all := Finset.univ.filter fun α : Fin (D.sigP + D.sigQ) × Fin (D.sigP + D.sigQ) ↦
    unitarySignature D.sigP D.sigQ α.1 = 1 ∧ unitarySignature D.sigP D.sigQ α.2 = -1
  let S_lt := Finset.univ.filter fun α : Fin (D.sigP + D.sigQ) × Fin (D.sigP + D.sigQ) ↦
    D.grading α.1 < D.grading α.2 ∧
      unitarySignature D.sigP D.sigQ α.1 = 1 ∧ unitarySignature D.sigP D.sigQ α.2 = -1
  have hSall : S_all.card = D.sigP * D.sigQ := by
    rw [show S_all = (Finset.univ.image (Fin.castAdd D.sigQ)) ×ˢ
        (Finset.univ.image (Fin.natAdd D.sigP)) by
      ext ⟨i, j⟩; simp only [S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Finset.mem_univ, true_and, sig_one_iff, sig_neg_one_iff]
      exact ⟨fun ⟨hi, hj⟩ ↦ ⟨⟨⟨i.val, hi⟩, Fin.ext rfl⟩,
          ⟨⟨j.val - D.sigP, by omega⟩, Fin.ext (by simp; omega)⟩⟩,
        fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨by rw [← ha]; exact a.isLt, by rw [← hb]; simp⟩⟩,
      Finset.card_product, Finset.card_image_of_injective _ (Fin.castAdd_injective _ _),
      Finset.card_image_of_injective _ (Fin.natAdd_injective _ _), Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hSlt : S_lt.card = vzAntiholShift D := Finset.card_bij (fun α _ ↦ α.swap)
    (fun _ h ↦ by simp only [S_lt, nilradicalAntiholRoots, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.fst_swap, Prod.snd_swap] at h ⊢; exact ⟨h.1, h.2.2, h.2.1⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun β h ↦ ⟨β.swap, by
      simp only [S_lt, nilradicalAntiholRoots, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at h ⊢; exact ⟨h.1, h.2.2, h.2.1⟩, Prod.swap_swap β⟩)
  have hd1 : Disjoint (nilradicalHolRoots D) (leviHolRoots D) := Finset.disjoint_left.mpr fun _ h1
    h2 ↦ by simp only [nilradicalHolRoots, leviHolRoots, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (nilradicalHolRoots D ∪ leviHolRoots D) S_lt := Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ by simp only [nilradicalHolRoots, leviHolRoots, S_lt, Finset.mem_union,
      Finset.mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
  have hu : S_all = (nilradicalHolRoots D ∪ leviHolRoots D) ∪ S_lt := by
    ext α; simp only [S_all, nilradicalHolRoots, leviHolRoots, S_lt, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_trichotomy (D.grading α.2) (D.grading α.1)).elim
        (fun h ↦ Or.inl (Or.inl ⟨h, h1, h2⟩)) (fun h ↦ h.elim
          (fun h ↦ Or.inl (Or.inr ⟨h.symm, h1, h2⟩)) (fun h ↦ Or.inr ⟨h, h1, h2⟩)),
      fun h ↦ by rcases h with ((⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩⟩
  have hcard : S_all.card = vzHolShift D + vzLeviComplexDim D + vzAntiholShift D := by
    rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hSlt]; rfl
  rw [vzBottomDegree_eq_hol_add_antihol]
  change vzHolShift D + vzAntiholShift D + vzLeviComplexDim D = D.sigP * D.sigQ; omega
/-- `2pq - R = R + 2 d_L^+`. -/
theorem vzTopDegree_eq_bottom_add_levi (D : VoganZuckermanDatum) :
    symmetricSpaceRealDim D.sigP D.sigQ - vzBottomDegree D =
      vzBottomDegree D + 2 * vzLeviComplexDim D := by
  have := vzBottomDegree_add_leviComplexDim D
  change 2 * symmetricSpaceComplexDim D.sigP D.sigQ - vzBottomDegree D = _; omega
/-- Block decomposition `d_L^+ = ∑_{c ∈ im(x)} p_c q_c`. -/
theorem vzLeviComplexDim_eq_sum_blocks (D : VoganZuckermanDatum) :
    vzLeviComplexDim D = ∑ c ∈ vzGradingLevels D, vzBlockP D c * vzBlockQ D c := by
  unfold vzLeviComplexDim
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun α : Fin (D.sigP + D.sigQ) × Fin (D.sigP + D.sigQ) ↦ D.grading α.1)
    (s := leviHolRoots D) (t := vzGradingLevels D)
    (fun α _ ↦ Finset.mem_image_of_mem D.grading (Finset.mem_univ α.1))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold vzBlockP vzBlockQ; rw [← Finset.card_product]; congr 1; ext ⟨i, j⟩
  simp only [leviHolRoots, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨he, h1, h2⟩, hc⟩ ↦ ⟨⟨hc, h1⟩, ⟨he.symm.trans hc, h2⟩⟩,
    fun ⟨⟨hc1, h1⟩, ⟨hc2, h2⟩⟩ ↦ ⟨⟨hc1.trans hc2.symm, h1, h2⟩, hc1⟩⟩
end ParabolicStructure

/-! ### Grassmannian Betti Numbers, Levi Poincare Polynomial, and Degree Range -/
section CohomologyRange
/-- `2k`-th Betti number `b_{2k}(Gr(p, p + q))`. -/
@[expose] def grassmannianBetti (p q k : ℕ) : ℕ :=
  ((Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))).filter
    fun S ↦ ∑ i ∈ S, i.val = k + p * (p - 1) / 2).card
/-- Poincare polynomial `P_{p, q}(X) = ∑_{k=0}^{pq} b_{2k}(Gr(p, p + q)) X^k`. -/
@[expose] noncomputable def grassmannianPoincarePoly (p q : ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.range (p * q + 1), Polynomial.monomial k (grassmannianBetti p q k)
/-- Levi Poincare polynomial `P_L(D; X) = ∏_{c ∈ im(x)} P_{p_c, q_c}(X)`. -/
@[expose] noncomputable def leviPoincarePoly (D : VoganZuckermanDatum) : Polynomial ℕ :=
  ∏ c ∈ vzGradingLevels D, grassmannianPoincarePoly (vzBlockP D c) (vzBlockQ D c)
/-- Closed-form Vogan--Zuckerman Hodge `(a, b)`-cohomology dimension of `D = (p, q, x, λ)`. -/
@[expose] noncomputable def vzHodgeDim (D : VoganZuckermanDatum) (a b : ℕ) : ℕ :=
  if vzHolShift D ≤ a ∧ vzAntiholShift D ≤ b ∧ a - vzHolShift D = b - vzAntiholShift D then
    (leviPoincarePoly D).coeff (a - vzHolShift D)
  else 0
/-- Closed-form degree-`i` Vogan--Zuckerman cohomology dimension of `D = (p, q, x, λ)`. -/
@[expose] noncomputable def vzCohomologyDim (D : VoganZuckermanDatum) (i : ℕ) : ℕ :=
  if vzBottomDegree D ≤ i ∧ Even (i - vzBottomDegree D) then
    (leviPoincarePoly D).coeff ((i - vzBottomDegree D) / 2)
  else 0
/-- Closed-form Vogan--Zuckerman Euler characteristic of `D = (p, q, x, λ)`. -/
@[expose] noncomputable def vzEulerChar (D : VoganZuckermanDatum) : ℤ :=
  ∑ i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1),
    (-1 : ℤ) ^ i.val * (vzCohomologyDim D i.val : ℤ)
private lemma sum_fin_val (p : ℕ) : ∑ r : Fin p, r.val = p * (p - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) p, Finset.sum_range_id]
private lemma orderEmb_bounds {p q : ℕ} (f : Fin p ↪o Fin (p + q)) (r : Fin p) :
    r.val ≤ (f r).val ∧ (f r).val ≤ r.val + q := by
  refine ⟨?_, ?_⟩
  · induction hr : r.val generalizing r with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have := f.strictMono (show (⟨m, by omega⟩ : Fin p) < r by change m < r.val; omega)
      have := ih ⟨m, by omega⟩ rfl; omega
  · have hrev : ∀ d, ∀ r : Fin p, p - 1 - r.val = d → (f r).val ≤ r.val + q := fun d ↦ by
      induction d with
      | zero => intro r hd; have := (f r).isLt; omega
      | succ d ih =>
        intro r hd
        have := f.strictMono (show r < ⟨r.val + 1, by omega⟩ by change r.val < r.val + 1; omega)
        have h2 := ih ⟨r.val + 1, by omega⟩ (by simp; omega); dsimp only at h2; omega
    exact hrev (p - 1 - r.val) r rfl
private lemma finset_eq_map_orderEmb {p n : ℕ} {S : Finset (Fin n)} (hcard : S.card = p) :
    S = Finset.univ.map (S.orderEmbOfFin hcard).toEmbedding := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hcard, Set.mem_range]
private lemma sum_subset_bounds {p q : ℕ} {S : Finset (Fin (p + q))} (hcard : S.card = p) :
    p * (p - 1) / 2 ≤ ∑ i ∈ S, i.val ∧ ∑ i ∈ S, i.val ≤ p * q + p * (p - 1) / 2 := by
  let f := S.orderEmbOfFin hcard
  have hsum : ∑ i ∈ S, i.val = ∑ r : Fin p, (f r).val := by
    conv_lhs => rw [finset_eq_map_orderEmb hcard]
    rw [Finset.sum_map]; rfl
  rw [hsum]
  exact ⟨by rw [← sum_fin_val p]; exact Finset.sum_le_sum fun r _ ↦ (orderEmb_bounds f r).1,
    le_trans (Finset.sum_le_sum fun r _ ↦ (orderEmb_bounds f r).2) (by
      rw [Finset.sum_add_distrib, sum_fin_val, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]; omega)⟩
/-- `b_0(Gr(p, p + q)) = 1`. -/
@[simp] theorem grassmannianBetti_zero (p q : ℕ) : grassmannianBetti p q 0 = 1 := by
  unfold grassmannianBetti; let S0 : Finset (Fin (p + q)) := Finset.univ.image (Fin.castAdd q)
  have hset : ((Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))).filter
      fun S ↦ ∑ i ∈ S, i.val = 0 + p * (p - 1) / 2) = {S0} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton, zero_add]
    refine ⟨fun ⟨hcard, hsum⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective p q), Finset.card_univ,
        Fintype.card_fin], by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective p q h)]
      simpa [Fin.val_castAdd] using sum_fin_val p⟩⟩
    let f := S.orderEmbOfFin hcard
    have hfsum : ∑ r : Fin p, (f r).val = ∑ r : Fin p, r.val := by
      rw [sum_fin_val, ← hsum]; conv_rhs => rw [finset_eq_map_orderEmb hcard]
      rw [Finset.sum_map]; rfl
    have hfeq : ∀ r : Fin p, (f r).val = r.val := fun r ↦
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun k : Fin p ↦ k.val)
        (g := fun k : Fin p ↦ (f k).val) (fun k _ ↦ (orderEmb_bounds f k).1)).mp
        hfsum.symm r (Finset.mem_univ r)).symm
    ext x; rw [finset_eq_map_orderEmb hcard]; simp only [S0, Finset.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Fin.ext (by rw [← hr, hfeq r]; rfl)⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, Fin.ext (by rw [hfeq r, ← hr]; rfl)⟩⟩
  rw [hset, Finset.card_singleton]
/-- `b_{2k}(Gr(p, p + q)) = 0` for `k > pq`. -/
theorem grassmannianBetti_eq_zero_of_gt {p q k : ℕ} (hk : p * q < k) :
    grassmannianBetti p q k = 0 := by
  unfold grassmannianBetti; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS; have := (sum_subset_bounds (Finset.mem_powersetCard.mp hS).2).2; omega
/-- Poincare duality for the Grassmannian: `b_{2(pq - k)}(Gr(p, p + q)) = b_{2k}(Gr(p, p + q))`. -/
theorem grassmannianBetti_symm {p q k : ℕ} (hk : k ≤ p * q) :
    grassmannianBetti p q (p * q - k) = grassmannianBetti p q k := by
  unfold grassmannianBetti
  have h2tri : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
  have hstep : ∀ {a b : ℕ} {S : Finset (Fin (p + q))}, a + b = p * q → S.card = p →
      ∑ i ∈ S, i.val = a + p * (p - 1) / 2 → (S.map Fin.revPerm.toEmbedding).card = p ∧
        ∑ i ∈ S.map Fin.revPerm.toEmbedding, i.val = b + p * (p - 1) / 2 := by
    intro a b S hab hc hs
    have hsum' : ∑ i ∈ S.map Fin.revPerm.toEmbedding, i.val + ∑ i ∈ S, i.val = p * (p + q - 1) := by
      rw [Finset.sum_map, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ by
        change (p + q - (i.val + 1)) + i.val = p + q - 1; have := i.isLt; omega,
        Finset.sum_const, hc, smul_eq_mul]
    refine ⟨by rw [Finset.card_map, hc], ?_⟩
    rcases p with _ | p'
    · simp only [zero_mul, Nat.zero_div] at hab hs hsum' ⊢; omega
    · rw [show (p' + 1) * (p' + 1 + q - 1) = (p' + 1) * q + (p' + 1) * p' by
        rw [show p' + 1 + q - 1 = q + p' by omega]; ring] at hsum'
      have : 2 * ((p' + 1) * p' / 2) = (p' + 1) * p' := h2tri
      simp only [Nat.add_sub_cancel] at hs ⊢; omega
  have hinv : ∀ S : Finset (Fin (p + q)),
      (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := fun S ↦ by
    ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Fin.revPerm_apply]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by simpa [← h] using hy,
      fun h ↦ ⟨x.rev, ⟨x, h, rfl⟩, x.rev_rev⟩⟩
  refine Finset.card_bij (fun S _ ↦ S.map Fin.revPerm.toEmbedding)
    (fun _ hS ↦ by simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hS ⊢; exact hstep (by omega) hS.1 hS.2)
    (fun S1 _ S2 _ h ↦ by rw [← hinv S1, h, hinv S2]) (fun T hT ↦ ⟨T.map Fin.revPerm.toEmbedding, by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
      exact hstep (by omega) hT.1 hT.2, hinv T⟩)
/-- `b_{2pq}(Gr(p, p + q)) = 1`. -/
@[simp] theorem grassmannianBetti_top (p q : ℕ) : grassmannianBetti p q (p * q) = 1 := by
  simpa using grassmannianBetti_symm (p := p) (q := q) (k := 0) (Nat.zero_le _)
/-- Strict positivity: `0 < b_{2k}(Gr(p, p + q))` for `0 ≤ k ≤ pq`. -/
theorem grassmannianBetti_pos_of_le {p q k : ℕ} (hk : k ≤ p * q) :
    0 < grassmannianBetti p q k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [grassmannianBetti_top]; omega
  · have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
    have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
    obtain ⟨a, ha_eq⟩ : ∃ n, n = k / q := ⟨k / q, rfl⟩
    obtain ⟨b, hb_eq⟩ : ∃ n, n = k % q := ⟨k % q, rfl⟩
    have ha : a < p := ha_eq ▸ Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hb : b < q := hb_eq ▸ Nat.mod_lt k hq
    have hab : a * q + b = k := by rw [ha_eq, hb_eq, mul_comm]; exact Nat.div_add_mod k q
    let shift : Fin p → ℕ := fun r ↦
      if r.val < p - 1 - a then 0 else if r.val = p - 1 - a then b else q
    let f : Fin p → Fin (p + q) := fun r ↦
      ⟨r.val + shift r, by have := r.isLt; simp only [shift]; split_ifs <;> omega⟩
    have hf : StrictMono f := fun r1 r2 hr ↦ by
      have : r1.val < r2.val := hr; change r1.val + shift r1 < r2.val + shift r2
      simp only [shift]; split_ifs <;> omega
    let p0 : Fin p := ⟨p - 1 - a, by omega⟩
    let Shi : Finset (Fin p) := Finset.univ.filter fun r ↦ p - 1 - a < r.val
    have hShi : Shi.card = a := by
      let g : Fin a → Fin p := fun t ↦ ⟨p - a + t.val, by have := t.isLt; omega⟩
      rw [show Shi = Finset.univ.image g by
          ext r; simp only [Shi, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun hr ↦ ⟨⟨r.val - (p - a), by have := r.isLt; omega⟩,
            Fin.ext (by dsimp [g]; omega)⟩, fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp [g]; omega⟩,
        Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp only [g] at this; omega),
        Finset.card_univ, Fintype.card_fin]
    have hshift : ∑ r : Fin p, shift r = b + a * q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0), show shift p0 = b by simp [shift, p0],
        show ∑ r ∈ Finset.univ.erase p0, shift r = ∑ r ∈ Shi, shift r from (Finset.sum_subset
          (fun r hr ↦ by simp only [Shi, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                         simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                         rintro rfl; simp [p0] at hr)
          (fun r hr hn ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
            simp only [Shi, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
            simp [shift, lt_of_le_of_ne hn (fun hv ↦ hr (Fin.ext hv))])).symm,
        show ∑ r ∈ Shi, shift r = ∑ _ ∈ Shi, q from Finset.sum_congr rfl fun r hr ↦ by
          simp only [Shi, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp [shift, not_lt.mpr (le_of_lt hr), ne_of_gt hr], Finset.sum_const, hShi, smul_eq_mul]
    unfold grassmannianBetti; refine Finset.card_pos.mpr ⟨Finset.univ.image f, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ,
        Fintype.card_fin], ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hf.injective h),
      show ∑ r : Fin p, (f r).val = (∑ r : Fin p, r.val) + ∑ r : Fin p, shift r by
        rw [← Finset.sum_add_distrib], sum_fin_val, hshift]; omega
/-- The `k`-th coefficient of `grassmannianPoincarePoly p q` is `grassmannianBetti p q k`. -/
@[simp] theorem coeff_grassmannianPoincarePoly (p q k : ℕ) :
    (grassmannianPoincarePoly p q).coeff k = grassmannianBetti p q k := by
  have hsum : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℕ, (∑ a ∈ s, f a).coeff k =
      ∑ a ∈ s, (f a).coeff k := fun s f ↦ by
    classical induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  unfold grassmannianPoincarePoly; rw [hsum]
  by_cases hk : k < p * q + 1
  · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [Polynomial.coeff_monomial, hb])
      (fun hnot ↦ (hnot (Finset.mem_range.mpr hk)).elim)]; simp
  · rw [grassmannianBetti_eq_zero_of_gt (by omega)]
    exact Finset.sum_eq_zero fun b hb ↦ by
      rw [Finset.mem_range] at hb; simp [Polynomial.coeff_monomial, show b ≠ k by omega]
private structure FullPalindromicProp (P : Polynomial ℕ) (d : ℕ) : Prop where
  supp : ∀ k, P.coeff k ≠ 0 ↔ k ≤ d
  c0 : P.coeff 0 = 1
  cd : P.coeff d = 1
  symm : ∀ k ≤ d, P.coeff (d - k) = P.coeff k
private lemma fullPalindromic_mul {P Q : Polynomial ℕ} {d1 d2 : ℕ}
    (hP : FullPalindromicProp P d1) (hQ : FullPalindromicProp Q d2) :
    FullPalindromicProp (P * Q) (d1 + d2) := by
  have hP0 : ∀ k, d1 < k → P.coeff k = 0 := fun k hk ↦ by_contra fun h ↦ by
    have := (hP.supp k).mp h; omega
  have hQ0 : ∀ k, d2 < k → Q.coeff k = 0 := fun k hk ↦ by_contra fun h ↦ by
    have := (hQ.supp k).mp h; omega
  refine ⟨fun k ↦ ?_, by rw [Polynomial.mul_coeff_zero, hP.c0, hQ.c0, mul_one], ?_, fun k hk ↦ ?_⟩
  · rw [Polynomial.coeff_mul, ne_eq, Finset.sum_eq_zero_iff]; push Not
    exact ⟨fun ⟨⟨a, b⟩, hab, hne⟩ ↦ by
        rw [Finset.mem_antidiagonal] at hab; have := (hP.supp a).mp (left_ne_zero_of_mul hne)
        have := (hQ.supp b).mp (right_ne_zero_of_mul hne); omega,
      fun hk ↦ ⟨(min k d1, k - min k d1), Finset.mem_antidiagonal.mpr (by omega),
        mul_ne_zero ((hP.supp _).mpr (min_le_right k d1)) ((hQ.supp _).mpr (by omega))⟩⟩
  · rw [Polynomial.coeff_mul, Finset.sum_eq_single (d1, d2) (fun ⟨a, b⟩ hab hne ↦ by
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : d1 < a; · rw [hP0 a ha, zero_mul]
        · rw [hQ0 b (by by_contra hle; apply hne; ext <;> omega), mul_zero])
      (fun hn ↦ (hn (Finset.mem_antidiagonal.mpr rfl)).elim), hP.cd, hQ.cd, mul_one]
  · rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hfilt : ∀ m, ∑ x ∈ Finset.antidiagonal m, P.coeff x.1 * Q.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal m).filter (fun x ↦ x.1 ≤ d1 ∧ x.2 ≤ d2),
          P.coeff x.1 * Q.coeff x.2 := fun m ↦ (Finset.sum_subset (Finset.filter_subset _ _)
      fun x hx hn ↦ by
        simp only [Finset.mem_filter, hx, true_and, not_and_or, not_le] at hn
        rcases hn with ha | hb; · rw [hP0 x.1 ha, zero_mul]
        · rw [hQ0 x.2 hb, mul_zero]).symm
    rw [hfilt (d1 + d2 - k), hfilt k]
    refine Finset.sum_bij (fun x _ ↦ (d1 - x.1, d2 - x.2))
      (fun _ hx ↦ by simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
                     exact ⟨by omega, Nat.sub_le _ _, Nat.sub_le _ _⟩)
      (fun _ hx _ hy h ↦ by simp only [Finset.mem_filter] at hx hy
                            have := congrArg Prod.fst h; have := congrArg Prod.snd h
                            exact Prod.ext (by omega) (by omega))
      (fun y hy ↦ ⟨(d1 - y.1, d2 - y.2), by
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hy ⊢
        exact ⟨by omega, Nat.sub_le _ _, Nat.sub_le _ _⟩,
        by simp only [Finset.mem_filter] at hy; exact Prod.ext (by omega) (by omega)⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_filter] at hx; rw [hP.symm x.1 hx.2.1, hQ.symm x.2 hx.2.2])
private lemma fullPalindromic_levi (D : VoganZuckermanDatum) :
    FullPalindromicProp (leviPoincarePoly D) (vzLeviComplexDim D) := by
  rw [vzLeviComplexDim_eq_sum_blocks]; unfold leviPoincarePoly; classical
  induction (vzGradingLevels D) using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨fun k ↦ by simp [Polynomial.coeff_one], by simp, by simp,
      fun k hk ↦ by rw [Nat.le_zero.mp hk]; rfl⟩
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    refine fullPalindromic_mul ⟨fun k ↦ ?_, by simp, by simp, fun k hk ↦ by
      simp [grassmannianBetti_symm hk]⟩ ih
    rw [coeff_grassmannianPoincarePoly]
    exact ⟨fun h ↦ by by_contra hgt; exact h (grassmannianBetti_eq_zero_of_gt (by omega)),
      fun h ↦ Nat.ne_of_gt (grassmannianBetti_pos_of_le h)⟩
/-- Support of `P_L(D; X)`: `[X^k] P_L(D; X) ≠ 0 ↔ k ≤ d_L^+`. -/
theorem leviPoincarePoly_coeff_ne_zero_iff (D : VoganZuckermanDatum) (k : ℕ) :
    (leviPoincarePoly D).coeff k ≠ 0 ↔ k ≤ vzLeviComplexDim D := (fullPalindromic_levi D).supp k
/-- `[X^0] P_L(D; X) = 1`. -/
@[simp] theorem leviPoincarePoly_coeff_zero (D : VoganZuckermanDatum) :
    (leviPoincarePoly D).coeff 0 = 1 := (fullPalindromic_levi D).c0
/-- `[X^{d_L^+}] P_L(D; X) = 1`. -/
@[simp] theorem leviPoincarePoly_coeff_top (D : VoganZuckermanDatum) :
    (leviPoincarePoly D).coeff (vzLeviComplexDim D) = 1 := (fullPalindromic_levi D).cd
/-- Palindromic symmetry of `P_L(D; X)`. -/
theorem leviPoincarePoly_coeff_symm (D : VoganZuckermanDatum) {k : ℕ}
    (hk : k ≤ vzLeviComplexDim D) :
    (leviPoincarePoly D).coeff (vzLeviComplexDim D - k) = (leviPoincarePoly D).coeff k :=
  (fullPalindromic_levi D).symm k hk
/-- Hodge decomposition sum: `h^i(D) = ∑_{a=0}^i h^{a, i - a}(D)`. -/
theorem vzCohomologyDim_eq_sum_hodge (D : VoganZuckermanDatum) (i : ℕ) :
    vzCohomologyDim D i = ∑ a ∈ Finset.range (i + 1), vzHodgeDim D a (i - a) := by
  have hR := vzBottomDegree_eq_hol_add_antihol D; unfold vzCohomologyDim; split_ifs with hcond
  · rcases hcond with ⟨hle, ⟨k, hk⟩⟩
    rw [Finset.sum_eq_single (vzHolShift D + k)]
    · unfold vzHodgeDim; split_ifs with hc; · congr 1; omega
      · exfalso; apply hc; omega
    · intro a ha hne; rw [Finset.mem_range] at ha; unfold vzHodgeDim; split_ifs <;> [omega; rfl]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim
  · symm; refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_range] at ha; unfold vzHodgeDim; split_ifs with hc
    · exact (hcond ⟨by omega, ⟨a - vzHolShift D, by omega⟩⟩).elim
    · rfl
/-- **Vogan--Zuckerman cohomology degree range** (Vogan--Zuckerman 1984, Thm. 5.5):
`h^i(D) ≠ 0` iff `R ≤ i ≤ 2pq - R` and `i - R` is even. -/
theorem voganZuckerman_cohomology_degree_range (D : VoganZuckermanDatum) (i : ℕ) :
    vzCohomologyDim D i ≠ 0 ↔
      vzBottomDegree D ≤ i ∧ i ≤ symmetricSpaceRealDim D.sigP D.sigQ - vzBottomDegree D ∧
        Even (i - vzBottomDegree D) := by
  have htop := vzTopDegree_eq_bottom_add_levi D; unfold vzCohomologyDim; split_ifs with hcond
  · rw [leviPoincarePoly_coeff_ne_zero_iff]; rcases hcond with ⟨hle, ⟨k, hk⟩⟩
    rw [show (i - vzBottomDegree D) / 2 = k by omega]
    exact ⟨fun hkd ↦ ⟨hle, by omega, ⟨k, hk⟩⟩, fun ⟨_, hhi, _⟩ ↦ by omega⟩
  · exact ⟨fun h ↦ (h rfl).elim, fun ⟨hle, _, hev⟩ ↦ (hcond ⟨hle, hev⟩).elim⟩
/-- Exact Hodge support of `A_𝔮(λ)`. -/
theorem vzHodgeDim_ne_zero_iff (D : VoganZuckermanDatum) (a b : ℕ) :
    vzHodgeDim D a b ≠ 0 ↔
      vzHolShift D ≤ a ∧ vzAntiholShift D ≤ b ∧ a - vzHolShift D = b - vzAntiholShift D ∧
        a - vzHolShift D ≤ vzLeviComplexDim D := by
  unfold vzHodgeDim; split_ifs with h
  · rw [leviPoincarePoly_coeff_ne_zero_iff]
    exact ⟨fun hk ↦ ⟨h.1, h.2.1, h.2.2, hk⟩, fun hk ↦ hk.2.2.2⟩
  · exact ⟨fun hc ↦ (hc rfl).elim, fun hc ↦ (h ⟨hc.1, hc.2.1, hc.2.2.1⟩).elim⟩
/-- `h^R(D) = 1`. -/
theorem vzCohomologyDim_bottom (D : VoganZuckermanDatum) :
    vzCohomologyDim D (vzBottomDegree D) = 1 := by unfold vzCohomologyDim; simp
/-- `h^{2pq - R}(D) = 1`. -/
theorem vzCohomologyDim_top (D : VoganZuckermanDatum) :
    vzCohomologyDim D (symmetricSpaceRealDim D.sigP D.sigQ - vzBottomDegree D) = 1 := by
  have htop := vzTopDegree_eq_bottom_add_levi D; unfold vzCohomologyDim; split_ifs with hc
  · rw [show (symmetricSpaceRealDim D.sigP D.sigQ - vzBottomDegree D - vzBottomDegree D) / 2 =
        vzLeviComplexDim D by omega, leviPoincarePoly_coeff_top]
  · exact (hc ⟨by omega, ⟨vzLeviComplexDim D, by omega⟩⟩).elim
/-- Poincare duality for `A_𝔮(λ)`: `h^{2pq - i}(D) = h^i(D)`. -/
theorem vzCohomologyDim_poincare_symm (D : VoganZuckermanDatum) {i : ℕ}
    (hi : i ≤ symmetricSpaceRealDim D.sigP D.sigQ) :
    vzCohomologyDim D (symmetricSpaceRealDim D.sigP D.sigQ - i) = vzCohomologyDim D i := by
  have htop := vzTopDegree_eq_bottom_add_levi D
  by_cases h1 : vzCohomologyDim D i = 0
  · rw [h1]; by_contra h2
    rcases (voganZuckerman_cohomology_degree_range D _).mp h2 with ⟨hlo, hhi, ⟨k, hk⟩⟩
    exact ((voganZuckerman_cohomology_degree_range D i).mpr
      ⟨by omega, by omega, ⟨vzLeviComplexDim D - k, by omega⟩⟩) h1
  · rcases (voganZuckerman_cohomology_degree_range D i).mp h1 with ⟨hlo, hhi, ⟨k, hk⟩⟩
    unfold vzCohomologyDim; split_ifs with hc1 hc2
    · rw [show (symmetricSpaceRealDim D.sigP D.sigQ - i - vzBottomDegree D) / 2 =
          vzLeviComplexDim D - k by omega, show (i - vzBottomDegree D) / 2 = k by omega]
      exact leviPoincarePoly_coeff_symm D (by omega)
    · exact (hc2 ⟨hlo, ⟨k, hk⟩⟩).elim
    · exact (hc1 ⟨by omega, ⟨vzLeviComplexDim D - k, by omega⟩⟩).elim
    · rfl
/-- Discrete-series criterion: cohomology is concentrated in degree `pq` iff `d_L^+ = 0`. -/
theorem vzCohomology_middle_only_iff_compact_levi (D : VoganZuckermanDatum) :
    (∀ i, vzCohomologyDim D i ≠ 0 ↔ i = symmetricSpaceComplexDim D.sigP D.sigQ) ↔
      vzLeviComplexDim D = 0 := by
  have hsum := vzBottomDegree_add_leviComplexDim D; have htop := vzTopDegree_eq_bottom_add_levi D
  refine ⟨fun hall ↦ ?_, fun hL i ↦ ?_⟩
  · have := (hall (vzBottomDegree D)).mp (by rw [vzCohomologyDim_bottom]; decide); omega
  · rw [voganZuckerman_cohomology_degree_range,
      show vzBottomDegree D = symmetricSpaceComplexDim D.sigP D.sigQ by omega,
      show symmetricSpaceRealDim D.sigP D.sigQ - symmetricSpaceComplexDim D.sigP D.sigQ =
        symmetricSpaceComplexDim D.sigP D.sigQ by omega]
    exact ⟨fun ⟨h1, h2', _⟩ ↦ by omega, fun h ↦ by subst h; exact ⟨le_rfl, le_rfl, by simp⟩⟩
end CohomologyRange

/-! ### Minimal `K`-Type, Kostant Partition Function, and Generalized Blattner Formula -/
section MinimalKType
/-- Twice the compact half-sum of positive roots `2 ρ_c` for `K = U(p) × U(q)`. -/
@[expose] def compactTwoRho (p q : ℕ) (i : Fin (p + q)) : ℤ :=
  if i.val < p then (p : ℤ) - 1 - 2 * (i.val : ℤ) else (q : ℤ) - 1 - 2 * ((i.val - p : ℕ) : ℤ)
/-- Noncompact nilradical weight shift `2 ρ(𝔲 ∩ 𝔭)`. -/
@[expose] def twoRhoUcapP (D : VoganZuckermanDatum) (i : Fin (D.sigP + D.sigQ)) : ℤ :=
  ((Finset.univ.filter fun j ↦ D.grading j < D.grading i ∧
      unitarySignature D.sigP D.sigQ i ≠ unitarySignature D.sigP D.sigQ j).card : ℤ) -
  ((Finset.univ.filter fun j ↦ D.grading i < D.grading j ∧
      unitarySignature D.sigP D.sigQ i ≠ unitarySignature D.sigP D.sigQ j).card : ℤ)
/-- Minimal `K`-type `μ(𝔮, λ) = λ + 2 ρ(𝔲 ∩ 𝔭)`. -/
@[expose] def minimalKType (D : VoganZuckermanDatum) (i : Fin (D.sigP + D.sigQ)) : ℤ :=
  D.weight i + twoRhoUcapP D i
/-- Weight inner product `⟨μ, x⟩ = ∑_i μ_i x_i`. -/
@[expose] def weightDot {n : ℕ} (μ x : Fin n → ℤ) : ℤ := ∑ i : Fin n, μ i * x i
/-- Root vector `e_a - e_b` attached to `α = (a, b)`. -/
@[expose] def rootVector {n : ℕ} (α : Fin n × Fin n) (i : Fin n) : ℤ :=
  (if α.1 = i then 1 else 0) - (if α.2 = i then 1 else 0)
/-- Kostant partition function `P_{𝔲 ∩ 𝔭}(γ)`. -/
@[expose] def kostantPartitionUP (D : VoganZuckermanDatum) (γ : Fin (D.sigP + D.sigQ) → ℤ) : ℕ :=
  if 0 ≤ weightDot γ D.grading then
    let B := (weightDot γ D.grading).toNat
    (Finset.univ.filter fun (m : nilradicalNoncompactRoots D → Fin (B + 1)) ↦
      ∀ i, (∑ α : nilradicalNoncompactRoots D, (m α : ℤ) * rootVector α.1 i) = γ i).card
  else 0
/-- Compact Weyl group `W_K ≅ S_p × S_q`. -/
@[expose] def compactWeylGroup (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter fun w ↦ ∀ i, unitarySignature p q (w i) = unitarySignature p q i
/-- Integral `ρ_c`-shift `(w ρ_c - ρ_c)_i = ((2 ρ_c)_{w⁻¹ i} - (2 ρ_c)_i) / 2`. -/
@[expose] def weylShiftRhoC (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (i : Fin (p + q)) : ℤ :=
  (compactTwoRho p q (w⁻¹ i) - compactTwoRho p q i) / 2
/-- Closed-form generalized Blattner multiplicity `m_K(D, ν)` of `D = (p, q, x, λ)`. -/
@[expose] noncomputable def vzBlattnerMult (D : VoganZuckermanDatum)
    (ν : Fin (D.sigP + D.sigQ) → ℤ) : ℤ :=
  ∑ w ∈ compactWeylGroup D.sigP D.sigQ, (Equiv.Perm.sign w : ℤ) *
    (kostantPartitionUP D
      (fun i ↦ ν (w⁻¹ i) + weylShiftRhoC D.sigP D.sigQ w i - minimalKType D i) : ℤ)
/-- For every admissible Vogan--Zuckerman datum, `μ(𝔮, λ)` is `K`-dominant. -/
theorem minimalKType_isKDominant {D : VoganZuckermanDatum} (hD : IsVZAdmissible D) :
    IsKDominantWeight D.sigP D.sigQ (minimalKType D) := by
  rcases hD with ⟨hK, hL, hG⟩; intro i j hij hsig
  have hx := hK i j hij hsig
  have hlam : D.weight j ≤ D.weight i :=
    (eq_or_lt_of_le hx).elim (fun h ↦ le_of_eq (hL j i h)) (hG i j)
  have hpos := Finset.card_le_card (s := Finset.univ.filter fun k ↦ D.grading k < D.grading j ∧
      unitarySignature D.sigP D.sigQ j ≠ unitarySignature D.sigP D.sigQ k)
    (t := Finset.univ.filter fun k ↦ D.grading k < D.grading i ∧
      unitarySignature D.sigP D.sigQ i ≠ unitarySignature D.sigP D.sigQ k) fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_of_lt_of_le hk.1 hx, by rw [hsig]; exact hk.2⟩
  have hneg := Finset.card_le_card (s := Finset.univ.filter fun k ↦ D.grading i < D.grading k ∧
      unitarySignature D.sigP D.sigQ i ≠ unitarySignature D.sigP D.sigQ k)
    (t := Finset.univ.filter fun k ↦ D.grading j < D.grading k ∧
      unitarySignature D.sigP D.sigQ j ≠ unitarySignature D.sigP D.sigQ k) fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_of_le_of_lt hx hk.1, by rw [← hsig]; exact hk.2⟩
  unfold minimalKType twoRhoUcapP; omega
/-- `P_{𝔲 ∩ 𝔭}(0) = 1`. -/
@[simp] theorem kostantPartitionUP_zero (D : VoganZuckermanDatum) : kostantPartitionUP D 0 = 1 := by
  unfold kostantPartitionUP
  have hdot : weightDot (0 : Fin (D.sigP + D.sigQ) → ℤ) D.grading = 0 := by simp [weightDot]
  rw [hdot]; split_ifs
  · have hfilt : (Finset.univ.filter fun (m : nilradicalNoncompactRoots D → Fin (Int.toNat 0 + 1)) ↦
        ∀ i, (∑ α : nilradicalNoncompactRoots D, (m α : ℤ) * rootVector α.1 i) =
          (0 : Fin _ → ℤ) i) = Finset.univ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Pi.zero_apply]
      intro i; exact Finset.sum_eq_zero fun α _ ↦ by rw [Nat.lt_one_iff.mp (m α).isLt]; simp
    dsimp only; rw [hfilt, Finset.card_univ, Fintype.card_pi]; simp
  · omega
/-- `P_{𝔲 ∩ 𝔭}(γ) = 0` whenever `⟨γ, x⟩ < 0`. -/
theorem kostantPartitionUP_eq_zero_of_dot_neg {D : VoganZuckermanDatum}
    {γ : Fin (D.sigP + D.sigQ) → ℤ} (hneg : weightDot γ D.grading < 0) :
    kostantPartitionUP D γ = 0 := by unfold kostantPartitionUP; simp [not_le.mpr hneg]
/-- `P_{𝔲 ∩ 𝔭}(γ) = 0` whenever `⟨γ, x⟩ = 0` and `γ ≠ 0`. -/
theorem kostantPartitionUP_eq_zero_of_dot_zero_ne {D : VoganZuckermanDatum}
    {γ : Fin (D.sigP + D.sigQ) → ℤ} (hdot : weightDot γ D.grading = 0) (hne : γ ≠ 0) :
    kostantPartitionUP D γ = 0 := by
  unfold kostantPartitionUP; rw [hdot]; split_ifs
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro m _ hall; apply hne; funext i
    have hi := hall i
    have hz : ∑ α : nilradicalNoncompactRoots D, (m α : ℤ) * rootVector α.1 i = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by have hm0 : (m α).val = 0 := by have := (m α).isLt; omega
                                      rw [hm0]; simp
    simp only [Pi.zero_apply]; omega
  · rfl
/-- Soundness of the finite truncation box for `kostantPartitionUP`. -/
theorem kostantPartitionUP_bound_sound {D : VoganZuckermanDatum}
    {γ : Fin (D.sigP + D.sigQ) → ℤ} (m : nilradicalNoncompactRoots D → ℕ)
    (hm : ∀ i, (∑ α : nilradicalNoncompactRoots D, (m α : ℤ) * rootVector α.1 i) = γ i) :
    0 ≤ weightDot γ D.grading ∧
      ∀ α : nilradicalNoncompactRoots D, m α ≤ (weightDot γ D.grading).toNat := by
  have hcalc : weightDot γ D.grading =
      ∑ α : nilradicalNoncompactRoots D, (m α : ℤ) * (D.grading α.1.1 - D.grading α.1.2) := by
    unfold weightDot; rw [Finset.sum_congr rfl fun i _ ↦ by rw [← hm i]]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; unfold rootVector
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hge : ∀ α : nilradicalNoncompactRoots D,
      (m α : ℤ) ≤ (m α : ℤ) * (D.grading α.1.1 - D.grading α.1.2) := fun α ↦ by
    have := (Finset.mem_filter.mp α.2).2.1; nlinarith [Int.natCast_nonneg (m α)]
  refine ⟨by rw [hcalc]; exact Finset.sum_nonneg fun α _ ↦
      le_trans (Int.natCast_nonneg (m α)) (hge α), fun α ↦ ?_⟩
  have h1 : (m α : ℤ) ≤ weightDot γ D.grading := by
    rw [hcalc]; exact le_trans (hge α) (Finset.single_le_sum
      (fun β _ ↦ le_trans (Int.natCast_nonneg (m β)) (hge β)) (Finset.mem_univ α))
  omega
/-- Exact parity of `2 ρ_c` under `W_K`. -/
@[simp] theorem two_mul_weylShiftRhoC {p q : ℕ} {w : Equiv.Perm (Fin (p + q))}
    (hw : w ∈ compactWeylGroup p q) (i : Fin (p + q)) :
    2 * weylShiftRhoC p q w i = compactTwoRho p q (w⁻¹ i) - compactTwoRho p q i := by
  have hsig : unitarySignature p q (w⁻¹ i) = unitarySignature p q i := by
    simpa using ((Finset.mem_filter.mp hw).2 (w⁻¹ i)).symm
  have heven : compactTwoRho p q (w⁻¹ i) - compactTwoRho p q i =
      2 * ((i.val : ℤ) - ((w⁻¹ i).val : ℤ)) := by
    unfold compactTwoRho; by_cases hi : i.val < p
    · have hwi : (w⁻¹ i).val < p := by rw [← sig_one_iff p q, hsig, sig_one_iff]; exact hi
      simp only [hwi, hi, ↓reduceIte]; ring
    · have hwi : ¬ (w⁻¹ i).val < p := by rw [← sig_neg_one_iff p q, hsig, sig_neg_one_iff]; exact hi
      simp only [hwi, hi, ↓reduceIte]
      rw [show (((w⁻¹ i).val - p : ℕ) : ℤ) = ((w⁻¹ i).val : ℤ) - (p : ℤ) by omega,
        show ((i.val - p : ℕ) : ℤ) = (i.val : ℤ) - (p : ℤ) by omega]; ring
  unfold weylShiftRhoC; rw [heven]; omega
private lemma shifted_strict_antitone {p q : ℕ} {ν : Fin (p + q) → ℤ}
    (hν : IsKDominantWeight p q ν) :
    (∀ r1 r2 : Fin p, r1 < r2 →
      2 * ν (Fin.castAdd q r2) + compactTwoRho p q (Fin.castAdd q r2) <
        2 * ν (Fin.castAdd q r1) + compactTwoRho p q (Fin.castAdd q r1)) ∧
    (∀ r1 r2 : Fin q, r1 < r2 →
      2 * ν (Fin.natAdd p r2) + compactTwoRho p q (Fin.natAdd p r2) <
        2 * ν (Fin.natAdd p r1) + compactTwoRho p q (Fin.natAdd p r1)) := by
  refine ⟨fun r1 r2 hr ↦ ?_, fun r1 r2 hr ↦ ?_⟩
  · have := hν (Fin.castAdd q r1) (Fin.castAdd q r2) hr
      (by rw [(sig_one_iff _ _ _).mpr r1.isLt, (sig_one_iff _ _ _).mpr r2.isLt])
    unfold compactTwoRho; simp only [Fin.val_castAdd, r1.isLt, r2.isLt, ↓reduceIte]
    have : r1.val < r2.val := hr; omega
  · have hlt : Fin.natAdd p r1 < Fin.natAdd p r2 := by
      change p + r1.val < p + r2.val; exact Nat.add_lt_add_left hr p
    have := hν (Fin.natAdd p r1) (Fin.natAdd p r2) hlt
      (by rw [(sig_neg_one_iff _ _ _).mpr (by simp), (sig_neg_one_iff _ _ _).mpr (by simp)])
    unfold compactTwoRho; simp only [Fin.val_natAdd, not_lt.mpr (Nat.le_add_right p _), ↓reduceIte]
    have : r1.val < r2.val := hr; omega
private def restrictPermP {p q : ℕ} (w : Equiv.Perm (Fin (p + q)))
    (hw : w ∈ compactWeylGroup p q) : Equiv.Perm (Fin p) :=
  have hlt : ∀ i, (w i).val < p ↔ i.val < p := fun i ↦ by
    rw [← sig_one_iff, (Finset.mem_filter.mp hw).2 i, sig_one_iff]
  { toFun := fun r ↦ ⟨(w (Fin.castAdd q r)).val, (hlt _).mpr r.isLt⟩
    invFun := fun r ↦ ⟨(w.symm (Fin.castAdd q r)).val, by
      have := hlt (w.symm (Fin.castAdd q r)); simpa [r.isLt] using this.mp⟩
    left_inv := fun r ↦ Fin.ext (by simp [Fin.castAdd])
    right_inv := fun r ↦ Fin.ext (by simp [Fin.castAdd]) }
private def restrictPermQ {p q : ℕ} (w : Equiv.Perm (Fin (p + q)))
    (hw : w ∈ compactWeylGroup p q) : Equiv.Perm (Fin q) :=
  have hlt : ∀ i, (w i).val < p ↔ i.val < p := fun i ↦ by
    rw [← sig_one_iff, (Finset.mem_filter.mp hw).2 i, sig_one_iff]
  have hge : ∀ r : Fin q, p ≤ (w (Fin.natAdd p r)).val := fun _ ↦
    not_lt.mp ((hlt _).not.mpr (by simp))
  have hge' : ∀ r : Fin q, p ≤ (w.symm (Fin.natAdd p r)).val := fun r ↦
    not_lt.mp ((hlt (w.symm (Fin.natAdd p r))).not.mp (by simp))
  { toFun := fun r ↦ ⟨(w (Fin.natAdd p r)).val - p, by
      have := hge r; have := (w (Fin.natAdd p r)).isLt; omega⟩
    invFun := fun r ↦ ⟨(w.symm (Fin.natAdd p r)).val - p, by
      have := hge' r; have := (w.symm (Fin.natAdd p r)).isLt; omega⟩
    left_inv := fun r ↦ Fin.ext (by
      have := hge r; have := (w (Fin.natAdd p r)).isLt
      simp [show Fin.natAdd p ⟨(w (Fin.natAdd p r)).val - p, by omega⟩ = w (Fin.natAdd p r) from
        Fin.ext (by simp; omega)])
    right_inv := fun r ↦ Fin.ext (by
      have := hge' r; have := (w.symm (Fin.natAdd p r)).isLt
      simp [show Fin.natAdd p ⟨(w.symm (Fin.natAdd p r)).val - p, by omega⟩ =
        w.symm (Fin.natAdd p r) from Fin.ext (by simp; omega)]) }
private lemma restrictPermQ_apply {p q : ℕ} {w : Equiv.Perm (Fin (p + q))}
    (hw : w ∈ compactWeylGroup p q) (r : Fin q) :
    Fin.natAdd p (restrictPermQ w hw r) = w (Fin.natAdd p r) := by
  have : ¬ (w (Fin.natAdd p r)).val < p := by
    rw [← sig_neg_one_iff, (Finset.mem_filter.mp hw).2 _, sig_neg_one_iff]; simp
  exact Fin.ext (by dsimp [restrictPermQ]; omega)
private lemma compactWeylGroup_inv_mem {p q : ℕ} {w : Equiv.Perm (Fin (p + q))}
    (hw : w ∈ compactWeylGroup p q) : w⁻¹ ∈ compactWeylGroup p q := by
  simp only [compactWeylGroup, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  intro i; simpa using (hw (w⁻¹ i)).symm
private lemma prefix_sum_perm_le {n : ℕ} (x : Fin n → ℤ)
    (hx : ∀ i j : Fin n, i ≤ j → x j ≤ x i) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k), x (σ i) ≤
      ∑ i ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k), x i := by
  classical
  let A := Finset.univ.filter fun r : Fin n ↦ r ≤ k; let B := A.image σ
  rw [(Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)).symm]
  have hsplit : ∀ S T : Finset (Fin n), ∑ i ∈ S, x i = ∑ i ∈ S \ T, x i + ∑ i ∈ S ∩ T, x i :=
    fun S T ↦ by rw [← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
  have hcard : ((B \ A).card : ℤ) = ((A \ B).card : ℤ) := by
    have h1 := Finset.card_sdiff_add_card_inter A B; have h2 := Finset.card_sdiff_add_card_inter B A
    have hAB : B.card = A.card := Finset.card_image_of_injective A σ.injective
    rw [Finset.inter_comm] at h2; exact_mod_cast (show (B \ A).card = (A \ B).card by omega)
  have hleB : ∑ j ∈ B \ A, x j ≤ ((B \ A).card : ℤ) * x k :=
    (Finset.sum_le_sum fun j hj ↦ hx k j (le_of_lt (by
      simpa [A] using (Finset.mem_sdiff.mp hj).2))).trans (by simp [Finset.sum_const])
  have hgeA : ((A \ B).card : ℤ) * x k ≤ ∑ i ∈ A \ B, x i :=
    (by simp [Finset.sum_const] : ((A \ B).card : ℤ) * x k = ∑ _ ∈ A \ B, x k).trans_le
      (Finset.sum_le_sum fun i hi ↦ hx i k (by simpa [A] using (Finset.mem_sdiff.mp hi).1))
  rw [hcard] at hleB; rw [hsplit A B, hsplit B A, Finset.inter_comm B A]; linarith
private lemma rearrangement_antitone {n : ℕ} (a x : Fin n → ℤ)
    (ha : ∀ i j : Fin n, i ≤ j → a j ≤ a i) (hx : ∀ i j : Fin n, i ≤ j → x j ≤ x i)
    (σ : Equiv.Perm (Fin n)) : ∑ i : Fin n, a i * x (σ i) ≤ ∑ i : Fin n, a i * x i := by
  rcases n with _ | n'; · simp
  have hAbel : ∀ i : Fin (n' + 1), a i = a (Fin.last n') +
      ∑ k : Fin n', if i.val ≤ k.val then a k.castSucc - a k.succ else 0 := by
    intro i; induction hd : n' - i.val generalizing i with
    | zero =>
      obtain rfl : i = Fin.last n' := Fin.ext (by change i.val = n'; omega)
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [not_le.mpr k.isLt], add_zero]
    | succ d ih =>
      let j : Fin (n' + 1) := ⟨i.val + 1, by omega⟩; let k0 : Fin n' := ⟨i.val, by omega⟩
      have hj := ih j (by dsimp [j]; omega)
      have hstep : (∑ k : Fin n', if i.val ≤ k.val then a k.castSucc - a k.succ else 0) =
          (a i - a j) + ∑ k : Fin n', if j.val ≤ k.val then a k.castSucc - a k.succ else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
          show (if i.val ≤ k0.val then a k0.castSucc - a k0.succ else 0) = a i - a j by
            simp only [k0, le_refl, ↓reduceIte]
            rw [show (⟨i.val, _⟩ : Fin n').castSucc = i from Fin.ext rfl,
              show (⟨i.val, _⟩ : Fin n').succ = j from Fin.ext rfl]]
        congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
          show (if j.val ≤ k0.val then a k0.castSucc - a k0.succ else 0) = 0 by simp [j, k0],
          zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k.val ≠ i.val := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        simp [show i.val ≤ k.val ↔ j.val ≤ k.val by dsimp [j]; omega]
      linarith
  have hdiff : ∑ i : Fin (n' + 1), a i * (x i - x (σ i)) =
      a (Fin.last n') * (∑ i : Fin (n' + 1), (x i - x (σ i))) +
      ∑ k : Fin n', (a k.castSucc - a k.succ) *
        (∑ i ∈ Finset.univ.filter (fun r : Fin (n' + 1) ↦ r ≤ k.castSucc), (x i - x (σ i))) := by
    rw [Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hAbel i]; rw [add_mul, Finset.sum_mul],
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ≤ k.castSucc <;> simp [hi, show i.val ≤ k.val ↔ i ≤ k.castSucc from Iff.rfl]
  have hnn : 0 ≤ ∑ i : Fin (n' + 1), a i * (x i - x (σ i)) := by
    rw [hdiff, show ∑ i : Fin (n' + 1), (x i - x (σ i)) = 0 by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ x, sub_self], mul_zero, zero_add]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (by linarith [ha k.castSucc k.succ (Fin.le_iff_val_le_val.mpr (by simp))])
      (by rw [Finset.sum_sub_distrib]; linarith [prefix_sum_perm_le x hx σ k.castSucc])
  have : ∑ i : Fin (n' + 1), a i * (x i - x (σ i)) = (∑ i, a i * x i) - ∑ i, a i * x (σ i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith
/-- Rearrangement inequality for `W_K`: `⟨w(ν + ρ_c) - ρ_c, x⟩ ≤ ⟨ν, x⟩`. -/
theorem dot_grading_weyl_shift_le {D : VoganZuckermanDatum} (hK : IsKOrdered D)
    {ν : Fin (D.sigP + D.sigQ) → ℤ} (hν : IsKDominantWeight D.sigP D.sigQ ν)
    {w : Equiv.Perm (Fin (D.sigP + D.sigQ))} (hw : w ∈ compactWeylGroup D.sigP D.sigQ) :
    weightDot (fun i ↦ ν (w⁻¹ i) + weylShiftRhoC D.sigP D.sigQ w i) D.grading ≤
      weightDot ν D.grading := by
  let a : Fin (D.sigP + D.sigQ) → ℤ := fun i ↦ 2 * ν i + compactTwoRho D.sigP D.sigQ i
  have h2lhs : 2 * weightDot (fun i ↦ ν (w⁻¹ i) + weylShiftRhoC D.sigP D.sigQ w i) D.grading -
      2 * weightDot ν D.grading = (∑ i, a i * D.grading (w i)) - ∑ i, a i * D.grading i := by
    rw [show ∑ i, a i * D.grading (w i) = ∑ i, a (w⁻¹ i) * D.grading i by
      simpa using (Equiv.sum_comp w⁻¹ (fun i ↦ a i * D.grading (w i))).symm]
    unfold weightDot; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := two_mul_weylShiftRhoC hw i; dsimp only [a]
    rw [show 2 * ((ν (w⁻¹ i) + weylShiftRhoC D.sigP D.sigQ w i) * D.grading i) =
      (2 * ν (w⁻¹ i) + 2 * weylShiftRhoC D.sigP D.sigQ w i) * D.grading i by ring, h2]; ring
  have ⟨hsaP, hsaQ⟩ := shifted_strict_antitone hν
  have hP := rearrangement_antitone (fun r : Fin D.sigP ↦ a (Fin.castAdd D.sigQ r))
    (fun r : Fin D.sigP ↦ D.grading (Fin.castAdd D.sigQ r))
    (fun _ _ hr ↦ hr.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ le_of_lt (hsaP _ _ h))
    (fun r1 r2 hr ↦ hr.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦
      hK _ _ h (by rw [(sig_one_iff _ _ _).mpr r1.isLt, (sig_one_iff _ _ _).mpr r2.isLt]))
    (restrictPermP w hw)
  have hQ := rearrangement_antitone (fun r : Fin D.sigQ ↦ a (Fin.natAdd D.sigP r))
    (fun r : Fin D.sigQ ↦ D.grading (Fin.natAdd D.sigP r))
    (fun _ _ hr ↦ hr.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ le_of_lt (hsaQ _ _ h))
    (fun r1 r2 hr ↦ hr.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦
      hK _ _ (by change D.sigP + r1.val < D.sigP + r2.val; exact Nat.add_lt_add_left h D.sigP)
        (by rw [(sig_neg_one_iff _ _ _).mpr (by simp), (sig_neg_one_iff _ _ _).mpr (by simp)]))
    (restrictPermQ w hw)
  have hsum_le : ∑ i, a i * D.grading (w i) ≤ ∑ i, a i * D.grading i := by
    rw [Fin.sum_univ_add (fun i ↦ a i * D.grading (w i)),
      Fin.sum_univ_add (fun i ↦ a i * D.grading i)]
    refine add_le_add ((Finset.sum_congr rfl fun _ _ ↦ by
        rw [show w (Fin.castAdd D.sigQ _) = Fin.castAdd D.sigQ (restrictPermP w hw _) from
          Fin.ext rfl]).trans_le hP)
      ((Finset.sum_congr rfl fun r _ ↦ by rw [← restrictPermQ_apply hw r]).trans_le hQ)
  linarith
private lemma strict_antitone_perm_eq_one {n : ℕ} (f g : Fin n → ℤ)
    (hf : ∀ i j : Fin n, i < j → f j < f i) (hg : ∀ i j : Fin n, i < j → g j < g i)
    (σ : Equiv.Perm (Fin n)) (hfg : ∀ i, f (σ i) = g i) : σ = 1 := by
  have hmono : StrictMono σ := fun i j hij ↦ by
    have h1 : f (σ j) < f (σ i) := by rw [hfg j, hfg i]; exact hg i j hij
    by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
    · exact absurd (σ.injective heq) (ne_of_gt hij)
    · exact lt_asymm h1 (hf (σ j) (σ i) hgt)
  have hge : ∀ i : Fin n, i.val ≤ (σ i).val := fun i ↦ by
    induction hm : i.val generalizing i with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have : (σ ⟨m, by omega⟩).val < (σ i).val := hmono (by change m < i.val; omega)
      have := ih ⟨m, by omega⟩ rfl; omega
  ext i; exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun k : Fin n ↦ k.val)
    (g := fun k : Fin n ↦ (σ k).val) (fun k _ ↦ hge k)).mp
    (Equiv.sum_comp σ (fun k : Fin n ↦ k.val)).symm i (Finset.mem_univ i)).symm
private lemma weyl_shift_eq_imp_eq {p q : ℕ} {ν μ : Fin (p + q) → ℤ}
    (hν : IsKDominantWeight p q ν) (hμ : IsKDominantWeight p q μ)
    {w : Equiv.Perm (Fin (p + q))} (hw : w ∈ compactWeylGroup p q)
    (heq : ∀ i, ν (w⁻¹ i) + weylShiftRhoC p q w i = μ i) : w = 1 ∧ ν = μ := by
  let aν : Fin (p + q) → ℤ := fun i ↦ 2 * ν i + compactTwoRho p q i
  let aμ : Fin (p + q) → ℤ := fun i ↦ 2 * μ i + compactTwoRho p q i
  have ha : ∀ i, aν (w⁻¹ i) = aμ i := fun i ↦ by
    have := heq i; have := two_mul_weylShiftRhoC hw i; dsimp only [aν, aμ]; linarith
  have hwinv := compactWeylGroup_inv_mem hw
  have ⟨hνP, hνQ⟩ := shifted_strict_antitone hν; have ⟨hμP, hμQ⟩ := shifted_strict_antitone hμ
  have hσP : restrictPermP w⁻¹ hwinv = 1 := strict_antitone_perm_eq_one
    (fun r ↦ aν (Fin.castAdd q r)) (fun r ↦ aμ (Fin.castAdd q r)) hνP hμP _ fun r ↦ by
      rw [show Fin.castAdd q (restrictPermP w⁻¹ hwinv r) = w⁻¹ (Fin.castAdd q r) from Fin.ext rfl]
      exact ha _
  have hσQ : restrictPermQ w⁻¹ hwinv = 1 := strict_antitone_perm_eq_one
    (fun r ↦ aν (Fin.natAdd p r)) (fun r ↦ aμ (Fin.natAdd p r)) hνQ hμQ _ fun r ↦ by
      rw [restrictPermQ_apply hwinv r]; exact ha _
  have hw1 : w = 1 := by
    have hinv1 : w⁻¹ = 1 := by
      ext i; by_cases hi : i.val < p
      · simpa [restrictPermP, show Fin.castAdd q ⟨i.val, hi⟩ = i from Fin.ext rfl] using
          congrArg (fun τ : Equiv.Perm (Fin p) ↦ (τ ⟨i.val, hi⟩).val) hσP
      · have hlt : i.val - p < q := by omega
        have h := congrArg
          (fun τ : Equiv.Perm (Fin q) ↦ (Fin.natAdd p (τ ⟨i.val - p, hlt⟩)).val) hσQ
        rwa [restrictPermQ_apply hwinv, Equiv.Perm.one_apply,
          show Fin.natAdd p ⟨i.val - p, hlt⟩ = i from Fin.ext (by simp; omega)] at h
    rw [← inv_inv w, hinv1, inv_one]
  exact ⟨hw1, funext fun i ↦ by have h1 := heq i; rw [hw1] at h1; simpa [weylShiftRhoC] using h1⟩
/-- **Minimal `K`-type multiplicity one** (Vogan--Zuckerman 1984, Thm. 5.3): for every admissible
`A_𝔮(λ)`, `μ(𝔮, λ) = λ + 2 ρ(𝔲 ∩ 𝔭)` occurs with multiplicity `1`. -/
theorem voganZuckerman_minimalKType_multiplicity_one {D : VoganZuckermanDatum}
    (hD : IsVZAdmissible D) : vzBlattnerMult D (minimalKType D) = 1 := by
  have hμ := minimalKType_isKDominant hD; unfold vzBlattnerMult
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (D.sigP + D.sigQ)))]
  · rw [show (fun i ↦ minimalKType D ((1 : Equiv.Perm (Fin (D.sigP + D.sigQ)))⁻¹ i) +
        weylShiftRhoC D.sigP D.sigQ 1 i - minimalKType D i) = 0 by funext i; simp [weylShiftRhoC],
      kostantPartitionUP_zero, map_one]; simp
  · intro w hw hne
    let γ := fun i ↦ minimalKType D (w⁻¹ i) + weylShiftRhoC D.sigP D.sigQ w i - minimalKType D i
    have hdot_le : weightDot γ D.grading ≤ 0 := by
      have := dot_grading_weyl_shift_le hD.1 hμ hw
      have : weightDot γ D.grading = weightDot (fun i ↦ minimalKType D (w⁻¹ i) +
          weylShiftRhoC D.sigP D.sigQ w i) D.grading - weightDot (minimalKType D) D.grading := by
        unfold weightDot; simp only [γ, sub_mul, Finset.sum_sub_distrib]
      linarith
    rcases lt_or_eq_of_le hdot_le with hlt | heq
    · rw [kostantPartitionUP_eq_zero_of_dot_neg hlt]; simp
    · rw [kostantPartitionUP_eq_zero_of_dot_zero_ne heq fun h0 ↦ hne (weyl_shift_eq_imp_eq hμ hμ hw
        fun i ↦ by have := congrFun h0 i; dsimp only [γ, Pi.zero_apply] at this; omega).1]; simp
  · exact fun hnot ↦ (hnot (by simp [compactWeylGroup])).elim
/-- **Uniqueness of the minimal `K`-type**: for admissible `D`, no other `K`-dominant weight `ν`
with `⟨ν, x⟩ ≤ ⟨μ(𝔮, λ), x⟩` appears in `A_𝔮(λ)`. -/
theorem voganZuckerman_kType_vanish_below_minimal {D : VoganZuckermanDatum}
    (hD : IsVZAdmissible D) {ν : Fin (D.sigP + D.sigQ) → ℤ}
    (hν : IsKDominantWeight D.sigP D.sigQ ν)
    (hbelow : weightDot ν D.grading < weightDot (minimalKType D) D.grading ∨
      (weightDot ν D.grading = weightDot (minimalKType D) D.grading ∧ ν ≠ minimalKType D)) :
    vzBlattnerMult D ν = 0 := by
  have hμ := minimalKType_isKDominant hD; unfold vzBlattnerMult
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  let γ := fun i ↦ ν (w⁻¹ i) + weylShiftRhoC D.sigP D.sigQ w i - minimalKType D i
  have : weightDot γ D.grading = weightDot (fun i ↦ ν (w⁻¹ i) +
      weylShiftRhoC D.sigP D.sigQ w i) D.grading - weightDot (minimalKType D) D.grading := by
    unfold weightDot; simp only [γ, sub_mul, Finset.sum_sub_distrib]
  have := dot_grading_weyl_shift_le hD.1 hν hw
  rcases hbelow with hlt | ⟨heq, hne⟩
  · rw [kostantPartitionUP_eq_zero_of_dot_neg (by linarith)]; simp
  · rcases lt_or_eq_of_le (show weightDot γ D.grading ≤ 0 by linarith) with hneg | hz
    · rw [kostantPartitionUP_eq_zero_of_dot_neg hneg]; simp
    · rw [kostantPartitionUP_eq_zero_of_dot_zero_ne hz fun h0 ↦ hne (weyl_shift_eq_imp_eq hν hμ hw
        fun i ↦ by have := congrFun h0 i; dsimp only [γ, Pi.zero_apply] at this; omega).2]; simp
end MinimalKType

/-! ### Matsushima--Vogan--Zuckerman Bridge -/
section MatsushimaBridge
/-- Number of indices strictly preceding `i` in the non-increasing parabolic order of `V.grading`
(`x_i < x_j`, breaking ties by `j < i`). -/
@[expose] def vzGradingRank (V : VoganZuckermanDatum) (i : Fin (V.sigP + V.sigQ)) : ℕ :=
  (Finset.univ.filter fun j : Fin (V.sigP + V.sigQ) ↦
    V.grading i < V.grading j ∨ (V.grading i = V.grading j ∧ j < i)).card
/-- Twice the parabolic positive root sum `2 ρ(𝔮(x))` for `V`. -/
@[expose] def vzTwoRho (V : VoganZuckermanDatum) (i : Fin (V.sigP + V.sigQ)) : ℤ :=
  ((V.sigP + V.sigQ : ℤ) - 1) - 2 * (vzGradingRank V i : ℤ)
/-- Parabolic Casimir eigenvalue `∑_i V.weight_i (V.weight_i + (2 ρ(𝔮(x)))_i)`. -/
@[expose] def vzCasimirEigenvalue (V : VoganZuckermanDatum) : ℤ :=
  ∑ i : Fin (V.sigP + V.sigQ), V.weight i * (V.weight i + vzTwoRho V i)
/-- Compatibility of a Vogan--Zuckerman packet `V` with `(p, q, lam)`: matching signature,
admissibility, and Weyl-twisted weight matching `V.weight j = dualWeight lam (w j)` for the
permutation `w` sorting `V.grading` into non-increasing order (breaking ties by index). -/
@[expose] def IsCompatibleVZPacket (p q : ℕ) (lam : Fin (p + q) → ℤ)
    (V : VoganZuckermanDatum) : Prop :=
  ∃ (hp : V.sigP = p) (hq : V.sigQ = q) (w : Equiv.Perm (Fin (p + q))),
    IsVZAdmissible V ∧
    (∀ j : Fin (p + q), (w j).val = vzGradingRank V (j.cast (by rw [hp, hq]))) ∧
    (∀ j : Fin (p + q), V.weight (j.cast (by rw [hp, hq])) = dualWeight lam (w j))
/-- A compatible Vogan--Zuckerman packet has parabolic Casimir eigenvalue
`vzCasimirEigenvalue V = casimirEigenvalue (p + q) (dualWeight lam)`. -/
theorem isCompatibleVZPacket_casimir_eq {p q : ℕ} {lam : Fin (p + q) → ℤ}
    {V : VoganZuckermanDatum} (h : IsCompatibleVZPacket p q lam V) :
    vzCasimirEigenvalue V = casimirEigenvalue (p + q) (dualWeight lam) := by
  rcases h with ⟨hp, hq, w, _, hw, hwt⟩
  rcases V with ⟨p', q', x, wt⟩; dsimp only at hp hq hw hwt; subst hp; subst hq
  simp only [Fin.cast_refl, id_eq] at hw hwt; unfold vzCasimirEigenvalue
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Equiv.sum_comp w fun r ↦ dualWeight lam r * (dualWeight lam r + glTwoRho (p' + q') r))
  dsimp only; rw [hwt j]; congr 2; unfold vzTwoRho; rw [← hw j, ← Nat.cast_add]; rfl
/-- Bridge predicate linking a general `MatsushimaDecompositionDatum` `D` (allowing nonzero
differentials and Casimir-mismatched components) to compatible Vogan--Zuckerman packets. -/
@[expose] def IsVoganZuckermanBridge {ι : Type u} (D : MatsushimaDecompositionDatum ι)
    (packets : ι → VoganZuckermanDatum) : Prop :=
  IsMatsushimaDecomposition D ∧ (∀ π ∈ D.spectrum, HasCasimirHomotopy D π) ∧
  (∀ π ∈ D.spectrum,
    D.repCasimir π = (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ) →
      IsCompatibleVZPacket D.sigP D.sigQ D.coeffWeight (packets π)) ∧
  (∀ π ∈ D.spectrum, IsVZAdmissible (packets π) →
    D.repCasimir π = (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ) →
    D.repCasimir π = (vzCasimirEigenvalue (packets π) : ℂ) →
      ∀ i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1),
        matsushimaRepCohomologyDim D π i = vzCohomologyDim (packets π) i.val)
/-- **Matsushima--Vogan--Zuckerman Betti formula** on a general Matsushima datum `D`. -/
theorem matsushima_voganZuckerman_betti_formula {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} {packets : ι → VoganZuckermanDatum}
    (h : IsVoganZuckermanBridge D packets) (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) :
    matsushimaTotalCohomologyDim D i =
      ∑ π ∈ D.spectrum with
          D.repCasimir π = (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ),
        D.multiplicity π * vzCohomologyDim (packets π) i.val := by
  let _ := Classical.decEq ι; rcases h with ⟨hD, hKuga, hcompat, hcoh⟩
  rw [matsushima_cohomology_dim_eq_sum_casimirMatched hD hKuga i]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_; simp only [Finset.mem_filter] at hπ
  have hc := hcompat π hπ.1 hπ.2
  rw [hcoh π hπ.1 (by rcases hc with ⟨_, _, _, h, _, _⟩; exact h) hπ.2
    (by rw [isCompatibleVZPacket_casimir_eq hc]; exact hπ.2) i]
/-- **Cohomology vanishing outside the Vogan--Zuckerman degree range** on general `D`. -/
theorem matsushima_voganZuckerman_vanishing_below_minBottom {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} {packets : ι → VoganZuckermanDatum}
    (h : IsVoganZuckermanBridge D packets) (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1))
    (hout : ∀ π ∈ D.spectrum,
      D.repCasimir π = (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ) →
        D.multiplicity π ≠ 0 → i.val < vzBottomDegree (packets π) ∨
          symmetricSpaceRealDim D.sigP D.sigQ - vzBottomDegree (packets π) < i.val) :
    matsushimaTotalCohomologyDim D i = 0 := by
  let _ := Classical.decEq ι; rw [matsushima_voganZuckerman_betti_formula h i]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_; simp only [Finset.mem_filter] at hπ
  by_cases hm : D.multiplicity π = 0
  · simp [hm]
  · rcases h.2.2.1 π hπ.1 hπ.2 with ⟨hp, hq, _, _, _, _⟩
    have h0 : vzCohomologyDim (packets π) i.val = 0 := by
      by_contra hne; have hr := (voganZuckerman_cohomology_degree_range (packets π) i.val).mp hne
      rcases hout π hπ.1 hπ.2 hm with hlt | hgt; · omega
      · rw [hp, hq] at hr; omega
    simp [h0]
/-- Cochain dimensions `(1, 1, 0, ..., 0)` (when `1 ≤ 2pq`) of the Casimir-mismatched component. -/
@[expose] def vzAcyclicDim (p q : ℕ) (i : Fin (symmetricSpaceRealDim p q + 1)) : ℕ :=
  if 1 ≤ symmetricSpaceRealDim p q ∧ i.val < 2 then 1 else 0
/-- Differential `d^0 = Id` (when `1 ≤ 2pq`, else `0`) on the Casimir-mismatched component. -/
@[expose] def vzAcyclicDiff (p q : ℕ) (i : Fin (symmetricSpaceRealDim p q)) :
    (Fin (vzAcyclicDim p q i.castSucc) → ℂ) →ₗ[ℂ] (Fin (vzAcyclicDim p q i.succ) → ℂ) :=
  if hi : i.val = 0 then
    ⟨⟨fun v j ↦ v ⟨j.val, by have h1 : 1 ≤ symmetricSpaceRealDim p q := by have := i.isLt; omega
                             have := j.isLt; simp_all [vzAcyclicDim]⟩,
      fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  else 0
/-- Mixed `MatsushimaDecompositionDatum (Option ι)` combining Vogan--Zuckerman packets (`some π`,
Casimir `κ(λ^*)`) with a nonzero-differential Casimir-mismatched component (`none`, `κ(λ^*)+1`). -/
@[expose] noncomputable def vzMatsushimaDatum {ι : Type u} [DecidableEq ι] (p q : ℕ)
    (lam : Fin (p + q) → ℤ) (S : Finset ι) (m : ι → ℕ) (packets : ι → VoganZuckermanDatum) :
    MatsushimaDecompositionDatum (Option ι) :=
  let e : ∀ i : Fin (symmetricSpaceRealDim p q + 1),
      (Fin (vzAcyclicDim p q i + ∑ π ∈ S, m π * vzCohomologyDim (packets π) i.val) → ℂ) ≃ₗ[ℂ]
        (∀ x : (insert none (S.image some) : Finset (Option ι)), Fin (Option.elim x.1 1 m) →
          Fin (Option.elim x.1 (vzAcyclicDim p q i)
            (fun π ↦ vzCohomologyDim (packets π) i.val)) → ℂ) :=
    fun i ↦ LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype ℂ]
      simp_rw [show ∀ x : (insert none (S.image some) : Finset (Option ι)),
          Module.finrank ℂ (Fin (Option.elim x.1 1 m) → Fin (Option.elim x.1 (vzAcyclicDim p q i)
            (fun π ↦ vzCohomologyDim (packets π) i.val)) → ℂ) = Option.elim x.1 1 m *
            Option.elim x.1 (vzAcyclicDim p q i) (fun π ↦ vzCohomologyDim (packets π) i.val) from
        fun x ↦ by rw [Module.finrank_pi_fintype ℂ]; simp]
      rw [Finset.sum_coe_sort (insert none (S.image some)) (fun x ↦ Option.elim x 1 m *
          Option.elim x (vzAcyclicDim p q i) (fun π ↦ vzCohomologyDim (packets π) i.val)),
        Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]; simp)
  let rDiff : ∀ x : Option ι, ∀ i : Fin (symmetricSpaceRealDim p q),
      (Fin (Option.elim x (vzAcyclicDim p q i.castSucc)
        (fun π ↦ vzCohomologyDim (packets π) i.castSucc.val)) → ℂ) →ₗ[ℂ]
      (Fin (Option.elim x (vzAcyclicDim p q i.succ)
        (fun π ↦ vzCohomologyDim (packets π) i.succ.val)) → ℂ) :=
    fun | none => vzAcyclicDiff p q | some _ => fun _ ↦ 0
  { sigP := p, sigQ := q, coeffWeight := lam, spectrum := insert none (S.image some),
    multiplicity := fun x ↦ Option.elim x 1 m,
    repCasimir := fun x ↦ Option.elim x ((casimirEigenvalue (p + q) (dualWeight lam) : ℂ) + 1)
      (fun _ ↦ (casimirEigenvalue (p + q) (dualWeight lam) : ℂ)),
    repCochainDim := fun x i ↦ Option.elim x (vzAcyclicDim p q i)
      (fun π ↦ vzCohomologyDim (packets π) i.val),
    repDiff := rDiff,
    totalCochainDim := fun i ↦
      vzAcyclicDim p q i + ∑ π ∈ S, m π * vzCohomologyDim (packets π) i.val,
    totalDiff := fun i ↦ ((e i.succ).symm : _ →ₗ[ℂ] _) ∘ₗ
      (directSumDiff (F := fun (x : (insert none (S.image some) : Finset (Option ι))) j ↦
          Fin (Option.elim x.1 1 m) → Fin (Option.elim x.1 (vzAcyclicDim p q j)
              (fun π ↦ vzCohomologyDim (packets π) j.val)) → ℂ)
        (fun x ↦ replicateDiff (C := fun j ↦ Fin (Option.elim x.1 (vzAcyclicDim p q j)
              (fun π ↦ vzCohomologyDim (packets π) j.val)) → ℂ)
          (Option.elim x.1 1 m) (rDiff x.1)) i) ∘ₗ (e i.castSucc : _ →ₗ[ℂ] _),
    decompEquiv := e }
/-- `vzMatsushimaDatum` satisfies `IsMatsushimaDecomposition` (including its nonzero differential
on the Casimir-mismatched component). -/
theorem isMatsushimaDecomposition_vzMatsushimaDatum {ι : Type u} [DecidableEq ι] (p q : ℕ)
    (lam : Fin (p + q) → ℤ) (S : Finset ι) (m : ι → ℕ) (packets : ι → VoganZuckermanDatum) :
    IsMatsushimaDecomposition (vzMatsushimaDatum p q lam S m packets) := by
  let D := vzMatsushimaDatum p q lam S m packets
  have hrep : ∀ x ∈ D.spectrum,
      IsCochainComplex (C := fun i ↦ Fin (D.repCochainDim x i) → ℂ) (D.repDiff x) := by
    intro x _ i j hij v; cases x with
    | some _ => rfl
    | none =>
      have hj : j.val ≠ 0 := by have := congrArg Fin.val hij; simp at this; omega
      change vzAcyclicDiff p q j _ = 0; unfold vzAcyclicDiff
      rw [dite_eq_right_iff.mpr fun h ↦ (hj h).elim]; rfl
  have hiso : IsCochainIso (C := fun i ↦ Fin (D.totalCochainDim i) → ℂ)
      (D := fun i ↦ ∀ x : D.spectrum, Fin (D.multiplicity x.1) → Fin (D.repCochainDim x.1 i) → ℂ)
      D.totalDiff (directSumDiff (F := fun (x : D.spectrum) j ↦
          Fin (D.multiplicity x.1) → Fin (D.repCochainDim x.1 j) → ℂ)
        fun x ↦ replicateDiff (C := fun j ↦ Fin (D.repCochainDim x.1 j) → ℂ)
          (D.multiplicity x.1) (D.repDiff x.1)) D.decompEquiv :=
    fun i v ↦ (D.decompEquiv i.succ).apply_symm_apply _
  refine ⟨fun i j hij v ↦ ?_, hrep, hiso⟩
  apply (D.decompEquiv j.succ).injective; rw [map_zero, hiso j]
  have hc : ∀ (a b : Fin (symmetricSpaceRealDim p q + 1)) (hab : a = b) u,
      D.decompEquiv b (Eq.mp (congrArg (fun k ↦ Fin (D.totalCochainDim k) → ℂ) hab) u) =
      Eq.mp (congrArg (fun k ↦ ∀ x : D.spectrum, Fin (D.multiplicity x.1) →
        Fin (D.repCochainDim x.1 k) → ℂ) hab) (D.decompEquiv a u) := by
    intro _ _ hab _; subst hab; rfl
  rw [hc i.succ j.castSucc hij (D.totalDiff i v), hiso i v]
  exact isCochainComplex_directSumDiff (𝕜 := ℂ) (F := fun (x : D.spectrum) j ↦
      Fin (D.multiplicity x.1) → Fin (D.repCochainDim x.1 j) → ℂ)
    (fun x ↦ isCochainComplex_directSumDiff (𝕜 := ℂ) (F := fun (_ : Fin (D.multiplicity x.1)) j ↦
      Fin (D.repCochainDim x.1 j) → ℂ) fun _ ↦ hrep x.1 x.2) i j hij (D.decompEquiv i.castSucc v)
private lemma isNullHomotopic_zero_diff_C {N : ℕ} (dims : Fin (N + 1) → ℕ) :
    IsNullHomotopicWithScalar (𝕜 := ℂ) (C := fun i ↦ Fin (dims i) → ℂ) (fun _ ↦ 0) 0 := by
  refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩; dsimp only; simp only [LinearMap.comp_zero, zero_smul]
  rw [Fin.cases (motive := fun k ↦ Fin.cases (motive := fun j ↦ (Fin (dims j) → ℂ) →ₗ[ℂ]
      (Fin (dims j) → ℂ)) 0 (fun _ ↦ 0) k = 0) rfl (fun _ ↦ rfl) i,
    Fin.lastCases (motive := fun k ↦ Fin.lastCases (motive := fun j ↦ (Fin (dims j) → ℂ) →ₗ[ℂ]
      (Fin (dims j) → ℂ)) 0 (fun _ ↦ 0) k = 0)
      Fin.lastCases_last (fun j ↦ Fin.lastCases_castSucc j) i, add_zero]
private lemma isNullHomotopic_vzAcyclic (p q : ℕ) :
    IsNullHomotopicWithScalar (𝕜 := ℂ) (C := fun i ↦ Fin (vzAcyclicDim p q i) → ℂ)
      (vzAcyclicDiff p q) 1 := by
  let h0 : ∀ i : Fin (symmetricSpaceRealDim p q),
      (Fin (vzAcyclicDim p q i.succ) → ℂ) →ₗ[ℂ] (Fin (vzAcyclicDim p q i.castSucc) → ℂ) :=
    fun i ↦ if hi : i.val = 0 then
      ⟨⟨fun v j ↦ v ⟨j.val, by have h1 : 1 ≤ symmetricSpaceRealDim p q := by have := i.isLt; omega
                               have := j.isLt; simp_all [vzAcyclicDim]⟩,
        fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ else 0
  refine ⟨h0, fun i ↦ ?_⟩; rw [one_smul]; apply LinearMap.ext; intro v; ext j
  by_cases hN : 1 ≤ symmetricSpaceRealDim p q
  · by_cases hi0 : i.val = 0
    · obtain rfl : i = (⟨0, hN⟩ : Fin (symmetricSpaceRealDim p q)).castSucc := Fin.ext hi0
      rw [LinearMap.add_apply, Fin.lastCases_castSucc]
      change (0 : (Fin _ → ℂ) →ₗ[ℂ] (Fin _ → ℂ)) v j + _ = v j
      rw [LinearMap.zero_apply, Pi.zero_apply, zero_add]; simp [vzAcyclicDiff, h0]; rfl
    · by_cases hi1 : i.val = 1
      · obtain rfl : i = (⟨0, hN⟩ : Fin (symmetricSpaceRealDim p q)).succ := Fin.ext hi1
        have hR : Fin.lastCases (motive := fun k ↦ (Fin (vzAcyclicDim p q k) → ℂ) →ₗ[ℂ]
            (Fin (vzAcyclicDim p q k) → ℂ)) 0 (fun m ↦ (h0 m).comp (vzAcyclicDiff p q m))
            (⟨0, hN⟩ : Fin (symmetricSpaceRealDim p q)).succ = 0 := by
          by_cases hN2 : 2 ≤ symmetricSpaceRealDim p q
          · rw [show (⟨0, hN⟩ : Fin (symmetricSpaceRealDim p q)).succ =
              (⟨1, hN2⟩ : Fin (symmetricSpaceRealDim p q)).castSucc from Fin.ext rfl,
              Fin.lastCases_castSucc]; simp [h0]
          · rw [show (⟨0, hN⟩ : Fin (symmetricSpaceRealDim p q)).succ =
              Fin.last (symmetricSpaceRealDim p q) from Fin.ext (by simp; omega),
              Fin.lastCases_last]
        rw [LinearMap.add_apply, hR, LinearMap.zero_apply, add_zero, Fin.cases_succ]
        simp [vzAcyclicDiff, h0]; rfl
      · have := j.isLt; simp [vzAcyclicDim, show ¬ i.val < 2 by omega] at this
  · have := j.isLt; simp [vzAcyclicDim, hN] at this
/-- For any compatible Vogan--Zuckerman packets on `S` and arbitrary packet `nonePacket` on the
Casimir-mismatched component `none`, `vzMatsushimaDatum` inhabits `IsVoganZuckermanBridge`. -/
theorem isVoganZuckermanBridge_vzMatsushimaDatum {ι : Type u} [DecidableEq ι] (p q : ℕ)
    (lam : Fin (p + q) → ℤ) (S : Finset ι) (m : ι → ℕ) (packets : ι → VoganZuckermanDatum)
    (nonePacket : VoganZuckermanDatum)
    (hcompat : ∀ π ∈ S, IsCompatibleVZPacket p q lam (packets π)) :
    IsVoganZuckermanBridge (vzMatsushimaDatum p q lam S m packets)
      (fun x ↦ Option.elim x nonePacket packets) := by
  refine ⟨isMatsushimaDecomposition_vzMatsushimaDatum p q lam S m packets, ?_, ?_, ?_⟩
  · intro x _; cases x with
    | some π =>
      change IsNullHomotopicWithScalar (𝕜 := ℂ) (C := fun j ↦ Fin (vzCohomologyDim (packets π)
        j.val) → ℂ) (fun _ ↦ 0) ((casimirEigenvalue (p + q) (dualWeight lam) : ℂ) -
          (casimirEigenvalue (p + q) (dualWeight lam) : ℂ))
      rw [sub_self]; exact isNullHomotopic_zero_diff_C (fun j ↦ vzCohomologyDim (packets π) j.val)
    | none =>
      change IsNullHomotopicWithScalar (𝕜 := ℂ) (C := fun j ↦ Fin (vzAcyclicDim p q j) → ℂ)
        (vzAcyclicDiff p q) (((casimirEigenvalue (p + q) (dualWeight lam) : ℂ) + 1) -
          (casimirEigenvalue (p + q) (dualWeight lam) : ℂ))
      rw [add_sub_cancel_left]; exact isNullHomotopic_vzAcyclic p q
  · intro x hx hcas; cases x with
    | none => simp [vzMatsushimaDatum] at hcas
    | some π => exact hcompat π (by simpa [vzMatsushimaDatum] using hx)
  · intro x _ _ hcas _ i; cases x with
    | none => simp [vzMatsushimaDatum] at hcas
    | some π =>
      exact finrank_cochainCohomology_zero_diff (fun j ↦ vzCohomologyDim (packets π) j.val) i
end MatsushimaBridge

/-! ### Zero-Binder Ground Evaluations and Drop-One Sharpness Counterexamples -/
section GroundAndSharpness
private lemma compactWeylGroup_2_1 :
    compactWeylGroup 2 1 = {1, Equiv.swap (0 : Fin (2 + 1)) 1} := by
  ext w; simp only [compactWeylGroup, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hw ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> intro i <;> fin_cases i <;> decide⟩
  have hw2 : w 2 = 2 := Fin.ext (by
    have : ¬ (w 2).val < 2 := by rw [← sig_neg_one_iff 2 1, hw 2]; decide
    have := (w 2).isLt; change (w 2).val = 2; omega)
  have h0lt : (w 0).val < 2 := by rw [← sig_one_iff 2 1, hw 0]; decide
  have h1lt : (w 1).val < 2 := by rw [← sig_one_iff 2 1, hw 1]; decide
  have h01 : (w 0).val ≠ (w 1).val := fun hv ↦ by have := w.injective (Fin.ext hv); simp at this
  by_cases h0 : (w 0).val = 0
  · left; ext i; fin_cases i <;>
      [exact h0; (change (w 1).val = 1; omega); exact congrArg Fin.val hw2]
  · right; ext i; fin_cases i <;>
      [(change (w 0).val = 1; omega); (change (w 1).val = 0; omega); exact congrArg Fin.val hw2]
private lemma vzBlattnerMult_2_1 (x lam ν : Fin (2 + 1) → ℤ) :
    vzBlattnerMult ⟨2, 1, x, lam⟩ ν =
      (kostantPartitionUP ⟨2, 1, x, lam⟩ (fun i ↦ ν i - minimalKType ⟨2, 1, x, lam⟩ i) : ℤ) -
      (kostantPartitionUP ⟨2, 1, x, lam⟩ (fun i ↦ ν ((Equiv.swap (0 : Fin (2 + 1)) 1)⁻¹ i) +
        weylShiftRhoC 2 1 (Equiv.swap (0 : Fin (2 + 1)) 1) i -
        minimalKType ⟨2, 1, x, lam⟩ i) : ℤ) := by
  unfold vzBlattnerMult; rw [compactWeylGroup_2_1,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin (2 + 1))) ≠ Equiv.swap 0 1),
    show (Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 + 1))) : ℤ) = 1 by simp,
    show (Equiv.Perm.sign (Equiv.swap (0 : Fin (2 + 1)) 1) : ℤ) = -1 by
      rw [Equiv.Perm.sign_swap (by decide)]; rfl,
    show (fun i ↦ ν ((1 : Equiv.Perm (Fin (2 + 1)))⁻¹ i) + weylShiftRhoC 2 1 1 i -
      minimalKType ⟨2, 1, x, lam⟩ i) = fun i ↦ ν i - minimalKType ⟨2, 1, x, lam⟩ i by
      funext i; simp [weylShiftRhoC]]; ring
private lemma vzBlattnerMult_2_1_zero {x lam : Fin (2 + 1) → ℤ}
    (hswap : (fun i : Fin (2 + 1) ↦ minimalKType ⟨2, 1, x, lam⟩
      ((Equiv.swap (0 : Fin (2 + 1)) 1)⁻¹ i) + weylShiftRhoC 2 1 (Equiv.swap 0 1) i -
      minimalKType ⟨2, 1, x, lam⟩ i) = 0) :
    vzBlattnerMult ⟨2, 1, x, lam⟩ (minimalKType ⟨2, 1, x, lam⟩) = 0 := by
  rw [vzBlattnerMult_2_1, show (fun i ↦ minimalKType ⟨2, 1, x, lam⟩ i -
    minimalKType ⟨2, 1, x, lam⟩ i) = 0 by funext i; simp, hswap, kostantPartitionUP_zero]; norm_num
private abbrev vzU21Ladder : VoganZuckermanDatum := ⟨2, 1, ![1, 0, 0], 0⟩
/-- Ground evaluation on `U(2, 1)` holomorphic ladder representation (`x = (1, 0, 0)`, `λ = 0`). -/
theorem voganZuckerman_ground_unitary21_ladder :
    ∃ (x lam : Fin (2 + 1) → ℤ),
      let D : VoganZuckermanDatum := ⟨2, 1, x, lam⟩
      IsVZAdmissible D ∧ vzHolShift D = 1 ∧ vzAntiholShift D = 0 ∧ vzBottomDegree D = 1 ∧
      vzLeviComplexDim D = 1 ∧ minimalKType D = ![1, 0, -1] ∧
      vzBlattnerMult D (minimalKType D) = 1 ∧ vzBlattnerMult D ![2, 0, -2] = 1 ∧
      vzCohomologyDim D 0 = 0 ∧ vzCohomologyDim D 1 = 1 ∧ vzCohomologyDim D 2 = 0 ∧
      vzCohomologyDim D 3 = 1 ∧ vzCohomologyDim D 4 = 0 ∧ vzEulerChar D = -2 := by
  have hadm : IsVZAdmissible vzU21Ladder :=
    ⟨fun i j hij hs ↦ by revert hij hs; fin_cases i <;> fin_cases j <;> decide,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩
  have hRp : vzHolShift vzU21Ladder = 1 := by decide
  have hRm : vzAntiholShift vzU21Ladder = 0 := by decide
  have hR : vzBottomDegree vzU21Ladder = 1 := by rw [vzBottomDegree_eq_hol_add_antihol, hRp, hRm]
  have hL : vzLeviComplexDim vzU21Ladder = 1 := by
    have := vzBottomDegree_add_leviComplexDim vzU21Ladder; change _ + _ = 2 * 1 at this; omega
  have hmult2 : vzBlattnerMult vzU21Ladder ![2, 0, -2] = 1 := by
    rw [vzBlattnerMult_2_1,
      show (fun i : Fin (2 + 1) ↦ (![2, 0, -2] : Fin (2 + 1) → ℤ) i -
        minimalKType ⟨2, 1, ![1, 0, 0], 0⟩ i) = ![1, 0, -1] by ext i; fin_cases i <;> decide,
      show (fun i : Fin (2 + 1) ↦ (![2, 0, -2] : Fin (2 + 1) → ℤ)
        ((Equiv.swap (0 : Fin (2 + 1)) 1)⁻¹ i) + weylShiftRhoC 2 1 (Equiv.swap 0 1) i -
        minimalKType ⟨2, 1, ![1, 0, 0], 0⟩ i) = ![-2, 3, -1] by ext i; fin_cases i <;> decide,
      show kostantPartitionUP vzU21Ladder ![1, 0, -1] = 1 by decide,
      kostantPartitionUP_eq_zero_of_dot_neg (D := vzU21Ladder) (by decide)]; norm_num
  have h0 : vzCohomologyDim vzU21Ladder 0 = 0 := by
    by_contra h; have := ((voganZuckerman_cohomology_degree_range _ 0).mp h).1; omega
  have h1 : vzCohomologyDim vzU21Ladder 1 = 1 := hR ▸ vzCohomologyDim_bottom vzU21Ladder
  have h2 : vzCohomologyDim vzU21Ladder 2 = 0 := by
    by_contra h; have ⟨_, _, ⟨_, _⟩⟩ := (voganZuckerman_cohomology_degree_range _ 2).mp h; omega
  have h3 : vzCohomologyDim vzU21Ladder 3 = 1 := (show 3 = symmetricSpaceRealDim 2 1 -
    vzBottomDegree vzU21Ladder by change 3 = 2 * (2 * 1) - _; omega) ▸ vzCohomologyDim_top _
  have h4 : vzCohomologyDim vzU21Ladder 4 = 0 := by
    by_contra h; have := ((voganZuckerman_cohomology_degree_range _ 4).mp h).2.1
    change 4 ≤ 2 * (2 * 1) - vzBottomDegree vzU21Ladder at this; omega
  exact ⟨![1, 0, 0], 0, hadm, hRp, hRm, hR, hL, by ext i; fin_cases i <;> decide,
    voganZuckerman_minimalKType_multiplicity_one hadm, hmult2, h0, h1, h2, h3, h4, by
      change ∑ i : Fin 5, (-1 : ℤ) ^ i.val * (vzCohomologyDim vzU21Ladder i.val : ℤ) = -2
      rw [Fin.sum_univ_five]; simp [h0, h1, h2, h3, h4]⟩
private abbrev vzU22Hol : VoganZuckermanDatum := ⟨2, 2, ![1, 1, 0, 0], 0⟩
/-- Ground evaluation on `U(2, 2)` holomorphic discrete series (`x = (1, 1, 0, 0)`, `λ = 0`). -/
theorem voganZuckerman_ground_unitary22_holomorphic :
    ∃ (x lam : Fin (2 + 2) → ℤ),
      let D : VoganZuckermanDatum := ⟨2, 2, x, lam⟩
      IsVZAdmissible D ∧ vzHolShift D = 4 ∧ vzAntiholShift D = 0 ∧ vzBottomDegree D = 4 ∧
      vzLeviComplexDim D = 0 ∧ minimalKType D = ![2, 2, -2, -2] ∧
      vzBlattnerMult D (minimalKType D) = 1 ∧
      vzCohomologyDim D 4 = 1 ∧ vzCohomologyDim D 3 = 0 ∧ vzEulerChar D = 1 := by
  have hadm : IsVZAdmissible vzU22Hol :=
    ⟨fun i j h s ↦ by revert h s; fin_cases i <;> fin_cases j <;> decide,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩
  have hRp : vzHolShift vzU22Hol = 4 := by decide
  have hRm : vzAntiholShift vzU22Hol = 0 := by decide
  have hR : vzBottomDegree vzU22Hol = 4 := by rw [vzBottomDegree_eq_hol_add_antihol, hRp, hRm]
  have hL : vzLeviComplexDim vzU22Hol = 0 := by
    have := vzBottomDegree_add_leviComplexDim vzU22Hol; change _ + _ = 2 * 2 at this; omega
  have h4 : vzCohomologyDim vzU22Hol 4 = 1 := hR ▸ vzCohomologyDim_bottom vzU22Hol
  exact ⟨![1, 1, 0, 0], 0, hadm, hRp, hRm, hR, hL, by ext i; fin_cases i <;> decide,
    voganZuckerman_minimalKType_multiplicity_one hadm, h4,
    by by_contra h; have := ((voganZuckerman_cohomology_degree_range vzU22Hol 3).mp h).1; omega, by
      have honly := (vzCohomology_middle_only_iff_compact_levi vzU22Hol).mpr hL; unfold vzEulerChar
      rw [Finset.sum_eq_single (⟨4, by decide⟩ : Fin (symmetricSpaceRealDim 2 2 + 1))
        (fun i _ hne ↦ by simp [show vzCohomologyDim vzU22Hol i.val = 0 by
          by_contra hnz; exact hne (Fin.ext ((honly i.val).mp hnz))])
        (fun hn ↦ (hn (Finset.mem_univ _)).elim)]
      change (-1 : ℤ) ^ 4 * (vzCohomologyDim vzU22Hol 4 : ℤ) = 1; rw [h4]; norm_num⟩
private abbrev vzDropKOrd : VoganZuckermanDatum := ⟨2, 1, ![0, 1, 0], 0⟩
/-- **Drop-one sharpness (`IsKOrdered`)**: dropping `K`-ordering breaks multiplicity one. -/
theorem voganZuckerman_sharpness_drop_kOrdered :
    ∃ D : VoganZuckermanDatum, IsLeviCharacter D ∧ IsGoodRange D ∧ ¬ IsKOrdered D ∧
      vzBlattnerMult D (minimalKType D) = 0 :=
  ⟨vzDropKOrd, fun _ _ _ ↦ rfl, fun _ _ _ ↦ le_rfl,
    fun hK ↦ by have := hK 0 1 (by decide) (by decide); simp at this,
    vzBlattnerMult_2_1_zero (by funext i; fin_cases i <;> decide)⟩
private abbrev vzDropGood : VoganZuckermanDatum := ⟨2, 1, ![1, 0, 0], ![-2, 0, 0]⟩
/-- **Drop-one sharpness (`IsGoodRange`)**: dropping good range breaks dominance and mult one. -/
theorem voganZuckerman_sharpness_drop_goodRange :
    ∃ D : VoganZuckermanDatum, IsKOrdered D ∧ IsLeviCharacter D ∧ ¬ IsGoodRange D ∧
      ¬ IsKDominantWeight D.sigP D.sigQ (minimalKType D) ∧
      vzBlattnerMult D (minimalKType D) = 0 :=
  ⟨vzDropGood, fun i j hij hs ↦ by revert hij hs; fin_cases i <;> fin_cases j <;> decide,
    fun i j heq ↦ by fin_cases i <;> fin_cases j <;> simp at heq ⊢,
    fun hG ↦ by have := hG 0 1 (by decide); simp at this,
    fun hdom ↦ absurd (hdom 0 1 (by decide) (by decide)) (by decide),
    vzBlattnerMult_2_1_zero (by funext i; fin_cases i <;> decide)⟩
private abbrev vzDropLevi : VoganZuckermanDatum := ⟨2, 1, ![1, 1, 0], ![0, 1, 0]⟩
/-- **Drop-one sharpness (`IsLeviCharacter`)**: dropping Levi character fails dominance/mult one. -/
theorem voganZuckerman_sharpness_drop_leviCharacter :
    ∃ D : VoganZuckermanDatum, IsKOrdered D ∧ IsGoodRange D ∧ ¬ IsLeviCharacter D ∧
      ¬ IsKDominantWeight D.sigP D.sigQ (minimalKType D) ∧
      vzBlattnerMult D (minimalKType D) = 0 :=
  ⟨vzDropLevi, fun i j hij hs ↦ by revert hij hs; fin_cases i <;> fin_cases j <;> decide,
    fun i j hlt ↦ by fin_cases i <;> fin_cases j <;> simp at hlt ⊢,
    fun hL ↦ by have := hL 0 1 (by decide); simp at this,
    fun hdom ↦ absurd (hdom 0 1 (by decide) (by decide)) (by decide),
    vzBlattnerMult_2_1_zero (by funext i; fin_cases i <;> decide)⟩
/-- Ground evaluation on `U(1, 1)` with nontrivial regular dominant weight `λ = (1, 0)`: both
holomorphic and antiholomorphic discrete-series packets are compatible with `(1, 1, λ)`, share
parabolic Casimir eigenvalue `2 = κ(λ^*)`, and combine with a Casimir-mismatched
nonzero-differential component into a bridged Matsushima datum with Betti numbers `(0, 4, 0)`. -/
theorem voganZuckerman_ground_unitary11_nontrivial :
    let lam : Fin (1 + 1) → ℤ := ![1, 0]
    let Vhol : VoganZuckermanDatum := ⟨1, 1, ![1, 0], ![0, -1]⟩
    let Vanti : VoganZuckermanDatum := ⟨1, 1, ![0, 1], ![-1, 0]⟩
    let packets : Fin 2 → VoganZuckermanDatum := ![Vhol, Vanti]
    let D := vzMatsushimaDatum 1 1 lam Finset.univ (fun _ ↦ 2) packets
    IsCompatibleVZPacket 1 1 lam Vhol ∧ IsCompatibleVZPacket 1 1 lam Vanti ∧
    vzHolShift Vhol = 1 ∧ vzAntiholShift Vhol = 0 ∧
    vzHolShift Vanti = 0 ∧ vzAntiholShift Vanti = 1 ∧
    vzCasimirEigenvalue Vhol = 2 ∧ vzCasimirEigenvalue Vanti = 2 ∧
    casimirEigenvalue (1 + 1) (dualWeight lam) = 2 ∧
    IsVoganZuckermanBridge D (fun x ↦ Option.elim x ⟨1, 1, ![1, 0], ![1, -1]⟩ packets) ∧
    matsushimaTotalCohomologyDim D 0 = 0 ∧ matsushimaTotalCohomologyDim D 1 = 4 ∧
    matsushimaTotalCohomologyDim D 2 = 0 := by
  let lam : Fin (1 + 1) → ℤ := ![1, 0]; let Vhol : VoganZuckermanDatum := ⟨1, 1, ![1, 0], ![0, -1]⟩
  let Vanti : VoganZuckermanDatum := ⟨1, 1, ![0, 1], ![-1, 0]⟩
  let packets : Fin 2 → VoganZuckermanDatum := ![Vhol, Vanti]
  let D := vzMatsushimaDatum 1 1 lam Finset.univ (fun _ ↦ 2) packets
  have h11 : ∀ (x wt : Fin (1 + 1) → ℤ), (∀ i j, x i = x j → wt i = wt j) →
      (∀ i j, x j < x i → wt j ≤ wt i) → IsVZAdmissible ⟨1, 1, x, wt⟩ := fun _ _ hL hG ↦
    ⟨fun i j h s ↦ absurd s ((by decide : ∀ a b : Fin 2, a < b →
      unitarySignature 1 1 a ≠ unitarySignature 1 1 b) i j h), hL, hG⟩
  have hcHol : IsCompatibleVZPacket 1 1 lam Vhol := ⟨rfl, rfl, 1,
    h11 _ _ (fun i j h ↦ by revert h; fin_cases i <;> fin_cases j <;> decide)
      (fun i j h ↦ by revert h; fin_cases i <;> fin_cases j <;> decide),
    fun j ↦ by fin_cases j <;> decide, fun j ↦ by fin_cases j <;> decide⟩
  have hcAnti : IsCompatibleVZPacket 1 1 lam Vanti := ⟨rfl, rfl, Equiv.swap 0 1,
    h11 _ _ (fun i j h ↦ by revert h; fin_cases i <;> fin_cases j <;> decide)
      (fun i j h ↦ by revert h; fin_cases i <;> fin_cases j <;> decide),
    fun j ↦ by fin_cases j <;> decide, fun j ↦ by fin_cases j <;> decide⟩
  have hbr := isVoganZuckermanBridge_vzMatsushimaDatum 1 1 lam Finset.univ (fun _ ↦ 2) packets
    ⟨1, 1, ![1, 0], ![1, -1]⟩ fun k _ ↦ by fin_cases k <;> [exact hcHol; exact hcAnti]
  have hR : vzBottomDegree Vhol = 1 ∧ vzBottomDegree Vanti = 1 := by decide
  have hvan : ∀ i : Fin 3, i.val ≠ 1 → matsushimaTotalCohomologyDim D i = 0 := fun i hi ↦
    matsushima_voganZuckerman_vanishing_below_minBottom hbr i fun x _ hcas _ ↦ by
      cases x with
      | none => simp [vzMatsushimaDatum] at hcas
      | some k =>
        have hlt : i.val < 1 ∨ 2 - 1 < i.val := by have := i.isLt; omega
        fin_cases k
        · change i.val < vzBottomDegree Vhol ∨ 2 - vzBottomDegree Vhol < i.val; rwa [hR.1]
        · change i.val < vzBottomDegree Vanti ∨ 2 - vzBottomDegree Vanti < i.val; rwa [hR.2]
  have hb1 : matsushimaTotalCohomologyDim D 1 = 4 := by
    rw [matsushima_voganZuckerman_betti_formula hbr 1,
      show (D.spectrum.filter fun x ↦ D.repCasimir x =
          (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ)) =
          {some (0 : Fin 2), some (1 : Fin 2)} by
        ext x; cases x with
        | none => simp [D, vzMatsushimaDatum]
        | some k => fin_cases k <;> simp [D, vzMatsushimaDatum], Finset.sum_pair (by decide)]
    simp [vzMatsushimaDatum, packets, hR.1 ▸ vzCohomologyDim_bottom Vhol,
      hR.2 ▸ vzCohomologyDim_bottom Vanti]
  exact ⟨hcHol, hcAnti, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, hbr, hvan 0 (by decide), hb1, hvan 2 (by decide)⟩
/-- **Drop-one sharpness (parity)**: `i = 2 ∈ [1, 3]` on `U(2, 1)` has `vzCohomologyDim D 2 = 0`. -/
theorem voganZuckerman_sharpness_drop_parity :
    ∃ (D : VoganZuckermanDatum) (i : ℕ), IsVZAdmissible D ∧ vzBottomDegree D ≤ i ∧
      i ≤ symmetricSpaceRealDim D.sigP D.sigQ - vzBottomDegree D ∧ vzCohomologyDim D i = 0 := by
  rcases voganZuckerman_ground_unitary21_ladder with
    ⟨x, lam, hadm, _, _, hR, _, _, _, _, _, _, h2, _, _, _⟩
  exact ⟨⟨2, 1, x, lam⟩, 2, hadm, by omega, by change 2 ≤ 2 * (2 * 1) - _; omega, h2⟩
end GroundAndSharpness
end PaperLib.RepresentationTheory.UnitaryDiscrete
end
