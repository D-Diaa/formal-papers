/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainLocalOrder

/-!
# Global Order Specialization Identities on Twisted Elliptic Chains

Combining the local specialization upper bounds from `ChainLocalOrder.lean` with the product
formula (`Divisor.degree_principal`) on `D.F` and `E`, this module proves the exact smooth and
nodal leading-coefficient order identities `ord_lead_smooth` and `ord_lead_node` for every
nonzero `f : D.F`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

namespace TwistedChainSpec

universe u

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (D : TwistedChainSpec K E)

/-- Pointwise evaluation of a principal divisor at a place. -/
private theorem principal_apply {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (z : Fˣ) (Q : Place k F) :
    (Divisor.principal hF z) Q = Q.ord z.1 :=
  Divisor.coeff_principal hF z Q

/-- Exact pole-degree distribution of `D.xF` across the `D.g` infinity points `(i, D.O)`. -/
theorem sum_ord_xF_inf_eq (i : Fin D.g) :
    sumWhere (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support
        (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ Q.ord D.xF * (Q.degree : ℤ)) =
      -(ellipticPoleDegree K : ℤ) := by
  classical
  have hxinv_mem : D.xF⁻¹ ∈ D.infChart :=
    ⟨1, (fun _ ↦ 1),
      PaperLib.AlgebraicGeometry.one_mem_twistedChainSectionSpace
        D.hE D.O D.hup D.huq D.he D.u₀ D.g |>
      twistedChainSectionSpace_mono D.hE D.O D.hup D.huq D.he D.u₀ (Nat.zero_le 1),
      by change D.xF⁻¹ * D.xF ^ 1 = D.toF 1
         rw [pow_one, inv_mul_cancel₀ D.xF_ne_zero, map_one]⟩
  let xInv : D.infChart := ⟨D.xF⁻¹, hxinv_mem⟩
  have hxInv_ne : xInv ≠ 0 := fun h0 ↦ inv_ne_zero D.xF_ne_zero (congrArg Subtype.val h0)
  have hle : ∀ j : Fin D.g,
      sumWhere (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support
          (fun Q ↦ D.spec Q = .smooth j D.O) (fun Q ↦ -(Q.ord D.xF) * (Q.degree : ℤ)) ≤
        (ellipticPoleDegree K : ℤ) := by
    intro j
    have h1 := D.ord_lead_smooth_inf_le hxInv_ne j
    have hlead : (D.eval j D.xF⁻¹).leadingCoeff = D.fE⁻¹ := by
      have hx_ev : D.eval j D.xF = HahnSeries.ofPowerSeries ℤ E (D.xChain j) :=
        D.eval_toF j ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩
      have hfE_ne : D.fE ≠ 0 := fun h0 ↦ by
        have := D.hfE_ord; rw [h0, Place.ord_zero] at this
        have := four_le_ellipticPoleDegree K; omega
      have hx_lead : (D.eval j D.xF).leadingCoeff = D.fE := by
        have hord0 : (D.eval j D.xF).order = 0 := by
          rw [hx_ev]
          refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_)
            (order_ofPowerSeries_nonneg _)
          rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
            PowerSeries.coeff_zero_eq_constantCoeff, D.xChain_const j]
          exact hfE_ne
        rw [HahnSeries.leadingCoeff_eq, hord0, hx_ev,
          show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_zero_eq_constantCoeff, D.xChain_const j]
      rw [map_inv₀, leadingCoeff_inv_eq, hx_lead]
    rw [hlead, D.O.ord_inv, D.hfE_ord, neg_neg] at h1
    have hsup : (Divisor.principal D.isFunctionField (Units.mk0 xInv.1
        (Subtype.coe_ne_coe.mpr hxInv_ne))).support =
        (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support := by
      ext Q
      simp only [Finsupp.mem_support_iff, principal_apply, Units.val_mk0]
      change Q.ord D.xF⁻¹ ≠ 0 ↔ Q.ord D.xF ≠ 0
      rw [Q.ord_inv, neg_ne_zero]
    simp only [sumWhere_eq_sum_filter, hsup] at h1 ⊢
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun Q _ ↦ ?_)) h1
    change -(Q.ord D.xF) * (Q.degree : ℤ) = Q.ord D.xF⁻¹ * (Q.degree : ℤ)
    rw [Q.ord_inv]
  have hsum_all : ∑ j : Fin D.g,
      sumWhere (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support
        (fun Q ↦ D.spec Q = .smooth j D.O) (fun Q ↦ -(Q.ord D.xF) * (Q.degree : ℤ)) =
      ((ellipticPoleDegree K * D.g : ℕ) : ℤ) := by
    have hP_sup : D.polesDivisor.support ⊆
        (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support := by
      intro Q hQ
      rw [Finsupp.mem_support_iff, D.polesDivisor_apply] at hQ
      rw [Finsupp.mem_support_iff, principal_apply, Units.val_mk0]
      omega
    have hdegP : Divisor.degree D.polesDivisor =
        ∑ Q ∈ (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support,
          if D.xF ∉ placeSpecSubring D.isFunctionField Q then -(Q.ord D.xF) * (Q.degree : ℤ)
          else 0 := by
      rw [Divisor.degree_eq_sum_support]
      rw [Finset.sum_subset hP_sup (fun Q _ hnot ↦ by
        rw [Finsupp.mem_support_iff, not_not] at hnot; simp [hnot])]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      by_cases hx : D.xF ∈ placeSpecSubring D.isFunctionField Q
      · simp [hx, D.polesDivisor_eq_zero_of_xF_mem hx]
      · have hxinv : D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q :=
          ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left hx
        have hle0 : Q.ord D.xF ≤ 0 := by
          have := Q.mem_integers_iff_ord_nonneg.mp hxinv.1; rw [Q.ord_inv] at this; omega
        simp only [hx, not_false_eq_true, ↓reduceIte, D.polesDivisor_apply]
        have : max (-Q.ord D.xF) 0 = -Q.ord D.xF := by omega
        rw [this]
    rw [← D.degree_polesDivisor_and_genus.1, hdegP]
    simp only [sumWhere_eq_sum_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    by_cases hx : D.xF ∈ placeSpecSubring D.isFunctionField Q
    · simp only [hx, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : D.spec Q ≠ .smooth j D.O := fun h ↦ (D.spec_smooth_O_iff.mp h).1 hx
      simp [hne]
    · simp only [hx, not_false_eq_true, ↓reduceIte]
      have hxinv : D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q :=
        ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left hx
      obtain ⟨j0, hj0, _⟩ := D.existsUnique_inf_component hxinv
      have hspec0 : D.spec Q = .smooth j0 D.O := D.spec_smooth_O_iff.mpr ⟨hx, hj0⟩
      rw [Finset.sum_eq_single j0]
      · simp [hspec0]
      · intro j _ hne
        have : D.spec Q ≠ .smooth j D.O := fun h ↦ hne (by
          rw [hspec0] at h; exact (ChainSpecialPoint.smooth.inj h).1.symm)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  have heq_pos : sumWhere
      (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support
      (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ -(Q.ord D.xF) * (Q.degree : ℤ)) =
      (ellipticPoleDegree K : ℤ) := by
    by_contra hne
    have hlt : sumWhere
        (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support
        (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ -(Q.ord D.xF) * (Q.degree : ℤ)) <
        (ellipticPoleDegree K : ℤ) := lt_of_le_of_ne (hle i) hne
    have hsum_lt : ∑ j : Fin D.g,
        sumWhere (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support
          (fun Q ↦ D.spec Q = .smooth j D.O) (fun Q ↦ -(Q.ord D.xF) * (Q.degree : ℤ)) <
        ∑ _j : Fin D.g, (ellipticPoleDegree K : ℤ) :=
      Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [hsum_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, mul_comm] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hneg : sumWhere (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support
      (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ Q.ord D.xF * (Q.degree : ℤ)) =
      -(sumWhere (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support
        (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ -(Q.ord D.xF) * (Q.degree : ℤ))) := by
    simp only [sumWhere_eq_sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ ↦ by ring
  rw [hneg, heq_pos]

/-- Extending `sumWhere` over a larger finite support when `Q.ord f = 0` outside the principal
divisor support. -/
theorem sumWhere_principal_eq_of_subset {f : D.F} (hf : f ≠ 0)
    (T : Finset (Place (LaurentSeries K) D.F))
    (hsub : (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support ⊆ T)
    (P : Place (LaurentSeries K) D.F → Prop) :
    sumWhere (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support P
        (fun Q ↦ Q.ord f * (Q.degree : ℤ)) =
      sumWhere T P (fun Q ↦ Q.ord f * (Q.degree : ℤ)) := by
  classical
  simp only [sumWhere_eq_sum_filter]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun Q hQT hnot ↦ ?_
  have hQ : Q ∉ (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support := fun hmem ↦
    hnot (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hQT).2⟩)
  rw [Finsupp.mem_support_iff, not_not, principal_apply, Units.val_mk0] at hQ
  rw [hQ, zero_mul]

/-- **Infinity upper bound for `D.finChart`**: transferring `ord_lead_smooth_inf_le` along
`a_inf = a * (D.xF ^ m)⁻¹ ∈ D.infChart` using `sum_ord_xF_inf_eq`. -/
theorem ord_lead_smooth_O_le_finChart {a : D.finChart} (ha : a ≠ 0) (i : Fin D.g) :
    sumWhere (Divisor.principal D.isFunctionField
          (Units.mk0 a.1 (Subtype.coe_ne_coe.mpr ha))).support
        (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) ≤
      D.O.ord (D.eval i a.1).leadingCoeff := by
  classical
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  obtain ⟨m, hm⟩ := (D.finPre a).2
  let aInf : D.infChart := ⟨a.1 * (D.xF ^ m)⁻¹,
    ⟨m, (D.finPre a).1, hm, by
      change a.1 * (D.xF ^ m)⁻¹ * D.xF ^ m = D.toF (D.finPre a)
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m D.xF_ne_zero), mul_one, D.toF_finPre a]⟩⟩
  have haInf_ne : aInf ≠ 0 := fun h0 ↦
    mul_ne_zero ha1 (inv_ne_zero (pow_ne_zero m D.xF_ne_zero)) (congrArg Subtype.val h0)
  have hinf := D.ord_lead_smooth_inf_le haInf_ne i
  have hfE_ne : D.fE ≠ 0 := fun h0 ↦ by
    have := D.hfE_ord; rw [h0, Place.ord_zero] at this
    have := four_le_ellipticPoleDegree K; omega
  have hx_lead : (D.eval i D.xF).leadingCoeff = D.fE := by
    have hx_ev : D.eval i D.xF = HahnSeries.ofPowerSeries ℤ E (D.xChain i) :=
      D.eval_toF i ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩
    have hord0 : (D.eval i D.xF).order = 0 := by
      rw [hx_ev]
      refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_)
        (order_ofPowerSeries_nonneg _)
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_zero_eq_constantCoeff, D.xChain_const i]
      exact hfE_ne
    rw [HahnSeries.leadingCoeff_eq, hord0, hx_ev,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, D.xChain_const i]
  have hRHS_eq : D.O.ord (D.eval i aInf.1).leadingCoeff =
      D.O.ord (D.eval i a.1).leadingCoeff + (m : ℤ) * (ellipticPoleDegree K : ℤ) := by
    change D.O.ord (D.eval i (a.1 * (D.xF ^ m)⁻¹)).leadingCoeff = _
    rw [map_mul, map_inv₀, map_pow, HahnSeries.leadingCoeff_mul, leadingCoeff_inv_eq,
      leadingCoeff_pow_eq, hx_lead]
    rw [D.O.ord_mul (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1))
        (inv_ne_zero (pow_ne_zero m hfE_ne)),
      D.O.ord_inv, D.O.ord_pow, D.hfE_ord]
    ring
  let T : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support ∪
    (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)).support ∪
    (Divisor.principal D.isFunctionField
      (Units.mk0 aInf.1 (Subtype.coe_ne_coe.mpr haInf_ne))).support
  have hLHS_eq : sumWhere
      (Divisor.principal D.isFunctionField
        (Units.mk0 aInf.1 (Subtype.coe_ne_coe.mpr haInf_ne))).support
      (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ Q.ord aInf.1 * (Q.degree : ℤ)) =
      sumWhere (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support
        (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) +
      (m : ℤ) * (ellipticPoleDegree K : ℤ) := by
    rw [D.sumWhere_principal_eq_of_subset _ T Finset.subset_union_right,
      D.sumWhere_principal_eq_of_subset _ T
        (Finset.subset_union_left.trans Finset.subset_union_left)]
    have hx_sum := D.sum_ord_xF_inf_eq i
    rw [D.sumWhere_principal_eq_of_subset _ T
        (Finset.subset_union_right.trans Finset.subset_union_left)] at hx_sum
    have hsplit : sumWhere T (fun Q ↦ D.spec Q = .smooth i D.O)
          (fun Q ↦ Q.ord aInf.1 * (Q.degree : ℤ)) =
        sumWhere T (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) -
        (m : ℤ) * sumWhere T (fun Q ↦ D.spec Q = .smooth i D.O)
          (fun Q ↦ Q.ord D.xF * (Q.degree : ℤ)) := by
      simp only [sumWhere_eq_sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      change Q.ord (a.1 * (D.xF ^ m)⁻¹) * (Q.degree : ℤ) = _
      rw [Q.ord_mul ha1 (inv_ne_zero (pow_ne_zero m D.xF_ne_zero)), Q.ord_inv, Q.ord_pow]
      ring
    rw [hsplit, hx_sum]; ring
  rw [hLHS_eq, hRHS_eq] at hinf
  omega

/-- **Exact smooth & nodal order equalities on `D.finChart`**: summing all local upper bounds
against the product formula `Divisor.degree_principal = 0` on `D.F` and `E` forces equality at
every smooth point and every node. -/
theorem ord_lead_finChart_eq {a : D.finChart} (ha : a ≠ 0) :
    (∀ (i : Fin D.g) (P : Place K E),
      (i.1 = 0 ∨ P ≠ D.p) → (i.1 + 1 = D.g ∨ P ≠ D.q) →
      P.ord (D.eval i a.1).leadingCoeff =
        sumWhere (Divisor.principal D.isFunctionField
            (Units.mk0 a.1 (Subtype.coe_ne_coe.mpr ha))).support
          (fun Q ↦ D.spec Q = .smooth i P) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ))) ∧
    (∀ (i : ℕ) (hi : i + 1 < D.g),
      D.q.ord (D.eval ⟨i, by omega⟩ a.1).leadingCoeff +
        D.p.ord (D.eval ⟨i + 1, hi⟩ a.1).leadingCoeff =
        sumWhere (Divisor.principal D.isFunctionField
            (Units.mk0 a.1 (Subtype.coe_ne_coe.mpr ha))).support
          (fun Q ↦ D.spec Q = .node i hi) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ))) := by
  classical
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  let supF : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support
  let smoothPts : Finset (ChainSpecialPoint K E D.g) :=
    (Finset.univ : Finset (Fin D.g)).biUnion fun i ↦
      ((Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
          (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support.filter
        (fun P ↦ (i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q))).image
        (fun P ↦ ChainSpecialPoint.smooth i P)
  let nodePts : Finset (ChainSpecialPoint K E D.g) :=
    (Finset.univ : Finset (Fin D.g)).attach.biUnion fun ⟨i, hi⟩ ↦
      if h : i.1 + 1 < D.g then {ChainSpecialPoint.node i.1 h} else ∅
  let X : Finset (ChainSpecialPoint K E D.g) :=
    supF.image D.spec ∪ smoothPts ∪ nodePts
  let LHS : ChainSpecialPoint K E D.g → ℤ := fun x ↦
    match x with
    | .smooth i P => P.ord (D.eval i a.1).leadingCoeff
    | .node i hi => D.q.ord (D.eval ⟨i, by omega⟩ a.1).leadingCoeff +
        D.p.ord (D.eval ⟨i + 1, hi⟩ a.1).leadingCoeff
  let RHS : ChainSpecialPoint K E D.g → ℤ := fun x ↦
    sumWhere supF (fun Q ↦ D.spec Q = x) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ))
  have hX_valid : ∀ x ∈ X, ∀ (i : Fin D.g) (P : Place K E), x = .smooth i P →
      (i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q) := by
    intro x hx i P hEq
    subst hEq
    simp only [X, Finset.mem_union] at hx
    rcases hx with (hx1 | hx2) | hx3
    · obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp hx1
      exact ⟨D.spec_ne_p Q i P hQ, D.spec_ne_q Q i P hQ⟩
    · simp only [smoothPts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter] at hx2
      obtain ⟨j, P', ⟨_, hp, hq⟩, heq⟩ := hx2
      cases heq; exact ⟨hp, hq⟩
    · simp only [nodePts, Finset.mem_biUnion, Finset.mem_attach, true_and] at hx3
      obtain ⟨⟨j, _⟩, hj⟩ := hx3
      split_ifs at hj with h <;> simp at hj
  have hle_X : ∀ x ∈ X, RHS x ≤ LHS x := by
    intro x hx
    cases x with
    | smooth i P =>
      obtain ⟨hp, hq⟩ := hX_valid _ hx i P rfl
      by_cases hPO : P = D.O
      · subst hPO; exact D.ord_lead_smooth_O_le_finChart ha i
      · exact D.ord_lead_smooth_fin_le ha i P hPO hp hq
    | node i hi => exact D.ord_lead_node_le ha i hi
  have hsum_RHS : ∑ x ∈ X, RHS x = 0 := by
    simp only [RHS, sumWhere_eq_sum_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ Q ∈ supF,
        ∑ x ∈ X, (if D.spec Q = x then Q.ord a.1 * (Q.degree : ℤ) else 0) =
          Q.ord a.1 * (Q.degree : ℤ) := fun Q hQ ↦ by
      have hmem : D.spec Q ∈ X :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ))
      rw [Finset.sum_eq_single (D.spec Q)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    rw [Finset.sum_congr rfl hinner]
    have hdeg := Divisor.degree_principal D.isFunctionField (Units.mk0 a.1 ha1)
    rw [Divisor.degree_eq_sum_support] at hdeg
    have heq : ∑ Q ∈ supF, Q.ord a.1 * (Q.degree : ℤ) =
        ∑ Q ∈ supF, (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)) Q * (Q.degree : ℤ) :=
      Finset.sum_congr rfl fun Q _ ↦ by rw [principal_apply, Units.val_mk0]
    exact heq.trans hdeg
  have hsum_LHS : ∑ x ∈ X, LHS x = 0 := by
    have hcomp_deg : ∀ i : Fin D.g,
        ∑ P ∈ (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
            (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support,
          P.ord (D.eval i a.1).leadingCoeff = 0 := fun i ↦ by
      have hdeg := Divisor.degree_principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
        (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))
      rw [Divisor.degree_eq_sum_support] at hdeg
      have h1 : ∀ P : Place K E, (P.degree : ℤ) = 1 := fun P ↦ by
        exact_mod_cast P.degree_eq_one_of_isAlgClosed_of_isFunctionField D.hE
      have heq : ∑ P ∈ (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
            (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support,
            P.ord (D.eval i a.1).leadingCoeff =
          ∑ P ∈ (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
            (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support,
            (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
              (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))) P * (P.degree : ℤ) :=
        Finset.sum_congr rfl fun P _ ↦ by
          rw [principal_apply, Units.val_mk0, h1 P, mul_one]
      exact heq.trans hdeg
    have hX_split : ∑ x ∈ X, LHS x =
        ∑ i : Fin D.g,
          (∑ P ∈ (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
              (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support,
            P.ord (D.eval i a.1).leadingCoeff) := by
      let X_s := X.filter fun x ↦ match x with | .smooth _ _ => true | .node _ _ => false
      let X_n := X.filter fun x ↦ match x with | .smooth _ _ => false | .node _ _ => true
      have hdisj : Disjoint X_s X_n := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by
        cases x <;> simp at h1 h2
      have hunion : X = X_s ∪ X_n := by
        ext x; simp only [X_s, X_n, Finset.mem_union, Finset.mem_filter]
        cases x <;> simp
      rw [hunion, Finset.sum_union hdisj]
      have hXn_eq : ∑ x ∈ X_n, LHS x =
          (∑ i : Fin D.g, if i.1 + 1 < D.g then D.q.ord (D.eval i a.1).leadingCoeff else 0) +
          (∑ i : Fin D.g, if 0 < i.1 then D.p.ord (D.eval i a.1).leadingCoeff else 0) := by
        have hnode_bij : ∑ x ∈ X_n, LHS x =
            ∑ i : Fin D.g, if h : i.1 + 1 < D.g then
              D.q.ord (D.eval i a.1).leadingCoeff +
                D.p.ord (D.eval ⟨i.1 + 1, h⟩ a.1).leadingCoeff else 0 := by
          symm
          refine Finset.sum_bij_ne_zero
            (fun i _ _ ↦ if h : i.1 + 1 < D.g then ChainSpecialPoint.node i.1 h
              else ChainSpecialPoint.smooth i D.O) ?_ ?_ ?_ ?_
          · intro i _ hnz
            have hlt : i.1 + 1 < D.g := by by_contra hge; simp [hge] at hnz
            simp only [hlt, ↓reduceDIte, X_n, Finset.mem_filter, and_true]
            refine Finset.mem_union_right _ ?_
            simp only [nodePts, Finset.mem_biUnion, Finset.mem_attach, true_and]
            exact ⟨⟨i, Finset.mem_univ i⟩, by simp [hlt]⟩
          · intro i₁ _ hnz₁ i₂ _ hnz₂ heq
            have h1 : i₁.1 + 1 < D.g := by by_contra hge; simp [hge] at hnz₁
            have h2 : i₂.1 + 1 < D.g := by by_contra hge; simp [hge] at hnz₂
            simp only [h1, h2, ↓reduceDIte] at heq
            exact Fin.ext (ChainSpecialPoint.node.inj heq)
          · intro x hx hnz
            have hxn : x ∈ X_n := hx
            simp only [X_n, Finset.mem_filter] at hxn
            cases x with
            | smooth _ _ => simp at hxn
            | node k hk =>
              refine ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
              · simpa [hk] using hnz
              · simp [hk]
          · intro i _ hnz
            have hlt : i.1 + 1 < D.g := by by_contra hge; simp [hge] at hnz
            simp [hlt, LHS]
        rw [hnode_bij]
        have hsplit : ∑ i : Fin D.g, (if h : i.1 + 1 < D.g then
              D.q.ord (D.eval i a.1).leadingCoeff +
                D.p.ord (D.eval ⟨i.1 + 1, h⟩ a.1).leadingCoeff else 0) =
            (∑ i : Fin D.g, if i.1 + 1 < D.g then D.q.ord (D.eval i a.1).leadingCoeff else 0) +
            (∑ i : Fin D.g, if h : i.1 + 1 < D.g then
              D.p.ord (D.eval ⟨i.1 + 1, h⟩ a.1).leadingCoeff else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        rw [hsplit]
        congr 1
        refine Finset.sum_bij_ne_zero
          (fun i _ hnz ↦ ⟨i.1 + 1, by by_contra hge; simp [hge] at hnz⟩) ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · intro i₁ _ _ i₂ _ _ heq
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
        · intro j _ hnz
          have hj0 : 0 < j.1 := by by_contra h0; simp [h0] at hnz
          refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
          · have hlt : j.1 - 1 + 1 < D.g := by omega
            have hfin : (⟨j.1 - 1 + 1, hlt⟩ : Fin D.g) = j := Fin.ext (by dsimp; omega)
            simp only [hlt, ↓reduceDIte, hfin]
            simpa [hj0] using hnz
          · exact Fin.ext (by dsimp; omega)
        · intro i _ hnz
          have hlt : i.1 + 1 < D.g := by by_contra hge; simp [hge] at hnz
          simp [hlt]
      have hXs_eq : ∑ x ∈ X_s, LHS x =
          ∑ i : Fin D.g,
            ∑ P ∈ (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
                (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support.filter
              (fun P ↦ (i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q)),
              P.ord (D.eval i a.1).leadingCoeff := by
        have hsig :
            ∑ i : Fin D.g,
              ∑ P ∈ (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
                  (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support.filter
                (fun P ↦ (i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q)),
                P.ord (D.eval i a.1).leadingCoeff =
            ∑ ip ∈ (Finset.univ : Finset (Fin D.g)).sigma (fun i ↦
              (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
                  (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support.filter
                (fun P ↦ (i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q))),
              ip.2.ord (D.eval ip.1 a.1).leadingCoeff :=
          Finset.sum_sigma' _ _ _
        rw [hsig]
        symm
        refine Finset.sum_bij_ne_zero
          (fun ip _ _ ↦ ChainSpecialPoint.smooth ip.1 ip.2) ?_ ?_ ?_ ?_
        · intro ip hip _
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hip
          simp only [X_s, Finset.mem_filter, and_true]
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [smoothPts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_filter]
          exact ⟨ip.1, ip.2, hip, rfl⟩
        · rintro ⟨i₁, P₁⟩ _ _ ⟨i₂, P₂⟩ _ _ heq
          cases heq; rfl
        · intro x hx hnz
          simp only [X_s, Finset.mem_filter] at hx
          cases x with
          | node _ _ => simp at hx
          | smooth i P =>
            obtain ⟨hp, hq⟩ := hX_valid _ hx.1 i P rfl
            have hord_ne : P.ord (D.eval i a.1).leadingCoeff ≠ 0 := hnz
            refine ⟨⟨i, P⟩, ?_, hord_ne, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
              Finsupp.mem_support_iff, principal_apply, Units.val_mk0]
            exact ⟨hord_ne, hp, hq⟩
        · intro _ _ _; rfl
      rw [hXs_eq, hXn_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let supE := (Divisor.principal D.hE (Units.mk0 (D.eval i a.1).leadingCoeff
        (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)))).support
      have hsup_eq : ∀ R : Place K E, R ∉ supE → R.ord (D.eval i a.1).leadingCoeff = 0 :=
        fun R hR ↦ by
          rw [Finsupp.mem_support_iff, not_not, principal_apply, Units.val_mk0] at hR
          exact hR
      let T_E : Finset (Place K E) := supE ∪ {D.p, D.q}
      have hT_sum : ∑ P ∈ supE, P.ord (D.eval i a.1).leadingCoeff =
          ∑ P ∈ T_E, P.ord (D.eval i a.1).leadingCoeff :=
        Finset.sum_subset Finset.subset_union_left fun P _ hnot ↦ hsup_eq P hnot
      have hF_sum : ∑ P ∈ supE.filter (fun P ↦ (i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q)),
            P.ord (D.eval i a.1).leadingCoeff =
          ∑ P ∈ T_E.filter (fun P ↦ (i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q)),
            P.ord (D.eval i a.1).leadingCoeff := by
        refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left)
          fun P hPT hnot ↦ ?_
        have hP : P ∉ supE := fun hmem ↦
          hnot (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hPT).2⟩)
        exact hsup_eq P hP
      rw [hT_sum, hF_sum]
      have hcompl : ∑ P ∈ T_E, P.ord (D.eval i a.1).leadingCoeff =
          (∑ P ∈ T_E.filter (fun P ↦ (i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q)),
            P.ord (D.eval i a.1).leadingCoeff) +
          (∑ P ∈ T_E.filter (fun P ↦ ¬((i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q))),
            P.ord (D.eval i a.1).leadingCoeff) :=
        (Finset.sum_filter_add_sum_filter_not T_E _ _).symm
      rw [hcompl]
      congr 1
      symm
      rw [Finset.sum_filter]
      have hsub_pq : ∀ P ∈ T_E,
          (if ¬((i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q)) then
            P.ord (D.eval i a.1).leadingCoeff else 0) =
          if P ∈ ({D.p, D.q} : Finset (Place K E)) then
            (if ¬((i.1 = 0 ∨ P ≠ D.p) ∧ (i.1 + 1 = D.g ∨ P ≠ D.q)) then
              P.ord (D.eval i a.1).leadingCoeff else 0) else 0 := fun P _ ↦ by
        by_cases hmem : P ∈ ({D.p, D.q} : Finset (Place K E))
        · simp [hmem]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
          simp [hmem.1, hmem.2]
      rw [Finset.sum_congr rfl hsub_pq, ← Finset.sum_filter]
      have hfilt_eq : T_E.filter (fun P ↦ P ∈ ({D.p, D.q} : Finset (Place K E))) = {D.p, D.q} := by
        ext P
        simp only [T_E, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      rw [hfilt_eq, Finset.sum_pair D.hpq, add_comm]
      have hp_cond : ¬((i.1 = 0 ∨ D.p ≠ D.p) ∧ (i.1 + 1 = D.g ∨ D.p ≠ D.q)) ↔ 0 < i.1 := by
        simp only [ne_eq, not_true_eq_false, or_false, D.hpq, not_false_eq_true, or_true, and_true]
        omega
      have hq_cond : ¬((i.1 = 0 ∨ D.q ≠ D.p) ∧ (i.1 + 1 = D.g ∨ D.q ≠ D.q)) ↔ i.1 + 1 < D.g := by
        have := i.2
        simp only [ne_eq, not_true_eq_false, or_false, D.hpq.symm, not_false_eq_true, or_true,
          true_and]
        omega
      rw [if_congr hq_cond rfl rfl, if_congr hp_cond rfl rfl]
    rw [hX_split]
    exact Finset.sum_eq_zero fun i _ ↦ hcomp_deg i
  have heq_X : ∀ x ∈ X, RHS x = LHS x := by
    intro x hx
    by_contra hne
    have hlt : RHS x < LHS x := lt_of_le_of_ne (hle_X x hx) hne
    have hsum_lt : ∑ y ∈ X, RHS y < ∑ y ∈ X, LHS y :=
      Finset.sum_lt_sum hle_X ⟨x, hx, hlt⟩
    rw [hsum_RHS, hsum_LHS] at hsum_lt
    exact lt_irrefl _ hsum_lt
  refine ⟨fun i P hp hq ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hx : ChainSpecialPoint.smooth i P ∈ X
    · exact (heq_X _ hx).symm
    · have hRHS0 : RHS (.smooth i P) = 0 := by
        simp only [RHS, sumWhere_eq_sum_filter]
        refine Finset.sum_eq_zero fun Q hQ ↦ ?_
        exfalso; apply hx
        have hQf := Finset.mem_filter.mp hQ
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨Q, hQf.1, hQf.2⟩))
      have hLHS0 : LHS (.smooth i P) = 0 := by
        by_contra hne
        apply hx
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        simp only [smoothPts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter, Finsupp.mem_support_iff]
        refine ⟨i, P, ⟨?_, hp, hq⟩, rfl⟩
        rw [principal_apply, Units.val_mk0]
        exact hne
      exact hLHS0.trans hRHS0.symm
  · have hx : ChainSpecialPoint.node i hi ∈ X := by
      refine Finset.mem_union_right _ ?_
      simp only [nodePts, Finset.mem_biUnion, Finset.mem_attach, true_and]
      exact ⟨⟨⟨i, by omega⟩, Finset.mem_univ _⟩, by simp [hi]⟩
    exact (heq_X _ hx).symm

/-- Every nonzero element of `D.F` is a quotient `a.1 / b.1` of nonzero elements
`a, b ∈ D.finChart`. -/
theorem exists_finChart_div_eq {f : D.F} (hf : f ≠ 0) :
    ∃ a b : D.finChart, a ≠ 0 ∧ b ≠ 0 ∧ f = a.1 / b.1 := by
  obtain ⟨⟨a0, b0⟩, hab⟩ := IsLocalization.surj
    (nonZeroDivisors (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g)) f
  have hclear : ∀ x : twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g,
      ∃ (k : ℕ) (r : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g),
        algebraMap (LaurentSeries K) D.F (HahnSeries.single (k : ℤ) (1 : K)) *
          algebraMap (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g) D.F x = D.toF r := by
    intro x
    obtain ⟨k, s, hs, hx⟩ := x.2
    refine ⟨k, ⟨s, hs⟩, ?_⟩
    have halg : algebraMap (LaurentSeries K)
          (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g)
          (HahnSeries.single (k : ℤ) (1 : K)) * x =
        twistedChainRingToAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g ⟨s, hs⟩ := by
      apply Subtype.ext; funext i
      change laurentMap (algebraMap K E) (HahnSeries.single (k : ℤ) (1 : K)) * x.1 i =
        HahnSeries.ofPowerSeries ℤ E (s i)
      rw [hx i]
      have hmap : laurentMap (algebraMap K E) (HahnSeries.single (k : ℤ) (1 : K)) =
          HahnSeries.single (k : ℤ) (1 : E) := by
        ext n; rw [laurentMap_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
        split_ifs <;> simp
      rw [hmap, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
      simp [HahnSeries.single_zero_one]
    have hF := congrArg
      (algebraMap (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g) D.F) halg
    rw [map_mul, ← IsScalarTower.algebraMap_apply] at hF
    exact hF
  obtain ⟨ka, ra, hra⟩ := hclear a0
  obtain ⟨kb, rb, hrb⟩ := hclear b0.1
  let Kmax : ℕ := max ka kb
  have hmul_pow : ∀ (k0 : ℕ) (r0 : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g)
      (x0 : twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g),
      k0 ≤ Kmax →
      algebraMap (LaurentSeries K) D.F (HahnSeries.single (k0 : ℤ) (1 : K)) *
        algebraMap (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g) D.F x0 = D.toF r0 →
      algebraMap (LaurentSeries K) D.F (HahnSeries.single (Kmax : ℤ) (1 : K)) *
        algebraMap (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g) D.F x0 ∈ D.finChart := by
    intro k0 r0 x0 hle hr0
    have hdiff : algebraMap (LaurentSeries K) D.F
        (HahnSeries.single (((Kmax - k0 : ℕ) : ℤ)) (1 : K)) ∈ D.finChart := by
      have hps : HahnSeries.single (((Kmax - k0 : ℕ) : ℤ)) (1 : K) =
          HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ (Kmax - k0)) := by
        rw [map_pow, HahnSeries.ofPowerSeries_X]
        induction (Kmax - k0) with
        | zero => simp [HahnSeries.single_zero_one]
        | succ n ih => rw [pow_succ, ← ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
      rw [hps]
      exact ⟨algebraMap (PowerSeries K) _ (PowerSeries.X ^ (Kmax - k0)),
        twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ _⟩
    have hprod := D.finChart.mul_mem hdiff (show _ ∈ D.finChart from ⟨r0, hr0.symm⟩)
    have hsing : HahnSeries.single (((Kmax - k0 : ℕ) : ℤ)) (1 : K) *
        HahnSeries.single (k0 : ℤ) (1 : K) = HahnSeries.single (Kmax : ℤ) (1 : K) := by
      rw [HahnSeries.single_mul_single, one_mul]
      have hexp : (((Kmax - k0 : ℕ) : ℤ) + (k0 : ℤ)) = (Kmax : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel hle
      rw [hexp]
    rwa [← mul_assoc, ← map_mul, hsing] at hprod
  let a : D.finChart := ⟨algebraMap (LaurentSeries K) D.F (HahnSeries.single (Kmax : ℤ) (1 : K)) *
      algebraMap (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g) D.F a0,
    hmul_pow ka ra a0 (le_max_left _ _) hra⟩
  let b : D.finChart := ⟨algebraMap (LaurentSeries K) D.F (HahnSeries.single (Kmax : ℤ) (1 : K)) *
      algebraMap (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g) D.F b0.1,
    hmul_pow kb rb b0.1 (le_max_right _ _) hrb⟩
  have hTK_ne : algebraMap (LaurentSeries K) D.F (HahnSeries.single (Kmax : ℤ) (1 : K)) ≠ 0 :=
    fun h0 ↦ HahnSeries.single_ne_zero one_ne_zero
      ((algebraMap (LaurentSeries K) D.F).injective (h0.trans (map_zero _).symm))
  have hb0_F_ne : algebraMap (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g) D.F b0.1 ≠ 0 :=
    fun h0 ↦ nonZeroDivisors.ne_zero b0.2
      ((IsFractionRing.injective (twistedChainAlg D.hE D.O D.hup D.huq D.he D.u₀ D.g) D.F)
        (h0.trans (map_zero _).symm))
  have hb_ne : b ≠ 0 := fun h0 ↦ mul_ne_zero hTK_ne hb0_F_ne (congrArg Subtype.val h0)
  have hf_eq : f = a.1 / b.1 := by
    rw [eq_div_iff (Subtype.coe_ne_coe.mpr hb_ne)]
    change f * (algebraMap (LaurentSeries K) D.F (HahnSeries.single (Kmax : ℤ) (1 : K)) *
        algebraMap _ D.F b0.1) = _
    rw [← mul_assoc, mul_comm f, mul_assoc, hab]
  have ha_ne : a ≠ 0 := fun h0 ↦ hf (by
    rw [hf_eq, congrArg Subtype.val h0, ZeroMemClass.coe_zero, zero_div])
  exact ⟨a, b, ha_ne, hb_ne, hf_eq⟩

/-- **Smooth leading-coefficient specialization identity** (`EllipticChainSpec.ord_lead_smooth`)
for every nonzero `f : D.F`. -/
theorem ord_lead_smooth (f : D.F) (hf : f ≠ 0) (i : Fin D.g) (P : Place K E)
    (hp : i.1 = 0 ∨ P ≠ D.p) (hq : i.1 + 1 = D.g ∨ P ≠ D.q) :
    P.ord (D.eval i f).leadingCoeff =
      sumWhere (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support
        (fun Q ↦ D.spec Q = .smooth i P) (fun Q ↦ Q.ord f * (Q.degree : ℤ)) := by
  classical
  obtain ⟨a, b, ha, hb, rfl⟩ := D.exists_finChart_div_eq hf
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  have hb1 : b.1 ≠ 0 := Subtype.coe_ne_coe.mpr hb
  have hA := (D.ord_lead_finChart_eq ha).1 i P hp hq
  have hB := (D.ord_lead_finChart_eq hb).1 i P hp hq
  have hLHS : P.ord (D.eval i (a.1 / b.1)).leadingCoeff =
      P.ord (D.eval i a.1).leadingCoeff - P.ord (D.eval i b.1).leadingCoeff := by
    rw [map_div₀, div_eq_mul_inv, HahnSeries.leadingCoeff_mul, leadingCoeff_inv_eq,
      P.ord_mul (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1))
        (inv_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i hb1))),
      P.ord_inv]
    ring
  let T : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support ∪
    (Divisor.principal D.isFunctionField (Units.mk0 b.1 hb1)).support ∪
    (Divisor.principal D.isFunctionField (Units.mk0 (a.1 / b.1) hf)).support
  rw [hLHS, hA, hB,
    D.sumWhere_principal_eq_of_subset ha1 T
      (Finset.subset_union_left.trans Finset.subset_union_left),
    D.sumWhere_principal_eq_of_subset hb1 T
      (Finset.subset_union_right.trans Finset.subset_union_left),
    D.sumWhere_principal_eq_of_subset hf T Finset.subset_union_right]
  simp only [sumWhere_eq_sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Q.ord_div ha1 hb1]; ring

/-- **Nodal leading-coefficient specialization identity** (`EllipticChainSpec.ord_lead_node`)
for every nonzero `f : D.F`. -/
theorem ord_lead_node (f : D.F) (hf : f ≠ 0) (i : ℕ) (hi : i + 1 < D.g) :
    D.q.ord (D.eval ⟨i, by omega⟩ f).leadingCoeff +
      D.p.ord (D.eval ⟨i + 1, hi⟩ f).leadingCoeff =
      sumWhere (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support
        (fun Q ↦ D.spec Q = .node i hi) (fun Q ↦ Q.ord f * (Q.degree : ℤ)) := by
  classical
  obtain ⟨a, b, ha, hb, rfl⟩ := D.exists_finChart_div_eq hf
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  have hb1 : b.1 ≠ 0 := Subtype.coe_ne_coe.mpr hb
  have hA := (D.ord_lead_finChart_eq ha).2 i hi
  have hB := (D.ord_lead_finChart_eq hb).2 i hi
  have hL : D.q.ord (D.eval ⟨i, by omega⟩ (a.1 / b.1)).leadingCoeff =
      D.q.ord (D.eval ⟨i, by omega⟩ a.1).leadingCoeff -
      D.q.ord (D.eval ⟨i, by omega⟩ b.1).leadingCoeff := by
    rw [map_div₀, div_eq_mul_inv, HahnSeries.leadingCoeff_mul, leadingCoeff_inv_eq,
      D.q.ord_mul (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero ⟨i, by omega⟩ ha1))
        (inv_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero ⟨i, by omega⟩ hb1))),
      D.q.ord_inv]
    ring
  have hR : D.p.ord (D.eval ⟨i + 1, hi⟩ (a.1 / b.1)).leadingCoeff =
      D.p.ord (D.eval ⟨i + 1, hi⟩ a.1).leadingCoeff -
      D.p.ord (D.eval ⟨i + 1, hi⟩ b.1).leadingCoeff := by
    rw [map_div₀, div_eq_mul_inv, HahnSeries.leadingCoeff_mul, leadingCoeff_inv_eq,
      D.p.ord_mul (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero ⟨i + 1, hi⟩ ha1))
        (inv_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero ⟨i + 1, hi⟩ hb1))),
      D.p.ord_inv]
    ring
  let T : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support ∪
    (Divisor.principal D.isFunctionField (Units.mk0 b.1 hb1)).support ∪
    (Divisor.principal D.isFunctionField (Units.mk0 (a.1 / b.1) hf)).support
  have hLHS : D.q.ord (D.eval ⟨i, by omega⟩ (a.1 / b.1)).leadingCoeff +
      D.p.ord (D.eval ⟨i + 1, hi⟩ (a.1 / b.1)).leadingCoeff =
      (D.q.ord (D.eval ⟨i, by omega⟩ a.1).leadingCoeff +
        D.p.ord (D.eval ⟨i + 1, hi⟩ a.1).leadingCoeff) -
      (D.q.ord (D.eval ⟨i, by omega⟩ b.1).leadingCoeff +
        D.p.ord (D.eval ⟨i + 1, hi⟩ b.1).leadingCoeff) := by linarith
  rw [hLHS, hA, hB,
    D.sumWhere_principal_eq_of_subset ha1 T
      (Finset.subset_union_left.trans Finset.subset_union_left),
    D.sumWhere_principal_eq_of_subset hb1 T
      (Finset.subset_union_right.trans Finset.subset_union_left),
    D.sumWhere_principal_eq_of_subset hf T Finset.subset_union_right]
  simp only [sumWhere_eq_sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Q.ord_div ha1 hb1]; ring

end TwistedChainSpec

end AlgebraicGeometry
