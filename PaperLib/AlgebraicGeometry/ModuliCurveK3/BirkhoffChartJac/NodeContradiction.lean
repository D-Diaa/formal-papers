module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffChartJac.ValuationHelpers
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalExt

import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianIdealGluing.TruncLocalization
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Node-Open Jacobian Contradiction for Rational Combs

Establishes the nilpotent-off-diagonal determinant lemma and the node-open Jacobian contradiction
`not_nodeOpen_of_jac_zero`: if a first-order specialization `χ₁` into `V / (v²)` (for a valuation
subring `V ⊆ F` and nonzero non-unit `v ∈ V`) annihilates a first-order smoothing ideal `I₀1`
lifting `combIdeal0 C` together with all `(r - 1) × (r - 1)` Jacobian minors modulo `v²`, then
its residue homomorphism vanishes on the node-chart open denominator `sNode0 hr C i m`.

## Main declarations

* `AlgebraicGeometry.not_nodeOpen_of_jac_zero`: vanishing of `χ₁` on `I₀1` and all first-order
  `(r - 1) × (r - 1)` Jacobian minors modulo `v²` forces the residue hom to vanish on
  `sNode0 hr C i m`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section NodeContradiction

open PaperLib.AlgebraicGeometry (nodePt)

/-- Nilpotent off-diagonal determinant lemma: if `v ^ 2 = 0` and every off-diagonal entry of
`A : Matrix (Fin n) (Fin n) R` lies in `Ideal.span {v}`, then `A.det = ∏ i, A i i`. -/
private theorem det_eq_prod_diag_of_offDiag_mem_span {R : Type*} [CommRing R] {n : ℕ}
    {v : R} (hv2 : v ^ 2 = 0) (A : Matrix (Fin n) (Fin n) R)
    (hoff : ∀ i j : Fin n, i ≠ j → A i j ∈ Ideal.span {v}) :
    A.det = ∏ i : Fin n, A i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ1
    have hex1 : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
      by_contra hall
      apply hσ1
      apply Equiv.ext
      intro i
      by_contra hne
      exact hall ⟨i, hne⟩
    obtain ⟨i₁, hi₁⟩ := hex1
    let i₂ : Fin n := σ i₁
    have h12 : i₁ ≠ i₂ := hi₁.symm
    have hi₂ : σ i₂ ≠ i₂ := fun h ↦ h12 (σ.injective h.symm)
    have hprod0 : ∏ i : Fin n, A (σ i) i = 0 := by
      have h12' : σ⁻¹ i₁ ≠ σ⁻¹ i₂ := fun h ↦ h12 (σ⁻¹.injective h)
      have hmem1 : σ⁻¹ i₁ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      have hmem2 : σ⁻¹ i₂ ∈ Finset.univ.erase (σ⁻¹ i₁) :=
        Finset.mem_erase.mpr ⟨h12'.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ A (σ i) i) hmem1,
        ← Finset.mul_prod_erase (Finset.univ.erase (σ⁻¹ i₁)) (fun i ↦ A (σ i) i) hmem2]
      have ha1 : A (σ (σ⁻¹ i₁)) (σ⁻¹ i₁) ∈ Ideal.span {v} := by
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact hoff i₁ (σ.symm i₁) fun h ↦ hi₁ (by
          have h' := congrArg σ h; rw [Equiv.apply_symm_apply] at h'; exact h')
      have ha2 : A (σ (σ⁻¹ i₂)) (σ⁻¹ i₂) ∈ Ideal.span {v} := by
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact hoff i₂ (σ.symm i₂) fun h ↦ hi₂ (by
          have h' := congrArg σ h; rw [Equiv.apply_symm_apply] at h'; exact h')
      obtain ⟨d₁, hd₁⟩ := Ideal.mem_span_singleton.mp ha1
      obtain ⟨d₂, hd₂⟩ := Ideal.mem_span_singleton.mp ha2
      rw [hd₁, hd₂]
      let P := ∏ x ∈ (Finset.univ.erase (σ⁻¹ i₁)).erase (σ⁻¹ i₂), A (σ x) x
      change (v * d₁) * ((v * d₂) * P) = 0
      calc (v * d₁) * ((v * d₂) * P) = v ^ 2 * (d₁ * d₂ * P) := by ring
        _ = 0 := by rw [hv2, zero_mul]
    rw [hprod0, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Node-open Jacobian contradiction**: if the valuation specialization to `V` vanishes on `I₀1`
and all first-order `(r - 1) × (r - 1)` Jacobian minors mod `v ^ 2`, then its residue hom `χ₀`
must vanish on every node open element `sNode0 hr C i m`. -/
theorem not_nodeOpen_of_jac_zero {k F : Type*} [Field k] [Field F]
    {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (V : ValuationSubring F) (v : V) (hv_ne : v ≠ 0) (hv_max : v ∈ IsLocalRing.maximalIdeal V)
    (I₀1 : Ideal (TruncPoly (MvPolynomial (Fin r) k) 1))
    (hI₀1_base : Ideal.map (truncToBase (MvPolynomial (Fin r) k) 1) I₀1 = combIdeal0 C)
    (hnode : ∃ (h : TruncPoly (Localization.Away (sNode0 hr C i m)) 1)
        (q : Localization.Away (sNode0 hr C i m)),
      h ∈ Ideal.map (truncMap
        (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))) 1) I₀1 ∧
      h = truncC (Localization.Away (sNode0 hr C i m)) 1
            (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
              (nodeA0 hr C i m * nodeB0 hr C i m)) +
        truncEps (Localization.Away (sNode0 hr C i m)) 1 *
          truncC (Localization.Away (sNode0 hr C i m)) 1 q ∧
      evNodePt0 hr C i m q = 1)
    (χ₁ : TruncPoly (MvPolynomial (Fin r) k) 1 →+* (V ⧸ Ideal.span {v ^ 2}))
    (hχ₁_eps : χ₁ (truncEps (MvPolynomial (Fin r) k) 1) =
      Ideal.Quotient.mk (Ideal.span {v ^ 2}) v)
    (hχ₁_I : ∀ f ∈ I₀1, χ₁ f = 0)
    (hχ₁_jac : ∀ (f : Fin (r - 1) → MvPolynomial (Fin r) (TruncPoly k 1)),
      (∀ l, mvToTrunc k r 1 (f l) ∈ I₀1) →
      ∀ (cols : Fin (r - 1) → Fin r),
        (Matrix.of fun l c ↦
          χ₁ (mvToTrunc k r 1 (MvPolynomial.pderiv (cols c) (f l)))).det = 0)
    (hχ₀_s₀ : Ideal.quotientMap (I := Ideal.span {v ^ 2}) (IsLocalRing.maximalIdeal V)
      (RingHom.id V) (show Ideal.span {v ^ 2} ≤ _ from by
        rw [Ideal.comap_id, Ideal.span_singleton_le_iff_mem, sq]
        exact Ideal.mul_mem_left _ v hv_max)
      (χ₁ (truncC (MvPolynomial (Fin r) k) 1 (sNode0 hr C i m))) ≠ 0) : False := by
  classical
  let P := MvPolynomial (Fin r) k
  let s₀ : P := sNode0 hr C i m
  let g : Fin (r - 2) → P := nodeG0 hr C i m
  let a : P := nodeA0 hr C i m
  let b : P := nodeB0 hr C i m
  let tup : Fin r → P := nodeTuple0 hr C i m
  let R2 := V ⧸ Ideal.span {v ^ 2}
  let mk2 : V →+* R2 := Ideal.Quotient.mk (Ideal.span {v ^ 2})
  let vbar : R2 := mk2 v
  have hvbar2 : vbar ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let E := V ⧸ IsLocalRing.maximalIdeal V
  let _ : Field E := Ideal.Quotient.field (IsLocalRing.maximalIdeal V)
  let mkE : V →+* E := Ideal.Quotient.mk (IsLocalRing.maximalIdeal V)
  let mkE2 : R2 →+* E := Ideal.quotientMap (I := Ideal.span {v ^ 2}) (IsLocalRing.maximalIdeal V)
    (RingHom.id V) (show Ideal.span {v ^ 2} ≤ _ from by
      rw [Ideal.comap_id, Ideal.span_singleton_le_iff_mem, sq]
      exact Ideal.mul_mem_left _ v hv_max)
  have hmkE2_vbar : mkE2 vbar = 0 := by
    change mkE v = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hv_max
  let χB : P →+* R2 := χ₁.comp (truncC P 1)
  let χ₀ : P →+* E := mkE2.comp χB
  have hχ₀_s₀' : χ₀ s₀ ≠ 0 := hχ₀_s₀
  have hunit_s₀ : IsUnit (χB s₀) := by
    obtain ⟨xV, hxV⟩ := Ideal.Quotient.mk_surjective (χB s₀)
    have hxV_not_max : xV ∉ IsLocalRing.maximalIdeal V := fun hmem ↦ hχ₀_s₀' (by
      change mkE2 (χB s₀) = 0
      rw [← hxV]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have hxV_unit : IsUnit xV := by
      by_contra hnot
      exact hxV_not_max ((IsLocalRing.mem_maximalIdeal xV).mpr hnot)
    rw [← hxV]
    exact hxV_unit.map mk2
  have hunit_add_v : ∀ (u : R2), IsUnit u → ∀ c : R2, IsUnit (u + vbar * c) := fun u hu c ↦
    isUnit_iff_exists_inv.mpr ⟨↑(hu.unit⁻¹) * (1 - ↑(hu.unit⁻¹) * (vbar * c)), by
      have h1 : u * ↑(hu.unit⁻¹) = 1 := hu.unit.mul_inv
      calc (u + vbar * c) * (↑(hu.unit⁻¹) * (1 - ↑(hu.unit⁻¹) * (vbar * c)))
          = (u * ↑(hu.unit⁻¹)) - (u * ↑(hu.unit⁻¹)) * (↑(hu.unit⁻¹) * (vbar * c)) +
              (↑(hu.unit⁻¹) * (vbar * c)) -
              vbar ^ 2 * (↑(hu.unit⁻¹) ^ 2 * c ^ 2) := by ring
        _ = 1 := by rw [h1, hvbar2]; ring⟩
  -- Clear denominators on `g l` to obtain first-order lifts `F_l ∈ I₀1`.
  have hg_lift : ∀ l : Fin (r - 2), ∃ (Kl : ℕ) (Rl : P),
      truncC P 1 (s₀ ^ Kl * g l) + truncEps P 1 * truncC P 1 Rl ∈ I₀1 := by
    intro l
    have hmem_loc : algebraMap P (Localization.Away s₀) (g l) ∈
        Ideal.map (algebraMap P (Localization.Away s₀)) (combIdeal0 C) := by
      rw [map_combIdeal0_sNode0 hr C i m, nodeSeq0_def]
      refine Ideal.subset_span ⟨⟨l.val, by have := l.isLt; omega⟩, ?_⟩
      change algebraMap P _ (Fin.snoc (α := fun _ ↦ P) g (a * b)
        (Fin.cast (by omega) ⟨l.val, by have := l.isLt; omega⟩)) = _
      have hcast : Fin.cast (by omega : r - 1 = (r - 2) + 1)
          ⟨l.val, by have := l.isLt; omega⟩ = l.castSucc := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
    obtain ⟨Kl, hKl⟩ := (mem_map_away_iff_of_isLoc s₀ (combIdeal0 C) (g l)).mp hmem_loc
    rw [← hI₀1_base] at hKl
    have hsurj : Function.Surjective (truncToBase P 1) := fun f ↦
      ⟨truncC P 1 f, truncToBase_truncC 1 f⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hKl
    obtain ⟨Rl, hRl⟩ := truncPoly_one_eq z
    refine ⟨Kl, Rl, ?_⟩
    rw [← hz_eq, ← hRl]
    exact hz_mem
  choose Kg Rg hFg using hg_lift
  -- Clear denominators on the node smoothing equation `h = a * b + ε * q`.
  obtain ⟨h_loc, q_loc, hh_mem, hh_eq, hq_ev⟩ := hnode
  obtain ⟨⟨Q0, ⟨_, Mq, rfl⟩⟩, hQ0⟩ := IsLocalization.surj (Submonoid.powers s₀) q_loc
  have hQ0' : q_loc * algebraMap P (Localization.Away s₀) (s₀ ^ Mq) =
      algebraMap P (Localization.Away s₀) Q0 := by
    simpa [map_pow] using hQ0
  let H0 : TruncPoly P 1 :=
    truncC P 1 (s₀ ^ Mq * (a * b)) + truncEps P 1 * truncC P 1 Q0
  have hH0_map : truncMap (algebraMap P (Localization.Away s₀)) 1 H0 ∈
      Ideal.map (truncMap (algebraMap P (Localization.Away s₀)) 1) I₀1 := by
    have heq : truncMap (algebraMap P (Localization.Away s₀)) 1 H0 =
        truncC (Localization.Away s₀) 1
          (algebraMap P (Localization.Away s₀) (s₀ ^ Mq)) * h_loc := by
      rw [hh_eq, mul_add]
      dsimp only [H0]
      simp only [map_add, map_mul, truncMap_truncC, truncMap_truncEps]
      congr 1
      calc truncEps (Localization.Away s₀) 1 *
            truncC (Localization.Away s₀) 1 (algebraMap P (Localization.Away s₀) Q0)
          = truncEps (Localization.Away s₀) 1 *
              truncC (Localization.Away s₀) 1
                (q_loc * algebraMap P (Localization.Away s₀) (s₀ ^ Mq)) := by rw [hQ0']
        _ = _ := by rw [map_mul]; ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ hh_mem
  let _ : Algebra (TruncPoly P 1) (TruncPoly (Localization.Away s₀) 1) :=
    (truncMap (algebraMap P (Localization.Away s₀)) 1).toAlgebra
  have _ := isLocalization_truncPoly_away s₀ 1
  obtain ⟨Kh, hKh⟩ := (mem_map_away_iff_of_isLoc (truncC P 1 s₀) I₀1 H0).mp hH0_map
  let K : ℕ := Kh + Mq
  let Q : P := s₀ ^ Kh * Q0
  let H : TruncPoly P 1 := truncC P 1 (s₀ ^ K * (a * b)) + truncEps P 1 * truncC P 1 Q
  have hH_mem : H ∈ I₀1 := by
    have hEq : H = truncC P 1 s₀ ^ Kh * H0 := by
      dsimp only [H, H0, K, Q]
      simp only [map_mul, map_pow, pow_add]
      ring
    rw [hEq]
    exact hKh
  have hQ_eval : MvPolynomial.eval (nodePt C 0 i m) Q =
      MvPolynomial.eval (nodePt C 0 i m) s₀ ^ K := by
    have hq0_ev : MvPolynomial.eval (nodePt C 0 i m) Q0 =
        MvPolynomial.eval (nodePt C 0 i m) s₀ ^ Mq := by
      have h := congrArg (evNodePt0 hr C i m) hQ0'
      rw [map_mul, hq_ev, one_mul, evNodePt0_algebraMap, evNodePt0_algebraMap, map_pow] at h
      exact h.symm
    dsimp only [Q, K]
    rw [map_mul, map_pow, hq0_ev, pow_add]
  -- Extract mod `vbar` relations from `χ₁ (F_l) = 0` and `χ₁ H = 0`.
  have hg_mem_v : ∀ l : Fin (r - 2), χB (g l) ∈ Ideal.span {vbar} := fun l ↦ by
    have h0 := hχ₁_I _ (hFg l)
    dsimp only [P] at h0
    rw [map_add χ₁, map_mul χ₁, hχ₁_eps] at h0
    change χB (s₀ ^ Kg l * g l) + vbar * χB (Rg l) = 0 at h0
    rw [map_mul, map_pow] at h0
    let hinv_s := (hunit_s₀.pow (Kg l)).unit
    have heq : χB (g l) = vbar * (-(↑(hinv_s⁻¹) * χB (Rg l))) := by
      have h1 : (hinv_s : R2) * χB (g l) = vbar * (-χB (Rg l)) := by
        have := eq_neg_of_add_eq_zero_left h0
        simpa [hinv_s, mul_neg] using this
      calc χB (g l) = ↑(hinv_s⁻¹) * ((hinv_s : R2) * χB (g l)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑(hinv_s⁻¹) * (vbar * (-χB (Rg l))) := by rw [h1]
        _ = _ := by ring
    exact Ideal.mem_span_singleton.mpr ⟨_, heq⟩
  have hab_mem_v : χB a * χB b ∈ Ideal.span {vbar} := by
    have h0 := hχ₁_I H hH_mem
    dsimp only [H, P] at h0
    rw [map_add χ₁, map_mul χ₁, hχ₁_eps] at h0
    change χB (s₀ ^ K * (a * b)) + vbar * χB Q = 0 at h0
    rw [map_mul, map_pow, map_mul] at h0
    let hinv_s := (hunit_s₀.pow K).unit
    have heq : χB a * χB b = vbar * (-(↑(hinv_s⁻¹) * χB Q)) := by
      have h1 : (hinv_s : R2) * (χB a * χB b) = vbar * (-χB Q) := by
        have := eq_neg_of_add_eq_zero_left h0
        simpa [hinv_s, mul_neg] using this
      calc χB a * χB b = ↑(hinv_s⁻¹) * ((hinv_s : R2) * (χB a * χB b)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑(hinv_s⁻¹) * (vbar * (-χB Q)) := by rw [h1]
        _ = _ := by ring
    exact Ideal.mem_span_singleton.mpr ⟨_, heq⟩
  -- Build the `r - 1` polynomials in `MvPolynomial (Fin r) (TruncPoly k 1)` lifting `(F_l, H)`.
  let fPoly : Fin (r - 1) → MvPolynomial (Fin r) (TruncPoly k 1) := fun idx ↦
    if h : idx.val < r - 2 then
      MvPolynomial.map (truncC k 1) (s₀ ^ Kg ⟨idx.val, h⟩ * g ⟨idx.val, h⟩) +
        MvPolynomial.C (truncEps k 1) * MvPolynomial.map (truncC k 1) (Rg ⟨idx.val, h⟩)
    else
      MvPolynomial.map (truncC k 1) (s₀ ^ K * (a * b)) +
        MvPolynomial.C (truncEps k 1) * MvPolynomial.map (truncC k 1) Q
  have hfPoly_mem : ∀ idx, mvToTrunc k r 1 (fPoly idx) ∈ I₀1 := fun idx ↦ by
    dsimp only [fPoly]
    split_ifs with h
    · rw [map_add (mvToTrunc k r 1), mvToTrunc_map_truncC, map_mul (mvToTrunc k r 1),
        mvToTrunc_C, truncMap_truncEps, mvToTrunc_map_truncC]
      exact hFg ⟨idx.val, h⟩
    · rw [map_add (mvToTrunc k r 1), mvToTrunc_map_truncC, map_mul (mvToTrunc k r 1),
        mvToTrunc_C, truncMap_truncEps, mvToTrunc_map_truncC]
      exact hH_mem
  -- Invert `M₀ = Jac(nodeTuple0)` in `R2`.
  let M₀ : Matrix (Fin r) (Fin r) R2 :=
    Matrix.of fun idx col ↦ χB (MvPolynomial.pderiv col (tup idx))
  have hM₀_unit : IsUnit M₀.det := by
    obtain ⟨c, hc⟩ := nodeJacDet0_dvd_sNode0 hr C i m
    have hc' := congrArg χB hc
    rw [map_mul, RingHom.map_det] at hc'
    exact isUnit_of_mul_isUnit_left (hc' ▸ hunit_s₀)
  let M₀inv : Matrix (Fin r) (Fin r) R2 := M₀⁻¹
  have hM₀_mul_inv : M₀ * M₀inv = 1 := Matrix.mul_nonsing_inv M₀ hM₀_unit
  let J : Matrix (Fin (r - 1)) (Fin r) R2 :=
    Matrix.of fun l c ↦ χ₁ (mvToTrunc k r 1 (MvPolynomial.pderiv c (fPoly l)))
  let D : Matrix (Fin (r - 1)) (Fin r) R2 := J * M₀inv
  -- Compute `J` modulo `Ideal.span {vbar}` in terms of rows of `M₀`.
  have hpderiv_fPoly : ∀ (p q : P) (c : Fin r),
      χ₁ (mvToTrunc k r 1 (MvPolynomial.pderiv c
        (MvPolynomial.map (truncC k 1) p +
          MvPolynomial.C (truncEps k 1) * MvPolynomial.map (truncC k 1) q))) =
        χB (MvPolynomial.pderiv c p) + vbar * χB (MvPolynomial.pderiv c q) := fun p q c ↦ by
    rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      pderiv_map_comm, pderiv_map_comm, map_add, map_mul, mvToTrunc_map_truncC,
      mvToTrunc_map_truncC, mvToTrunc_C, truncMap_truncEps, map_add, map_mul, hχ₁_eps]
    rfl
  have htup_lt : ∀ (l : Fin (r - 2)),
      tup ⟨l.val, by have := l.isLt; omega⟩ = g l := fun l ↦ by
    dsimp only [tup]; rw [nodeTuple0_def]
    change Fin.snoc (α := fun _ ↦ P) (Fin.snoc (α := fun _ ↦ P) g a) b
      (Fin.cast (by omega) ⟨l.val, by have := l.isLt; omega⟩) = g l
    have h1 : Fin.cast (by omega : r = (r - 2) + 1 + 1) ⟨l.val, by have := l.isLt; omega⟩ =
        l.castSucc.castSucc := Fin.ext rfl
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have htup_a : tup ⟨r - 2, by omega⟩ = a := by
    dsimp only [tup]; rw [nodeTuple0_def]
    change Fin.snoc (α := fun _ ↦ P) (Fin.snoc (α := fun _ ↦ P) g a) b
      (Fin.cast (by omega) ⟨r - 2, by omega⟩) = a
    have h1 : Fin.cast (by omega : r = (r - 2) + 1 + 1) ⟨r - 2, by omega⟩ =
        (Fin.last (r - 2)).castSucc := Fin.ext (by simp)
    rw [h1, Fin.snoc_castSucc, Fin.snoc_last]
  have htup_b : tup ⟨r - 1, by omega⟩ = b := by
    dsimp only [tup]; rw [nodeTuple0_def]
    change Fin.snoc (α := fun _ ↦ P) (Fin.snoc (α := fun _ ↦ P) g a) b
      (Fin.cast (by omega) ⟨r - 1, by omega⟩) = b
    have h1 : Fin.cast (by omega : r = (r - 2) + 1 + 1) ⟨r - 1, by omega⟩ =
        Fin.last ((r - 2) + 1) := Fin.ext (by simp; omega)
    rw [h1, Fin.snoc_last]
  have hD_lt : ∀ (l : Fin (r - 1)) (hl : l.val < r - 2) (j : Fin r),
      D l j - (if j.val = l.val then χB s₀ ^ Kg ⟨l.val, hl⟩ else 0) ∈
        Ideal.span {vbar} := by
    intro l hl j
    let l' : Fin (r - 2) := ⟨l.val, hl⟩
    let l_r : Fin r := ⟨l.val, by omega⟩
    have hrow : ∀ c : Fin r,
        J l c - χB s₀ ^ Kg l' * M₀ l_r c ∈ Ideal.span {vbar} := fun c ↦ by
      dsimp only [J, fPoly]
      rw [Matrix.of_apply]
      simp only [hl, ↓reduceDIte]
      rw [hpderiv_fPoly, MvPolynomial.pderiv_mul]
      change χB (MvPolynomial.pderiv c (s₀ ^ Kg l') * g l' +
            s₀ ^ Kg l' * MvPolynomial.pderiv c (g l')) +
          vbar * χB (MvPolynomial.pderiv c (Rg l')) - χB s₀ ^ Kg l' * M₀ l_r c ∈
        Ideal.span {vbar}
      rw [map_add χB, map_mul χB, map_mul χB, map_pow χB]
      have hM0_l : M₀ l_r c = χB (MvPolynomial.pderiv c (g l')) := by
        dsimp only [M₀, l_r]; rw [Matrix.of_apply, htup_lt l']
      rw [hM0_l]
      have hsub : χB (MvPolynomial.pderiv c (s₀ ^ Kg l')) * χB (g l') +
            χB s₀ ^ Kg l' * χB (MvPolynomial.pderiv c (g l')) +
            vbar * χB (MvPolynomial.pderiv c (Rg l')) -
            χB s₀ ^ Kg l' * χB (MvPolynomial.pderiv c (g l')) =
          χB (MvPolynomial.pderiv c (s₀ ^ Kg l')) * χB (g l') +
            vbar * χB (MvPolynomial.pderiv c (Rg l')) := by ring
      rw [hsub]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hg_mem_v l'))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    have hsum : D l j - (if j.val = l.val then χB s₀ ^ Kg l' else 0) =
        ∑ c : Fin r, (J l c - χB s₀ ^ Kg l' * M₀ l_r c) * M₀inv c j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have h1 : ∑ c : Fin r, M₀ l_r c * M₀inv c j = (if j.val = l.val then 1 else 0) := by
        have := congrFun (congrFun hM₀_mul_inv l_r) j
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [this]
        by_cases hjl : l_r = j
        · subst hjl; simp [l_r]
        · have hne : j.val ≠ l.val := fun h ↦ hjl (Fin.ext h.symm)
          simp [hjl, hne]
      rw [h1]
      split_ifs <;> simp [D, Matrix.mul_apply]
    rw [hsum]
    exact Ideal.sum_mem _ fun c _ ↦ Ideal.mul_mem_right _ _ (hrow c)
  have hD_last : ∀ (j : Fin r),
      D ⟨r - 2, by omega⟩ j -
        (if j.val = r - 2 then χB s₀ ^ K * χB b
         else if j.val = r - 1 then χB s₀ ^ K * χB a
         else 0) ∈ Ideal.span {vbar} := by
    intro j
    let lLast : Fin (r - 1) := ⟨r - 2, by omega⟩
    let ia : Fin r := ⟨r - 2, by omega⟩
    let ib : Fin r := ⟨r - 1, by omega⟩
    have hrow : ∀ c : Fin r,
        J lLast c - (χB s₀ ^ K * χB b * M₀ ia c + χB s₀ ^ K * χB a * M₀ ib c) ∈
          Ideal.span {vbar} := fun c ↦ by
      dsimp only [J, fPoly, lLast]
      rw [Matrix.of_apply]
      simp only [lt_irrefl, ↓reduceDIte]
      rw [hpderiv_fPoly, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
      change χB (MvPolynomial.pderiv c (s₀ ^ K) * (a * b) +
            s₀ ^ K * (MvPolynomial.pderiv c a * b + a * MvPolynomial.pderiv c b)) +
          vbar * χB (MvPolynomial.pderiv c Q) -
          (χB s₀ ^ K * χB b * M₀ ia c + χB s₀ ^ K * χB a * M₀ ib c) ∈
        Ideal.span {vbar}
      rw [map_add χB, map_mul χB, map_mul χB, map_mul χB, map_pow χB, map_add χB,
        map_mul χB, map_mul χB]
      have hMa : M₀ ia c = χB (MvPolynomial.pderiv c a) := by
        dsimp only [M₀, ia]; rw [Matrix.of_apply, htup_a]
      have hMb : M₀ ib c = χB (MvPolynomial.pderiv c b) := by
        dsimp only [M₀, ib]; rw [Matrix.of_apply, htup_b]
      rw [hMa, hMb]
      have hsub : χB (MvPolynomial.pderiv c (s₀ ^ K)) * (χB a * χB b) +
            χB s₀ ^ K * (χB (MvPolynomial.pderiv c a) * χB b +
              χB a * χB (MvPolynomial.pderiv c b)) +
            vbar * χB (MvPolynomial.pderiv c Q) -
            (χB s₀ ^ K * χB b * χB (MvPolynomial.pderiv c a) +
              χB s₀ ^ K * χB a * χB (MvPolynomial.pderiv c b)) =
          χB (MvPolynomial.pderiv c (s₀ ^ K)) * (χB a * χB b) +
            vbar * χB (MvPolynomial.pderiv c Q) := by ring
      rw [hsub]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hab_mem_v)
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    have hsum : D lLast j -
          (if j.val = r - 2 then χB s₀ ^ K * χB b
           else if j.val = r - 1 then χB s₀ ^ K * χB a
           else 0) =
        ∑ c : Fin r,
          (J lLast c - (χB s₀ ^ K * χB b * M₀ ia c + χB s₀ ^ K * χB a * M₀ ib c)) *
            M₀inv c j := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      have h1a : ∑ c : Fin r, M₀ ia c * M₀inv c j = (if j.val = r - 2 then 1 else 0) := by
        have := congrFun (congrFun hM₀_mul_inv ia) j
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [this]
        by_cases hja : ia = j
        · subst hja; simp [ia]
        · have hne : j.val ≠ r - 2 := fun h ↦ hja (Fin.ext h.symm)
          simp [hja, hne]
      have h1b : ∑ c : Fin r, M₀ ib c * M₀inv c j = (if j.val = r - 1 then 1 else 0) := by
        have := congrFun (congrFun hM₀_mul_inv ib) j
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [this]
        by_cases hjb : ib = j
        · subst hjb; simp [ib]
        · have hne : j.val ≠ r - 1 := fun h ↦ hjb (Fin.ext h.symm)
          simp [hjb, hne]
      rw [h1a, h1b]
      change D lLast j - _ = D lLast j - _
      congr 1
      by_cases h1 : j.val = r - 2
      · have hne12 : r - 2 ≠ r - 1 := by omega
        simp [h1, hne12]
      · by_cases h2 : j.val = r - 1
        · have hne21 : r - 1 ≠ r - 2 := by omega
          simp [h2, hne21]
        · simp [h1, h2]
    rw [hsum]
    exact Ideal.sum_mem _ fun c _ ↦ Ideal.mul_mem_right _ _ (hrow c)
  -- Every `(r - 1) × (r - 1)` minor of `D = J * M₀inv` vanishes in `R2`.
  have hD_minor_zero : ∀ cols : Fin (r - 1) → Fin r,
      (D.submatrix id cols).det = 0 := fun cols ↦ by
    have hmat : D.submatrix id cols =
        Matrix.of fun l c ↦ ∑ n : Fin r, J l n * M₀inv n (cols c) := by
      ext l c; rfl
    rw [hmat]
    exact Ideal.mem_bot.mp
      (det_mul_col_mem_span_minors (K := (⊥ : Ideal R2)) (fun l n ↦ J l n)
        (fun n c ↦ M₀inv n (cols c)) fun cols' ↦
        Ideal.mem_bot.mpr (hχ₁_jac fPoly hfPoly_mem cols'))
  have hr2_lt : r - 2 < r - 1 := by omega
  -- Minor 1 (omitting col `r - 1`) gives `χB b ∈ Ideal.span {vbar}`.
  have hb_mem_v : χB b ∈ Ideal.span {vbar} := by
    let cols1 : Fin (r - 1) → Fin r := fun c ↦ ⟨c.val, by have := c.isLt; omega⟩
    let A1 : Matrix (Fin (r - 1)) (Fin (r - 1)) R2 := D.submatrix id cols1
    have hoff1 : ∀ l c : Fin (r - 1),
        l ≠ c → A1 l c ∈ Ideal.span {vbar} := fun l c hlc ↦ by
      dsimp only [A1, cols1]
      rw [Matrix.submatrix_apply, id_eq]
      by_cases hl : l.val < r - 2
      · have h := hD_lt l hl ⟨c.val, by have := c.isLt; omega⟩
        have hne : c.val ≠ l.val := fun heq ↦ hlc (Fin.ext heq.symm)
        simpa [hne] using h
      · have hl_val : l.val = r - 2 := by have := l.isLt; omega
        have hl_eq : l = ⟨r - 2, hr2_lt⟩ := Fin.ext hl_val
        have hne1 : c.val ≠ r - 2 := fun heq ↦ hlc (hl_eq.trans (Fin.ext heq.symm))
        have hne2 : c.val ≠ r - 1 := by have := c.isLt; omega
        rw [hl_eq]
        have h := hD_last ⟨c.val, by have := c.isLt; omega⟩
        simpa [hne1, hne2] using h
    have hdet1 : ∏ l : Fin (r - 1), A1 l l = 0 := by
      rw [← det_eq_prod_diag_of_offDiag_mem_span hvbar2 A1 hoff1]
      exact hD_minor_zero cols1
    let lLast : Fin (r - 1) := ⟨r - 2, hr2_lt⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lLast)] at hdet1
    have hprod_unit : IsUnit (∏ l ∈ Finset.univ.erase lLast, A1 l l) := by
      refine Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ↦ IsUnit.mul) isUnit_one
        fun l hl ↦ ?_
      have hlt : l.val < r - 2 := by
        have hne : l ≠ lLast := (Finset.mem_erase.mp hl).1
        have := l.isLt
        have : l.val ≠ r - 2 := fun h ↦ hne (Fin.ext h)
        omega
      have hd := hD_lt l hlt ⟨l.val, by omega⟩
      simp only [↓reduceIte] at hd
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hd
      have hA : A1 l l = χB s₀ ^ Kg ⟨l.val, hlt⟩ + vbar * c := by
        change D l ⟨l.val, by omega⟩ = _; exact eq_add_of_sub_eq' hc
      rw [hA]
      exact hunit_add_v _ (hunit_s₀.pow (Kg ⟨l.val, hlt⟩)) c
    have hlast0 : A1 lLast lLast = 0 := hprod_unit.mul_left_eq_zero.mp hdet1
    have hd := hD_last ⟨r - 2, by omega⟩
    simp only [↓reduceIte] at hd
    change A1 lLast lLast - χB s₀ ^ K * χB b ∈ Ideal.span {vbar} at hd
    rw [hlast0, zero_sub, Ideal.neg_mem_iff] at hd
    let hinv_s := (hunit_s₀.pow K).unit
    have hb_eq : χB b = ↑(hinv_s⁻¹) * (χB s₀ ^ K * χB b) := by
      change χB b = ↑(hinv_s⁻¹) * ((hinv_s : R2) * χB b)
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [hb_eq]
    exact Ideal.mul_mem_left _ _ hd
  -- Minor 2 (omitting col `r - 2`) gives `χB a ∈ Ideal.span {vbar}`.
  have ha_mem_v : χB a ∈ Ideal.span {vbar} := by
    let cols2 : Fin (r - 1) → Fin r := fun c ↦
      if h : c.val < r - 2 then ⟨c.val, by omega⟩ else ⟨r - 1, by omega⟩
    let A2 : Matrix (Fin (r - 1)) (Fin (r - 1)) R2 := D.submatrix id cols2
    have hoff2 : ∀ l c : Fin (r - 1),
        l ≠ c → A2 l c ∈ Ideal.span {vbar} := fun l c hlc ↦ by
      dsimp only [A2, cols2]
      rw [Matrix.submatrix_apply, id_eq]
      by_cases hl : l.val < r - 2
      · split_ifs with hc
        · have h := hD_lt l hl ⟨c.val, by omega⟩
          have hne : c.val ≠ l.val := fun heq ↦ hlc (Fin.ext heq.symm)
          simpa [hne] using h
        · have h := hD_lt l hl ⟨r - 1, by omega⟩
          have hne : r - 1 ≠ l.val := by omega
          simpa [hne] using h
      · have hl_val : l.val = r - 2 := by have := l.isLt; omega
        have hl_eq : l = ⟨r - 2, hr2_lt⟩ := Fin.ext hl_val
        have hc : c.val < r - 2 := by
          have := c.isLt
          have hne : c.val ≠ r - 2 := fun h ↦ hlc (hl_eq.trans (Fin.ext h.symm))
          omega
        rw [hl_eq]
        simp only [hc, ↓reduceDIte]
        have h := hD_last ⟨c.val, by omega⟩
        have hne1 : c.val ≠ r - 2 := by omega
        have hne2 : c.val ≠ r - 1 := by omega
        simpa [hne1, hne2] using h
    have hdet2 : ∏ l : Fin (r - 1), A2 l l = 0 := by
      rw [← det_eq_prod_diag_of_offDiag_mem_span hvbar2 A2 hoff2]
      exact hD_minor_zero cols2
    let lLast : Fin (r - 1) := ⟨r - 2, hr2_lt⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lLast)] at hdet2
    have hprod_unit : IsUnit (∏ l ∈ Finset.univ.erase lLast, A2 l l) := by
      refine Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ↦ IsUnit.mul) isUnit_one
        fun l hl ↦ ?_
      have hlt : l.val < r - 2 := by
        have hne : l ≠ lLast := (Finset.mem_erase.mp hl).1
        have := l.isLt
        have : l.val ≠ r - 2 := fun h ↦ hne (Fin.ext h)
        omega
      have hd := hD_lt l hlt ⟨l.val, by omega⟩
      simp only [↓reduceIte] at hd
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hd
      have hA : A2 l l = χB s₀ ^ Kg ⟨l.val, hlt⟩ + vbar * c := by
        change D l (cols2 l) = _
        dsimp only [cols2]
        simp only [hlt, ↓reduceDIte]
        exact eq_add_of_sub_eq' hc
      rw [hA]
      exact hunit_add_v _ (hunit_s₀.pow (Kg ⟨l.val, hlt⟩)) c
    have hlast0 : A2 lLast lLast = 0 := hprod_unit.mul_left_eq_zero.mp hdet2
    have hd := hD_last ⟨r - 1, by omega⟩
    have hne12 : r - 1 ≠ r - 2 := by omega
    simp only [hne12, ↓reduceIte] at hd
    have hA2_last : A2 lLast lLast = D ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ := by
      change D lLast (cols2 lLast) = _
      dsimp only [cols2, lLast]
      simp only [lt_irrefl, ↓reduceDIte]
    rw [← hA2_last, hlast0, zero_sub, Ideal.neg_mem_iff] at hd
    let hinv_s := (hunit_s₀.pow K).unit
    have ha_eq : χB a = ↑(hinv_s⁻¹) * (χB s₀ ^ K * χB a) := by
      change χB a = ↑(hinv_s⁻¹) * ((hinv_s : R2) * χB a)
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [ha_eq]
    exact Ideal.mul_mem_left _ _ hd
  -- Combine `χB a, χB b ∈ (vbar)` to deduce `χB a * χB b = 0` and `χ₀ Q = 0`.
  have hab0 : χB a * χB b = 0 := by
    obtain ⟨ca, hca⟩ := Ideal.mem_span_singleton.mp ha_mem_v
    obtain ⟨cb, hcb⟩ := Ideal.mem_span_singleton.mp hb_mem_v
    rw [hca, hcb]
    calc vbar * ca * (vbar * cb) = vbar ^ 2 * (ca * cb) := by ring
      _ = 0 := by rw [hvbar2, zero_mul]
  have hvQ0 : vbar * χB Q = 0 := by
    have h0 := hχ₁_I H hH_mem
    dsimp only [H, P] at h0
    rw [map_add χ₁, map_mul χ₁, hχ₁_eps] at h0
    change χB (s₀ ^ K * (a * b)) + vbar * χB Q = 0 at h0
    rw [map_mul, map_mul, hab0, mul_zero, zero_add] at h0
    exact h0
  have hχ₀_Q_zero : χ₀ Q = 0 := by
    obtain ⟨qV, hqV⟩ := Ideal.Quotient.mk_surjective (χB Q)
    have hmem2 : v * qV ∈ Ideal.span {v ^ 2} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      change vbar * mk2 qV = 0
      rw [hqV, hvQ0]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem2
    have hqV_eq : qV = v * c := by
      apply mul_left_cancel₀ hv_ne
      calc v * qV = v ^ 2 * c := hc
        _ = v * (v * c) := by ring
    change mkE2 (χB Q) = 0
    rw [← hqV]
    change mkE qV = 0
    rw [hqV_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right c _ hv_max
  -- On the other hand, `χ₀` kills `nodeTuple0`, hence `mvMaxIdeal (nodePt C 0 i m)`.
  have hχ₀_tup : ∀ idx : Fin r, χ₀ (tup idx) = 0 := fun idx ↦ by
    have hmem_v : χB (tup idx) ∈ Ideal.span {vbar} := by
      by_cases h1 : idx.val < r - 2
      · have heq : idx = ⟨idx.val, by omega⟩ := Fin.ext rfl
        rw [heq, htup_lt ⟨idx.val, h1⟩]
        exact hg_mem_v ⟨idx.val, h1⟩
      · by_cases h2 : idx.val = r - 2
        · have heq : idx = ⟨r - 2, by omega⟩ := Fin.ext h2
          rw [heq, htup_a]
          exact ha_mem_v
        · have hval : idx.val = r - 1 := by have := idx.isLt; omega
          have heq : idx = ⟨r - 1, by omega⟩ := Fin.ext hval
          rw [heq, htup_b]
          exact hb_mem_v
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem_v
    change mkE2 (χB (tup idx)) = 0
    rw [hc, map_mul, hmkE2_vbar, zero_mul]
  let χ₀_loc : Localization.Away s₀ →+* E :=
    IsLocalization.Away.lift s₀ (isUnit_iff_ne_zero.mpr hχ₀_s₀')
  have hker_max : mvMaxIdeal (nodePt C 0 i m) ≤ RingHom.ker χ₀ := by
    intro p hp
    have hmap : algebraMap P (Localization.Away s₀) p ∈
        Ideal.span (Set.range (algebraMap P (Localization.Away s₀) ∘ tup)) := by
      rw [← map_mvMaxIdeal_sNode0 hr C i m]
      exact Ideal.mem_map_of_mem _ hp
    have hle : Ideal.span (Set.range (algebraMap P (Localization.Away s₀) ∘ tup)) ≤
        RingHom.ker χ₀_loc := by
      rw [Ideal.span_le]
      rintro _ ⟨idx, rfl⟩
      change χ₀_loc (algebraMap P (Localization.Away s₀) (tup idx)) = 0
      rw [IsLocalization.Away.lift_eq]
      exact hχ₀_tup idx
    have h0 := hle hmap
    change χ₀_loc (algebraMap P (Localization.Away s₀) p) = 0 at h0
    rwa [IsLocalization.Away.lift_eq] at h0
  have hQ_sub : Q - MvPolynomial.C (MvPolynomial.eval (nodePt C 0 i m) Q) ∈
      mvMaxIdeal (nodePt C 0 i m) := by
    rw [mem_mvMaxIdeal_iff, map_sub, MvPolynomial.eval_C, sub_self]
  have hχ₀_Q_eq : χ₀ Q = χ₀ (MvPolynomial.C (MvPolynomial.eval (nodePt C 0 i m) Q)) := by
    have h0 := hker_max hQ_sub
    change χ₀ (Q - MvPolynomial.C (MvPolynomial.eval (nodePt C 0 i m) Q)) = 0 at h0
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hχ₀_Q_ne : χ₀ Q ≠ 0 := by
    rw [hχ₀_Q_eq, hQ_eval]
    have hne_k : MvPolynomial.eval (nodePt C 0 i m) s₀ ^ K ≠ 0 :=
      pow_ne_zero K (sNode0_eval_ne_zero hr C i m)
    simpa only [RingHom.comp_apply, map_zero] using
      (χ₀.comp MvPolynomial.C).injective.ne_iff.mpr hne_k
  exact hχ₀_Q_ne hχ₀_Q_zero

end NodeContradiction

end AlgebraicGeometry
