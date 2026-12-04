module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.IntegralDomain
import TauCeti.GroupTheory.Perm.FinFour.Matching
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Classification
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# Klein–Faber–Beauville Classification of Finite Subgroups of $\mathrm{PSL}_2(K)$ and
  $\mathrm{PGL}_2(K)$

Over an algebraically closed field $K$, every finite subgroup $G \le \mathrm{PGL}_2(K)$ (or
$\mathrm{PSL}_2(K)$) whose order is coprime to $\mathrm{char}(K)$ (meaning `ringChar K = 0` or
`¬ ringChar K ∣ Nat.card G`) is isomorphic to a finite cyclic group, a finite dihedral group
`DihedralGroup n` ($2 \le n$, including the Klein four-group at $n = 2$), the tetrahedral group
`alternatingGroup (Fin 4)` ($A_4$), the octahedral group `Equiv.Perm (Fin 4)` ($S_4$), or the
icosahedral group `alternatingGroup (Fin 5)` ($A_5$).

## Main declarations

- `Matrix.ProjectiveSpecialLinearGroup.coprime_finite_subgroup_classification`:
  Klein–Faber–Beauville classification of finite coprime-order subgroups of `PSL(2, K)` over an
  algebraically closed field `K`.
- `Matrix.ProjGenLinGroup.coprime_finite_subgroup_classification`,
  `Matrix.ProjGenLinGroup.charZero_finite_subgroup_classification`:
  Klein–Faber–Beauville classification of finite coprime-order (and characteristic-zero) subgroups
  of `PGL(2, K)` over an algebraically closed field `K`.
-/

public section

open scoped MatrixGroups
open OnePoint Equiv

/-! ### 1. Fixed points, cyclic stabilizers, and Burnside classification in $\mathrm{PSL}_2(K)$ -/

namespace Matrix.ProjectiveSpecialLinearGroup

section CoprimeClassification

private lemma natCard_fixedBy_eq_two_of_char_two_odd_order {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] (hchar2 : ringChar K = 2) {g : PSL(2, K)} (hg1 : g ≠ 1)
    (hodd : Odd (orderOf g)) :
    Nat.card (MulAction.fixedBy (OnePoint K) g) = 2 := by
  have : CharP K 2 := hchar2 ▸ (inferInstance : CharP K (ringChar K))
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  set a : K := M 0 0
  set b : K := M 0 1
  set c : K := M 1 0
  set d : K := M 1 1
  have hdet : a * d - b * c = 1 := M.fin_two_mul_sub_mul_eq_one
  have h2zero : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg_eq : ∀ x : K, -x = x := fun x ↦ by linear_combination -x * h2zero
  have htr_ne : a + d ≠ 0 := by
    intro htr0
    have hM2 : M ^ 2 = 1 := by
      apply Subtype.ext
      rw [sq, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
      · have hd : d = a := by rw [← hneg_eq a]; exact eq_neg_of_add_eq_zero_right htr0
        change a * a + b * c = 1
        linear_combination hdet - a * hd + b * c * h2zero
      · change a * b + b * d = 0
        linear_combination b * htr0
      · change c * a + d * c = 0
        linear_combination c * htr0
      · have ha : a = d := by rw [← hneg_eq d]; exact eq_neg_of_add_eq_zero_left htr0
        change c * b + d * d = 1
        linear_combination hdet - ha * d + b * c * h2zero
    have hg2 : (M : PSL(2, K)) ^ 2 = 1 := by rw [← QuotientGroup.mk_pow, hM2, QuotientGroup.mk_one]
    have hdvd2 : orderOf (M : PSL(2, K)) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hg2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exact hg1 (orderOf_eq_one_iff.mp h1)
    · rw [h2] at hodd; exact absurd hodd (by decide)
  have hfix_coe : ∀ z : K, (M : PSL(2, K)) • (z : OnePoint K) = (z : OnePoint K) ↔
      c * z ^ 2 + (d - a) * z - b = 0 := by
    intro z
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [SpecialLinearGroup.coe_GL_coe_matrix]
    change (if c * z + d = 0 then (∞ : OnePoint K)
      else ↑((a * z + b) / (c * z + d))) = ↑z ↔ _
    by_cases hden : c * z + d = 0
    · simp only [hden, ↓reduceIte, OnePoint.infty_ne_coe, false_iff]
      intro hq
      have hbad : a * z + b = 0 := by
        have : c * z ^ 2 + (d - a) * z - b = (c * z + d) * z - (a * z + b) := by ring
        rw [this, hden, zero_mul, zero_sub, neg_eq_zero] at hq; exact hq
      rw [eq_neg_of_add_eq_zero_right hden, eq_neg_of_add_eq_zero_right hbad] at hdet
      exact one_ne_zero (by linear_combination -hdet)
    · simp only [hden, ↓reduceIte, OnePoint.coe_eq_coe, div_eq_iff hden]
      constructor <;> intro h <;> linear_combination -h
  have hfix_inf : (M : PSL(2, K)) • (∞ : OnePoint K) = ∞ ↔ c = 0 := mk_smul_infty_eq_infty_iff M
  have hda_eq : d - a = a + d := by rw [sub_eq_add_neg, hneg_eq, add_comm]
  by_cases hc : c = 0
  · let z₀ : K := b * (a + d)⁻¹
    have hset : MulAction.fixedBy (OnePoint K) (M : PSL(2, K)) = {∞, (z₀ : OnePoint K)} := by
      ext x; induction x using OnePoint.rec with
      | infty => rw [MulAction.mem_fixedBy, hfix_inf]; simp [hc]
      | coe z =>
        rw [MulAction.mem_fixedBy, hfix_coe, hda_eq, hc, zero_mul, zero_add]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
          OnePoint.coe_eq_coe]
        constructor
        · intro hz; dsimp only [z₀]; rw [← sub_eq_zero.mp hz]; field_simp [htr_ne]
        · intro rfl; dsimp only [z₀]; field_simp [htr_ne]; ring
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (OnePoint.infty_ne_coe z₀)]
  · let B : K := -b * c * (a + d)⁻¹ ^ 2
    let P : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C B
    have hPdeg : P.degree ≠ 0 := by
      rw [show P = Polynomial.X ^ 2 + (Polynomial.X + Polynomial.C B) by ring,
        Polynomial.degree_add_eq_left_of_degree_lt]
      · simp
      · calc (Polynomial.X + Polynomial.C B).degree
            ≤ max Polynomial.X.degree (Polynomial.C B).degree := Polynomial.degree_add_le _ _
          _ ≤ 1 := max_le (by simp) (Polynomial.degree_C_le.trans (by norm_num))
          _ < 2 := by norm_num
          _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root P hPdeg
    have hu_eq : u ^ 2 + u + B = 0 := by simpa [P] using hu
    let z₁ : K := u * (a + d) * c⁻¹
    let z₂ : K := (u + 1) * (a + d) * c⁻¹
    have hz_ne : z₁ ≠ z₂ := by
      intro h
      have h1 := congrArg (fun x ↦ x * c * (a + d)⁻¹) h
      dsimp only [z₁, z₂] at h1
      have h2 : u = u + 1 := by field_simp [hc, htr_ne] at h1; exact h1
      exact one_ne_zero (by linear_combination -h2)
    have hquad_iff : ∀ z : K, c * z ^ 2 + (a + d) * z - b = 0 ↔ z = z₁ ∨ z = z₂ := by
      intro z
      have hb_eq : b = (u ^ 2 + u) * (a + d) ^ 2 * c⁻¹ := by
        have hB2 : B = u ^ 2 + u := by
          have h1 : B = -(u ^ 2 + u) := eq_neg_of_add_eq_zero_right (by linear_combination hu_eq)
          rwa [hneg_eq] at h1
        have hB : b = B * (a + d) ^ 2 * c⁻¹ := by
          dsimp only [B]; rw [neg_mul, hneg_eq]; field_simp [hc, htr_ne]
        rw [hB, hB2]
      have hfact : c * (z - z₁) * (z - z₂) = c * z ^ 2 + (a + d) * z - b := by
        dsimp only [z₁, z₂]
        rw [hb_eq]
        have hexp : c * (z - u * (a + d) * c⁻¹) * (z - (u + 1) * (a + d) * c⁻¹) -
            (c * z ^ 2 + (a + d) * z - (u ^ 2 + u) * (a + d) ^ 2 * c⁻¹) =
            -(2 * z * u * (a + d) + 2 * z * (a + d) -
              2 * (u ^ 2 + u) * (a + d) ^ 2 * c⁻¹) := by
          field_simp [hc]; ring
        have h0 : 2 * z * u * (a + d) + 2 * z * (a + d) -
            2 * (u ^ 2 + u) * (a + d) ^ 2 * c⁻¹ = 0 := by
          linear_combination
            (z * u * (a + d) + z * (a + d) - (u ^ 2 + u) * (a + d) ^ 2 * c⁻¹) * h2zero
        apply sub_eq_zero.mp
        rw [hexp, h0, neg_zero]
      rw [← hfact]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h1 | h2
        · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc))
        · exact Or.inr (sub_eq_zero.mp h2)
      · rintro (rfl | rfl) <;> simp
    have hset : MulAction.fixedBy (OnePoint K) (M : PSL(2, K)) =
        {(z₁ : OnePoint K), (z₂ : OnePoint K)} := by
      ext x; induction x using OnePoint.rec with
      | infty => rw [MulAction.mem_fixedBy, hfix_inf]; simp [hc]
      | coe z => rw [MulAction.mem_fixedBy, hfix_coe, hda_eq, hquad_iff]; simp
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair fun h ↦ hz_ne (OnePoint.coe_eq_coe.mp h)]

private lemma natCard_fixedBy_eq_two_of_mem_coprime_subgroup {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] {G : Subgroup PSL(2, K)} [Finite G]
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G) {g : G} (hg1 : g ≠ 1) :
    Nat.card (MulAction.fixedBy (OnePoint K) g.1) = 2 := by
  have hg1' : (g : PSL(2, K)) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
  have hord_eq : orderOf g.1 = orderOf g := Subgroup.orderOf_coe g
  have hord_dvd : orderOf g.1 ∣ Nat.card G := by
    rw [hord_eq]; exact orderOf_dvd_natCard (x := g)
  by_cases h2 : (2 : K) = 0
  · have hchar2 : ringChar K = 2 := by
      have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp h2
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
      · exact absurd h1 (CharP.char_ne_one K (ringChar K))
      · exact h2'
    have hnot2 : ¬ 2 ∣ Nat.card G := by
      rcases hcop with h0 | hnd
      · omega
      · rwa [hchar2] at hnd
    have hodd : Odd (orderOf g.1) := by
      rw [Nat.odd_iff]
      by_contra hev
      exact hnot2 (dvd_trans (by omega : 2 ∣ orderOf g.1) hord_dvd)
    exact natCard_fixedBy_eq_two_of_char_two_odd_order hchar2 hg1' hodd
  · have : NeZero (2 : K) := ⟨h2⟩
    have hnpar : ¬ IsParabolic g.1 := by
      intro hpar
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
      · have : Fact (ringChar K).Prime := ⟨hp⟩
        have hgp : g.1 ^ ringChar K = 1 := by
          obtain ⟨σ, c, _, hconj⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hpar
          have hcp : (upperRightHom c) ^ ringChar K = 1 := by
            rw [upperRightHom_apply, ← QuotientGroup.mk_pow]
            have hpow : ∀ n : ℕ, (SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) c) ^ n =
                SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) ((n : K) * c) := by
              intro n
              induction n with
              | zero => simp [SpecialLinearGroup.transvection_coeff_zero]
              | succ n ih =>
                rw [pow_succ, ih, ← SpecialLinearGroup.transvection_add]
                congr 1; push_cast; ring
            rw [hpow (ringChar K), CharP.cast_eq_zero K (ringChar K), zero_mul,
              SpecialLinearGroup.transvection_coeff_zero, QuotientGroup.mk_one]
          have hconj' : σ⁻¹ * g.1 * σ = upperRightHom c := by rw [hconj]; group
          have hconj_pow : ∀ m : ℕ, (σ⁻¹ * g.1 * σ) ^ m = σ⁻¹ * g.1 ^ m * σ := by
            intro m; induction m with
            | zero => simp
            | succ m ih => rw [pow_succ, ih, pow_succ]; group
          have h1 : σ⁻¹ * g.1 ^ ringChar K * σ = 1 := by rw [← hconj_pow, hconj', hcp]
          calc g.1 ^ ringChar K = σ * (σ⁻¹ * g.1 ^ ringChar K * σ) * σ⁻¹ := by group
            _ = 1 := by rw [h1]; group
        have hord_p : orderOf g.1 = ringChar K := orderOf_eq_prime hgp hg1'
        have hdvdG : ringChar K ∣ Nat.card G := hord_p ▸ hord_dvd
        rcases hcop with h0 | hnd
        · exact hp.ne_zero h0
        · exact hnd hdvdG
      · have : CharP K 0 := h0 ▸ inferInstance
        have : CharZero K := CharP.charP_to_charZero K
        have hord0 : orderOf g.1 = 0 := hpar.orderOf_eq_zero
        have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
        have hpos : 0 < orderOf g.1 := by rw [hord_eq]; exact hfin.orderOf_pos
        exact hpos.ne' hord0
    exact (Matrix.SpecialLinearGroup.natCard_fixedBy_eq_one_or_two_algClosed hg1').2 hnpar

private noncomputable def slLift {K : Type*} [Field K] (u : PSL(2, K)) : SL(2, K) :=
  Quotient.out u

private lemma mk_slLift {K : Type*} [Field K] (u : PSL(2, K)) :
    (slLift u : PSL(2, K)) = u := Quotient.out_eq' u

private lemma diagSq_eq_of_mk_eq {K : Type*} [Field K] {A B : SL(2, K)}
    (h : (A : PSL(2, K)) = (B : PSL(2, K))) :
    A 0 0 ^ 2 = B 0 0 ^ 2 := by
  rcases mk_eq_mk_iff.mp h with rfl | rfl
  · rfl
  · have : (-A : SL(2, K)) 0 0 = -(A 0 0) := rfl
    rw [this, neg_sq]

private lemma isCyclic_stabilizer_of_fixedBy_two {K : Type*} [Field K] [DecidableEq K]
    {G : Subgroup PSL(2, K)} [Finite G]
    (hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint K) g.1) = 2)
    (x : OnePoint K) :
    IsCyclic (MulAction.stabilizer G x) := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, K) (∞ : OnePoint K) x
  let S := MulAction.stabilizer G x
  have hmem_Binf : ∀ s : S, (σ⁻¹ * s.1.1 * σ) • (∞ : OnePoint K) = ∞ := fun s ↦ by
    rw [mul_smul, mul_smul, hσ]
    have hs : s.1.1 • x = x := s.2
    rw [hs, ← hσ, inv_smul_smul]
  have h10_out : ∀ s : S, (slLift (σ⁻¹ * s.1.1 * σ)) 1 0 = 0 := fun s ↦ by
    rw [← mk_smul_infty_eq_infty_iff, mk_slLift]
    exact hmem_Binf s
  let φ : S →* K :=
    { toFun := fun s ↦ (slLift (σ⁻¹ * s.1.1 * σ)) 0 0 ^ 2
      map_one' := by
        have h1 : (slLift (σ⁻¹ * (1 : PSL(2, K)) * σ) : PSL(2, K)) =
            ((1 : SL(2, K)) : PSL(2, K)) := by
          rw [mk_slLift, mul_one, inv_mul_cancel, QuotientGroup.mk_one]
        exact (diagSq_eq_of_mk_eq h1).trans (by simp)
      map_mul' := fun s₁ s₂ ↦ by
        set M₁ := slLift (σ⁻¹ * s₁.1.1 * σ)
        set M₂ := slLift (σ⁻¹ * s₂.1.1 * σ)
        set M₁₂ := slLift (σ⁻¹ * (s₁.1.1 * s₂.1.1) * σ)
        have hrel : (M₁₂ : PSL(2, K)) = ((M₁ * M₂ : SL(2, K)) : PSL(2, K)) := by
          rw [mk_slLift, QuotientGroup.mk_mul, mk_slLift, mk_slLift]; group
        have hsq := diagSq_eq_of_mk_eq hrel
        have h10_2 : M₂ 1 0 = 0 := h10_out s₂
        have hmul00 : (M₁ * M₂ : SL(2, K)) 0 0 = M₁ 0 0 * M₂ 0 0 := by
          change ((M₁ : Matrix (Fin 2) (Fin 2) K) * (M₂ : Matrix (Fin 2) (Fin 2) K)) 0 0 = _
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          change M₁ 0 0 * M₂ 0 0 + M₁ 0 1 * M₂ 1 0 = M₁ 0 0 * M₂ 0 0
          rw [h10_2, mul_zero, add_zero]
        change M₁₂ 0 0 ^ 2 = M₁ 0 0 ^ 2 * M₂ 0 0 ^ 2
        rw [hsq, hmul00, mul_pow] }
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ hφeq
    suffices hker : ∀ s : S, φ s = 1 → s = 1 by
      have hdet1 := (slLift (σ⁻¹ * s₁.1.1 * σ)).fin_two_mul_sub_mul_eq_one
      rw [h10_out s₁, mul_zero, sub_zero] at hdet1
      have hne1 : φ s₁ ≠ 0 := by
        change (slLift (σ⁻¹ * s₁.1.1 * σ)) 0 0 ^ 2 ≠ 0
        exact pow_ne_zero 2 fun h0 ↦ zero_ne_one (by rw [h0, zero_mul] at hdet1; exact hdet1)
      have hm := φ.map_mul s₁ (s₁⁻¹ * s₂)
      rw [mul_inv_cancel_left] at hm
      have hprod : φ s₁ * φ (s₁⁻¹ * s₂) = φ s₁ * 1 := by rw [← hm, hφeq, mul_one]
      exact inv_mul_eq_one.mp (hker _ (mul_left_cancel₀ hne1 hprod))
    intro s hs
    by_contra hs1
    have hsg1 : s.1 ≠ 1 := fun h ↦ hs1 (Subtype.ext h)
    let u : PSL(2, K) := σ⁻¹ * s.1.1 * σ
    let M : SL(2, K) := slLift u
    have hMu : (M : PSL(2, K)) = u := mk_slLift u
    have h10 : M 1 0 = 0 := h10_out s
    have ha2 : M 0 0 ^ 2 = 1 := hs
    have hdet := M.fin_two_mul_sub_mul_eq_one
    rw [h10, mul_zero, sub_zero] at hdet
    have ha_eq_d : M 0 0 = M 1 1 := by
      calc M 0 0 = M 0 0 * (M 0 0 * M 1 1) := by rw [hdet, mul_one]
        _ = M 0 0 ^ 2 * M 1 1 := by ring
        _ = M 1 1 := by rw [ha2, one_mul]
    have hu_trans : u = upperRightHom (M 0 0 * M 0 1) := by
      rw [← hMu]; exact mk_eq_upperRightHom M h10 ha_eq_d
    set w := M 0 0 * M 0 1
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, AddChar.map_zero_eq_one] at hu_trans
      have hs_eq1 : s.1.1 = 1 := by
        calc s.1.1 = σ * u * σ⁻¹ := by dsimp [u]; group
          _ = 1 := by rw [hu_trans]; group
      exact hsg1 (Subtype.ext hs_eq1)
    have hfix_u : MulAction.fixedBy (OnePoint K) u = {∞} := by
      ext y; induction y using OnePoint.rec with
      | infty => rw [MulAction.mem_fixedBy, hu_trans, upperRightHom_smul_infty]; simp
      | coe z => rw [MulAction.mem_fixedBy, hu_trans, upperRightHom_smul_coe]; simp [hw_ne]
    have hfix_s : MulAction.fixedBy (OnePoint K) s.1.1 = {σ • (∞ : OnePoint K)} := by
      ext y
      rw [MulAction.mem_fixedBy, Set.mem_singleton_iff]
      have hrel : s.1.1 = σ * u * σ⁻¹ := by dsimp [u]; group
      rw [hrel, mul_smul, mul_smul]
      constructor
      · intro hy
        have hy' : u • (σ⁻¹ • y) = σ⁻¹ • y := by
          have := congrArg (σ⁻¹ • ·) hy
          rwa [inv_smul_smul] at this
        have hmem : σ⁻¹ • y ∈ MulAction.fixedBy (OnePoint K) u := hy'
        rw [hfix_u, Set.mem_singleton_iff] at hmem
        have := congrArg (σ • ·) hmem
        rwa [smul_inv_smul] at this
      · rintro rfl
        rw [inv_smul_smul, hu_trans, upperRightHom_smul_infty]
    have hcard1 : Nat.card (MulAction.fixedBy (OnePoint K) s.1.1) = 1 := by
      rw [hfix_s, Nat.card_coe_set_eq, Set.ncard_singleton]
    have hcard2 := hfix2 s.1 hsg1
    omega
  exact isCyclic_of_injective_ringHom φ hφ_inj

private lemma recip_triple_classification {N n₁ n₂ n₃ : ℕ}
    (h2₁ : 2 ≤ n₁) (hle₁ : n₁ ≤ n₂) (hle₂ : n₂ ≤ n₃) (hNpos : 0 < N)
    (hsum : (1 : ℚ) / n₁ + 1 / n₂ + 1 / n₃ = 1 + 2 / N) :
    (n₁ = 2 ∧ n₂ = 2 ∧ N = 2 * n₃) ∨
      (n₁ = 2 ∧ n₂ = 3 ∧ n₃ = 3 ∧ N = 12) ∨
      (n₁ = 2 ∧ n₂ = 3 ∧ n₃ = 4 ∧ N = 24) ∨
      (n₁ = 2 ∧ n₂ = 3 ∧ n₃ = 5 ∧ N = 60) := by
  have hNne : (N : ℚ) ≠ 0 := by positivity
  have hgt1 : (1 : ℚ) < 1 / n₁ + 1 / n₂ + 1 / n₃ := by
    have : (0 : ℚ) < 2 / N := by positivity
    linarith
  have hn₁ : n₁ = 2 := by
    have hlt : n₁ < 3 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℚ) / n₁ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      have h2 : (1 : ℚ) / n₂ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge hle₁))
      have h3 : (1 : ℚ) / n₃ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num)
          (by exact_mod_cast (le_trans hge (le_trans hle₁ hle₂)))
      linarith
    omega
  subst hn₁
  have hn₂_cases : n₂ = 2 ∨ n₂ = 3 := by
    have hlt : n₂ < 4 := by
      by_contra hge; push Not at hge
      have h2 : (1 : ℚ) / n₂ ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      have h3 : (1 : ℚ) / n₃ ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge hle₂))
      linarith
    omega
  rcases hn₂_cases with rfl | rfl
  · left; refine ⟨rfl, rfl, ?_⟩
    norm_num at hsum
    have hn₃_ne : (n₃ : ℚ) ≠ 0 := by positivity
    exact_mod_cast (show (N : ℚ) = 2 * (n₃ : ℚ) by field_simp [hn₃_ne, hNne] at hsum; linarith)
  · have hn₃_cases : n₃ = 3 ∨ n₃ = 4 ∨ n₃ = 5 := by
      have hlt : n₃ < 6 := by
        by_contra hge; push Not at hge
        have h3 : (1 : ℚ) / n₃ ≤ 1 / 6 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
        linarith
      omega
    rcases hn₃_cases with rfl | rfl | rfl
    · right; left; refine ⟨rfl, rfl, rfl, ?_⟩
      exact_mod_cast (show (N : ℚ) = 12 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
    · right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
      exact_mod_cast (show (N : ℚ) = 24 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
    · right; right; right; refine ⟨rfl, rfl, rfl, ?_⟩
      exact_mod_cast (show (N : ℚ) = 60 by norm_num at hsum; field_simp [hNne] at hsum; linarith)

private lemma dihedral_of_index_two_cyclic {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} [IsCyclic C] (hidx : C.index = 2)
    (hinv : ∀ g : G, g ∉ C → g * g = 1) :
    Nonempty (G ≃* DihedralGroup (Nat.card C)) := by
  classical
  cases nonempty_fintype G
  obtain ⟨c₀, hc₀⟩ := IsCyclic.exists_generator (α := C)
  have hord_c₀ : orderOf (c₀ : G) = Nat.card C := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hc₀]
  have hnot_top : C ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hidx; omega
  obtain ⟨s, hs_not⟩ : ∃ s : G, s ∉ C := by
    by_contra hall; push Not at hall
    exact hnot_top (eq_top_iff.mpr fun x _ ↦ hall x)
  let t : G := s * (c₀ : G)
  have ht_not : t ∉ C := fun ht ↦ hs_not (by
    have := C.mul_mem ht (C.inv_mem c₀.2)
    simpa [t] using this)
  have hs_sq : s * s = 1 := hinv s hs_not
  have ht_sq : t * t = 1 := hinv t ht_not
  have hs_ne1 : s ≠ 1 := fun h1 ↦ hs_not (h1 ▸ C.one_mem)
  have ht_ne1 : t ≠ 1 := fun h1 ↦ ht_not (h1 ▸ C.one_mem)
  have hst : s * t = (c₀ : G) := by dsimp [t]; rw [← mul_assoc, hs_sq, one_mul]
  have hord_st : orderOf (s * t) = Nat.card C := hst ▸ hord_c₀
  have hgen : Subgroup.closure ({s, t} : Set G) = ⊤ := by
    let K := Subgroup.closure ({s, t} : Set G)
    have hsK : s ∈ K := Subgroup.subset_closure (by simp)
    have htK : t ∈ K := Subgroup.subset_closure (by simp)
    have hcK : (c₀ : G) ∈ K := hst ▸ K.mul_mem hsK htK
    have hCK : C ≤ K := fun x hx ↦ by
      obtain ⟨k, hk⟩ := hc₀ ⟨x, hx⟩
      have := congrArg Subtype.val hk
      simp only [Subgroup.coe_zpow] at this
      exact this ▸ K.zpow_mem hcK k
    have hmul := Subgroup.card_mul_index C
    rw [hidx] at hmul
    have hdvd := Subgroup.card_subgroup_dvd_card K
    have hK_eq : Nat.card K = Nat.card G := by
      obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 0 < m := by
        by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hm
        exact (Nat.card_pos (α := G)).ne' hm
      rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
      · simpa using hm.symm
      · have hK_gt : Nat.card C < Nat.card K := by
          by_contra hle; push Not at hle
          have heq : C = K := Subgroup.eq_of_le_of_card_ge hCK hle
          exact hs_not (heq ▸ hsK)
        nlinarith
    exact Subgroup.eq_top_of_card_eq K hK_eq
  exact ⟨(TauCeti.dihedralGroupMulEquiv hs_sq ht_sq hs_ne1 ht_ne1 hord_st hgen).symm⟩

private lemma embed_perm_of_orbit_card {K : Type*} [Field K] [DecidableEq K]
    {G : Subgroup PSL(2, K)}
    (hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint K) g.1) = 2)
    {x : OnePoint K} {n : ℕ} (hn3 : 3 ≤ n)
    (horb : Nat.card (MulAction.orbit G x) = n) :
    ∃ H : Subgroup (Perm (Fin n)), MulAction.IsPretransitive H (Fin n) ∧ Nonempty (G ≃* H) := by
  classical
  have : Finite (MulAction.orbit G x) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (MulAction.orbit G x) = Fintype.card (Fin n) := by
    rw [← Nat.card_eq_fintype_card, horb, Fintype.card_fin]
  let e : MulAction.orbit G x ≃ Fin n := Fintype.equivOfCardEq hcard_eq
  let ψ₀ : G →* Perm (MulAction.orbit G x) := MulAction.toPermHom G (MulAction.orbit G x)
  let ψ : G →* Perm (Fin n) := (Equiv.permCongrHom e).toMonoidHom.comp ψ₀
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hg1
    have hψ₀ : ψ₀ g = 1 :=
      (Equiv.permCongrHom e).injective (by
        change (Equiv.permCongrHom e) (ψ₀ g) = (Equiv.permCongrHom e) 1
        rw [map_one]
        exact hg)
    have hsub : (MulAction.orbit G x : Set (OnePoint K)) ⊆ MulAction.fixedBy (OnePoint K) g.1 := by
      intro y hy
      have hgy : g • (⟨y, hy⟩ : MulAction.orbit G x) = ⟨y, hy⟩ := by
        simpa [ψ₀] using Equiv.congr_fun hψ₀ ⟨y, hy⟩
      exact congrArg Subtype.val hgy
    have hfin_fix : (MulAction.fixedBy (OnePoint K) g.1).Finite :=
      Nat.finite_of_card_ne_zero (by rw [hfix2 g hg1]; omega)
    have hle := Set.ncard_le_ncard hsub hfin_fix
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, horb, hfix2 g hg1] at hle
    omega
  refine ⟨ψ.range, ?_, ⟨MulEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩⟩⟩
  rw [MulAction.isPretransitive_iff_orbit_eq_univ (e ⟨x, MulAction.mem_orbit_self x⟩)]
  apply Set.eq_univ_of_forall; intro i
  obtain ⟨⟨y, hy⟩, rfl⟩ := e.surjective i
  obtain ⟨g, rfl⟩ := hy
  refine ⟨⟨ψ g, ⟨g, rfl⟩⟩, ?_⟩
  change (Equiv.permCongr e) (ψ₀ g) (e ⟨x, MulAction.mem_orbit_self x⟩) = e ⟨g.1 • x, _⟩
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private lemma no_normal_zpowers_of_max_stab {K : Type*} [Field K] [DecidableEq K]
    {G : Subgroup PSL(2, K)} [Finite G]
    (hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint K) g.1) = 2)
    {M : ℕ} (hmax_stab : ∀ x : OnePoint K, Nat.card (MulAction.stabilizer G x) ≤ M)
    (hM_lt : 2 * M < Nat.card G) {g : G} (hg1 : g ≠ 1) :
    ¬ (Subgroup.zpowers g).Normal := by
  classical
  intro hnorm
  have hpos_f : 0 < Nat.card (MulAction.fixedBy (OnePoint K) g.1) := by
    rw [hfix2 g hg1]; omega
  have hne_f : Nonempty (MulAction.fixedBy (OnePoint K) g.1) := (Nat.card_pos_iff.mp hpos_f).1
  have hfin_f : Finite (MulAction.fixedBy (OnePoint K) g.1) := (Nat.card_pos_iff.mp hpos_f).2
  obtain ⟨⟨x₀, hx₀⟩⟩ := hne_f
  let F := MulAction.fixedBy (OnePoint K) g.1
  have hG_pres : ∀ (k : G) (y : F), k.1 • y.1 ∈ F := by
    intro k y
    have hconj_mem : k⁻¹ * g * k ∈ Subgroup.zpowers g := by
      simpa [mul_assoc] using hnorm.conj_mem g (Subgroup.mem_zpowers g) k⁻¹
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
    have hpow_fix : ∀ n : ℤ, (g ^ n).1 • y.1 = y.1 := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have hstep : g ^ ((n : ℤ) + 1) = g ^ (n : ℤ) * g := by group
        change (g ^ ((n : ℤ) + 1)).1 • y.1 = y.1
        rw [hstep, Subgroup.coe_mul, mul_smul]
        have hy : g.1 • y.1 = y.1 := y.2
        rw [hy]
        exact ih
      | pred n ih =>
        have hcomm : g ^ (-(n : ℤ) - 1) = g⁻¹ * g ^ (-(n : ℤ)) := by group
        change (g ^ (-(n : ℤ) - 1)).1 • y.1 = y.1
        rw [hcomm, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
        have ih' : (g ^ (-(n : ℤ))).1 • y.1 = y.1 := ih
        rw [ih']
        have hy : g.1 • y.1 = y.1 := y.2
        have hinv_y := congrArg (g.1⁻¹ • ·) hy
        rw [inv_smul_smul] at hinv_y
        exact hinv_y.symm
    have hkgk : (k⁻¹ * g * k).1 • y.1 = y.1 := hm ▸ hpow_fix m
    change g.1 • (k.1 • y.1) = k.1 • y.1
    have hk := congrArg (k.1 • ·) hkgk
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul] using hk
  let _ : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = 2 := by rw [← Nat.card_eq_fintype_card]; exact hfix2 g hg1
  let αF : G →* Perm F :=
    { toFun := fun k ↦
        { toFun := fun y ↦ ⟨k.1 • y.1, hG_pres k y⟩
          invFun := fun y ↦ ⟨k⁻¹.1 • y.1, hG_pres k⁻¹ y⟩
          left_inv := fun y ↦ Subtype.ext (inv_smul_smul k.1 y.1)
          right_inv := fun y ↦ Subtype.ext (smul_inv_smul k.1 y.1) }
      map_one' := by ext y; exact one_smul _ y.1
      map_mul' := fun k₁ k₂ ↦ by ext y; exact mul_smul k₁.1 k₂.1 y.1 }
  have hker_le : αF.ker ≤ MulAction.stabilizer G x₀ := fun k hk ↦
    congrArg Subtype.val (Equiv.congr_fun hk ⟨x₀, hx₀⟩)
  have hidx_ker : αF.ker.index ≤ 2 := by
    rw [Subgroup.index_ker]
    calc Nat.card αF.range ≤ Nat.card (Perm F) := Subgroup.card_le_card_group _
      _ = 2 := by rw [Nat.card_perm, Nat.card_eq_fintype_card, hF_card]; decide
  have hm := Subgroup.card_mul_index αF.ker
  have hcard_ker : Nat.card G ≤ 2 * Nat.card αF.ker := by
    have hmul : αF.ker.index * Nat.card αF.ker ≤ 2 * Nat.card αF.ker := by
      gcongr
    rwa [mul_comm αF.ker.index, hm] at hmul
  have hle_st := Subgroup.card_le_of_le hker_le
  have hstM := hmax_stab x₀
  omega

private lemma no_prime_normal_subgroup_of_max_stab {K : Type*} [Field K] [DecidableEq K]
    {G : Subgroup PSL(2, K)} [Finite G]
    (hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint K) g.1) = 2)
    {M : ℕ} (hmax_stab : ∀ x : OnePoint K, Nat.card (MulAction.stabilizer G x) ≤ M)
    (hM_lt : 2 * M < Nat.card G) {N : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hN_card : Nat.card N = p) (hN_norm : N.Normal) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic N := isCyclic_of_prime_card hN_card
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := N)
  have hz_ne1 : (z : G) ≠ 1 := by
    intro hz1
    have hsub : Subsingleton N := ⟨fun a b ↦ by
      obtain ⟨ka, rfl⟩ := hz a; obtain ⟨kb, rfl⟩ := hz b; apply Subtype.ext; simp [hz1]⟩
    have h1 : Nat.card N = 1 := Nat.card_unique
    have := hp.two_le; omega
  have hzp : Subgroup.zpowers (z : G) = N := by
    ext x; simp only [Subgroup.mem_zpowers_iff]; constructor
    · rintro ⟨k, rfl⟩; exact N.zpow_mem z.2 k
    · intro hx; obtain ⟨k, hk⟩ := hz ⟨x, hx⟩; exact ⟨k, congrArg Subtype.val hk⟩
  rw [← hzp] at hN_norm
  exact no_normal_zpowers_of_max_stab hfix2 hmax_stab hM_lt hz_ne1 hN_norm

private lemma card_sylow_ne_one {G : Type*} [Group G] {p : ℕ} (Q : Sylow p G)
    [Fintype Q] [DecidablePred fun x : Q ↦ (x : G) ≠ 1] {n : ℕ}
    (hQ : Nat.card Q.toSubgroup = n) :
    ((Finset.univ : Finset Q).filter fun x : Q ↦ (x : G) ≠ 1).card = n - 1 := by
  classical
  have hfil : ((Finset.univ : Finset Q).filter fun x : Q ↦ (x : G) ≠ 1) =
      Finset.univ.erase (1 : Q) := by
    ext x; rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨_, hx⟩ ↦ ⟨fun h1 ↦ hx (congrArg Subtype.val h1), Finset.mem_univ _⟩,
      fun ⟨hx1, _⟩ ↦ ⟨Finset.mem_univ _, fun h1 ↦ hx1 (Subtype.ext h1)⟩⟩
  rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_eq_nat_card]
  exact congrArg (· - 1) hQ

private lemma centralizer_card_le_four_of_orderOf_two {K : Type*} [Field K] [DecidableEq K]
    {G : Subgroup PSL(2, K)} [Finite G]
    (hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint K) g.1) = 2)
    {x : G} (hx2 : orderOf x = 2)
    (hst2 : ∀ p₀ ∈ MulAction.fixedBy (OnePoint K) x.1,
      Nat.card (MulAction.stabilizer G p₀) = 2) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ 4 := by
  classical
  have hx1 : x ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hx2; omega
  have hpos_f : 0 < Nat.card (MulAction.fixedBy (OnePoint K) x.1) := by rw [hfix2 x hx1]; omega
  obtain ⟨⟨p₀, hp₀⟩⟩ := (Nat.card_pos_iff.mp hpos_f).1
  let F := MulAction.fixedBy (OnePoint K) x.1
  let _ : Finite F := (Nat.card_pos_iff.mp hpos_f).2
  let _ : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = 2 := by rw [← Nat.card_eq_fintype_card]; exact hfix2 x hx1
  let C := Subgroup.centralizer ({x} : Set G)
  have hC_pres : ∀ (c : C) (y : F), c.1.1 • y.1 ∈ F := fun c y ↦ by
    have hcom : x * c.1 = c.1 * x := c.2 x rfl
    change x.1 • (c.1.1 • y.1) = c.1.1 • y.1
    have hy : x.1 • y.1 = y.1 := y.2
    rw [← mul_smul, ← Subgroup.coe_mul, hcom, Subgroup.coe_mul, mul_smul, hy]
  let β : C →* Equiv.Perm F :=
    { toFun := fun c ↦
        { toFun := fun y ↦ ⟨c.1.1 • y.1, hC_pres c y⟩
          invFun := fun y ↦ ⟨(c⁻¹).1.1 • y.1, hC_pres c⁻¹ y⟩
          left_inv := fun y ↦ Subtype.ext (inv_smul_smul c.1.1 y.1)
          right_inv := fun y ↦ Subtype.ext (smul_inv_smul c.1.1 y.1) }
      map_one' := by ext y; exact one_smul _ y.1
      map_mul' := fun c₁ c₂ ↦ by ext y; exact mul_smul c₁.1.1 c₂.1.1 y.1 }
  have hker_le : β.ker ≤ (MulAction.stabilizer G p₀).comap C.subtype := fun c hc ↦
    congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp hc) ⟨p₀, hp₀⟩)
  have hker_card : Nat.card β.ker ≤ 2 := by
    have hinj : Function.Injective (fun c : β.ker ↦
        (⟨c.1.1, hker_le c.2⟩ : MulAction.stabilizer G p₀)) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.stabilizer G p₀ ↦ z.1) h))
    exact (Nat.card_le_card_of_injective _ hinj).trans_eq (hst2 p₀ hp₀)
  have hm : Nat.card β.ker * β.ker.index = Nat.card C := Subgroup.card_mul_index β.ker
  rw [Subgroup.index_ker] at hm
  have hr_le : Nat.card β.range ≤ 2 := by
    calc Nat.card β.range ≤ Nat.card (Equiv.Perm F) := Subgroup.card_le_card_group _
      _ = 2 := by rw [Nat.card_perm, Nat.card_eq_fintype_card, hF_card]; decide
  have hmul_le : Nat.card β.ker * Nat.card β.range ≤ 2 * 2 := Nat.mul_le_mul hker_card hr_le
  exact hm.symm.trans_le hmul_le

private lemma mul_comm_of_sq_eq_one {H : Type*} [Group H] (hsq : ∀ a : H, a * a = 1) (a b : H) :
    a * b = b * a := by
  calc a * b = a * 1 * b := by rw [mul_one]
    _ = a * ((a * b) * (a * b)) * b := by rw [hsq (a * b)]
    _ = (a * a) * (b * a) * (b * b) := by simp only [mul_assoc]
    _ = b * a := by rw [hsq a, hsq b, one_mul, mul_one]

private lemma sylow2_card_five_of_dvd_15_and_5_dvd {n2 ord2 ord5 : ℕ}
    (hdvd : n2 ∣ 15) (h5d : 5 ∣ n2) (hord2 : 3 * n2 ≤ ord2) (hord5 : 24 ≤ ord5)
    (hsum : ord2 + ord5 < 60) : n2 = 5 := by
  have hle : n2 ≤ 15 := Nat.le_of_dvd (by decide) hdvd
  obtain ⟨k, hk⟩ := h5d
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
  · simp only [mul_zero] at hk; rw [hk] at hdvd; norm_num at hdvd
  · simpa using hk
  · rw [hk] at hdvd; norm_num at hdvd
  · have : 15 ≤ n2 := by nlinarith
    omega

private lemma alternating_five_of_sylow2_five {G : Type*} [Group G] [Fintype G]
    (hcardG : Nat.card G = 60)
    (hno_prime : ∀ {N : Subgroup G} {p : ℕ}, p.Prime → Nat.card N = p → N.Normal → False)
    (P₂ : Sylow 2 G) (hn2_eq5 : Nat.card (Sylow 2 G) = 5)
    (hord2_15 : 15 ≤ (Finset.univ.filter fun g : G ↦ orderOf g = 2).card) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype (Sylow 2 G) := Fintype.ofFinite _
  obtain ⟨eSyl2⟩ := Fintype.truncEquivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card, hn2_eq5] : Fintype.card (Sylow 2 G) = 5)
  let φ₀ : G →* Perm (Sylow 2 G) := MulAction.toPermHom G (Sylow 2 G)
  let φ : G →* Perm (Fin 5) := (Equiv.permCongrHom eSyl2).toMonoidHom.comp φ₀
  have hker_bot : φ.ker = ⊥ := by
    have hk_norm : ∀ k ∈ φ.ker, ∀ Q : Sylow 2 G, k ∈ Subgroup.normalizer (Q : Set G) := fun k hk Q ↦
      (Sylow.smul_eq_iff_mem_normalizer).mp <| Equiv.congr_fun
        ((Equiv.permCongrHom eSyl2).injective (hk.trans (map_one _).symm)) Q
    have hker_le_norm : φ.ker ≤ Subgroup.normalizer (P₂ : Set G) := fun k hk ↦ hk_norm k hk P₂
    have hcard_norm : Nat.card (Subgroup.normalizer (P₂ : Set G)) = 12 := by
      have hm := (Subgroup.normalizer (P₂ : Set G)).index_mul_card
      rw [← P₂.card_eq_index_normalizer, hn2_eq5, hcardG] at hm; omega
    have hker_dvd12 : Nat.card φ.ker ∣ 12 :=
      hcard_norm ▸ Subgroup.card_dvd_of_le hker_le_norm
    have hnot4 : Nat.card φ.ker ≠ 4 := fun h4 ↦ by
      have hIsP : IsPGroup 2 φ.ker :=
        IsPGroup.of_card (by rw [h4]; exact (show 4 = 2 ^ 2 by norm_num))
      let Qker : Sylow 2 G := hIsP.toSylow (by
        have hm := Subgroup.card_mul_index φ.ker; rw [h4, hcardG] at hm
        have hidx : φ.ker.index = 15 := by omega
        rw [hidx]; decide)
      have : Qker.Normal := φ.normal_ker
      have : Subsingleton (Sylow 2 G) := ⟨fun a b ↦
        (Qker.unique_of_normal this).uniq a |>.trans ((Qker.unique_of_normal this).uniq b).symm⟩
      have h1 : Nat.card (Sylow 2 G) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨Qker⟩⟩
      omega
    have hnot6 : Nat.card φ.ker ≠ 6 := fun h6 ↦ by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨S₃⟩ := Sylow.nonempty (p := 3) (G := φ.ker)
      have hS₃_card : Nat.card S₃ = 3 :=
        S₃.card_eq_of_dvd_of_not_sq_dvd (by rw [h6]; decide) (by rw [h6]; decide)
      have hS₃_idx : S₃.toSubgroup.index = 2 := by
        have hm := Subgroup.card_mul_index S₃.toSubgroup; rw [hS₃_card, h6] at hm; omega
      have : S₃.toSubgroup.Characteristic :=
        S₃.characteristic_of_normal (Subgroup.normal_of_index_eq_two hS₃_idx)
      have : φ.ker.Normal := φ.normal_ker
      have : (S₃.toSubgroup.map φ.ker.subtype).Normal := inferInstance
      exact hno_prime Nat.prime_three ((Nat.card_congr
        (S₃.toSubgroup.equivMapOfInjective _ φ.ker.subtype_injective).toEquiv).symm.trans hS₃_card)
        this
    have hnot12 : Nat.card φ.ker ≠ 12 := fun h12 ↦ by
      have hker_eq : φ.ker = Subgroup.normalizer (P₂ : Set G) :=
        Subgroup.eq_of_le_of_card_ge hker_le_norm (by rw [h12, hcard_norm])
      have hall_le : ∀ Q : Sylow 2 G, Q.toSubgroup ≤ φ.ker := fun Q ↦ by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P₂ Q
        rintro _ ⟨x, hx, rfl⟩
        exact φ.normal_ker.conj_mem x ((hker_eq ▸ Subgroup.le_normalizer) hx) g
      have hle_ker := Finset.card_le_card (s := Finset.univ.filter fun g : G ↦ orderOf g = 2)
        (t := Finset.univ.filter fun g : G ↦ g ∈ φ.ker) fun g hg ↦ by
          rw [Finset.mem_filter] at hg ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (p := 2) (G := Subgroup.zpowers g) (by
            rw [Nat.card_zpowers, hg.2, pow_one])).exists_le_sylow
          exact hall_le Q (hQ (Subgroup.mem_zpowers g))
      have hker_fin : (Finset.univ.filter fun g : G ↦ g ∈ φ.ker).card = Nat.card φ.ker := by
        rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
      omega
    have hle12 : Nat.card φ.ker ≤ 12 := Nat.le_of_dvd (by decide) hker_dvd12
    have hpos : 0 < Nat.card φ.ker := Nat.card_pos
    have h5 : Nat.card φ.ker ≠ 5 := fun h5 ↦ by
      rw [h5] at hker_dvd12; revert hker_dvd12; decide
    have h7 : Nat.card φ.ker < 7 ∨ Nat.card φ.ker = 12 := by
      obtain ⟨m, hm⟩ := hker_dvd12
      rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
      · simp at hm
      · right; omega
      · left; nlinarith
    rcases (show Nat.card φ.ker = 1 ∨ Nat.card φ.ker = 2 ∨ Nat.card φ.ker = 3 ∨
        Nat.card φ.ker = 4 ∨ Nat.card φ.ker = 6 ∨ Nat.card φ.ker = 12 by omega) with
      h1 | h2 | h3 | h4 | h6 | h12
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exact absurd h2 (fun h ↦ hno_prime Nat.prime_two h φ.normal_ker)
    · exact absurd h3 (fun h ↦ hno_prime Nat.prime_three h φ.normal_ker)
    · exact absurd h4 hnot4
    · exact absurd h6 hnot6
    · exact absurd h12 hnot12
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun g hg ↦
    Subgroup.mem_bot.mp (hker_bot ▸ hg)
  let eG : G ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have hrange_idx : φ.range.index = 2 := by
    have hm := Subgroup.card_mul_index φ.range
    rw [(Nat.card_congr eG.toEquiv).symm.trans hcardG, Nat.card_perm, Nat.card_fin] at hm
    simp only [Nat.factorial] at hm; omega
  exact ⟨eG.trans (MulEquiv.subgroupCongr (Perm.eq_alternatingGroup_of_index_eq_two hrange_idx))⟩

private lemma not_five_dvd_normalizer_of_card_four {G : Type*} [Group G] [Finite G]
    (hord_mem : ∀ g : G, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    {Q : Subgroup G} (hQ_card : Nat.card Q = 4)
    (hord_in : ∀ {x : G}, x ∈ Q → x ≠ 1 → orderOf x = 2) :
    ¬ 5 ∣ Nat.card (Subgroup.normalizer (Q : Set G)) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro h5d
  obtain ⟨g, hg5⟩ := exists_prime_orderOf_dvd_card' 5 h5d
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ_card]; omega)
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by rw [hQ_card]; omega)
  obtain ⟨⟨x, hxQ⟩, hx1⟩ := exists_ne (1 : Q)
  let cyc := Subgroup.zpowers g
  have hcyc_card : Nat.card cyc = 5 := by rw [Nat.card_zpowers, hg5]
  let S₃ := {y : Q // y ≠ 1}
  have hS₃_card : Nat.card S₃ = 3 := by
    let _ : Fintype Q := Fintype.ofFinite Q
    let _ : Fintype S₃ := Fintype.ofFinite S₃
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_eq_nat_card, hQ_card]
    rfl
  let _ : MulAction cyc S₃ :=
    { smul := fun k y ↦ ⟨⟨k.1.1 * y.1.1 * k.1.1⁻¹,
          (Subgroup.mem_normalizer_iff.mp k.1.2 y.1.1).mp y.1.2⟩, fun h1 ↦ y.2 (Subtype.ext <| by
            have heq : k.1.1 * y.1.1 * k.1.1⁻¹ = 1 := congrArg Subtype.val h1
            calc y.1.1 = k.1.1⁻¹ * (k.1.1 * y.1.1 * k.1.1⁻¹) * k.1.1 := by group
              _ = 1 := by rw [heq]; group)⟩
      one_smul := fun y ↦ Subtype.ext (Subtype.ext (by
        change (1 : G) * y.1.1 * (1 : G)⁻¹ = y.1.1; group))
      mul_smul := fun k₁ k₂ y ↦ Subtype.ext (Subtype.ext (by
        change (k₁.1.1 * k₂.1.1) * y.1.1 * (k₁.1.1 * k₂.1.1)⁻¹ =
          k₁.1.1 * (k₂.1.1 * y.1.1 * k₂.1.1⁻¹) * k₁.1.1⁻¹; group)) }
  let x₀ : S₃ := ⟨⟨x, hxQ⟩, hx1⟩
  let _ : Fintype cyc := Fintype.ofFinite cyc
  let _ : Fintype (MulAction.orbit cyc x₀) := Fintype.ofFinite _
  have horb_dvd5 : Nat.card (MulAction.orbit cyc x₀) ∣ 5 :=
    ⟨Fintype.card (MulAction.stabilizer cyc x₀), by
      rw [Nat.card_eq_fintype_card, MulAction.card_orbit_mul_card_stabilizer_eq_card_group,
        ← Nat.card_eq_fintype_card, hcyc_card]⟩
  have horb_le3 : Nat.card (MulAction.orbit cyc x₀) ≤ 3 :=
    hS₃_card ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have horb1 : Nat.card (MulAction.orbit cyc x₀) = 1 :=
    (Nat.dvd_prime Nat.prime_five).mp horb_dvd5 |>.resolve_right (by omega)
  have : Subsingleton (MulAction.orbit cyc x₀) := (Nat.card_eq_one_iff_unique.mp horb1).1
  let genCyc : cyc := ⟨g, Subgroup.mem_zpowers g⟩
  have hfix : genCyc • x₀ = x₀ := congrArg Subtype.val (Subsingleton.elim
    (⟨genCyc • x₀, MulAction.mem_orbit _ genCyc⟩ : MulAction.orbit cyc x₀)
    (⟨x₀, MulAction.mem_orbit_self _⟩ : MulAction.orbit cyc x₀))
  have hcg : (g : G) * x * (g : G)⁻¹ = x := congrArg (fun y : S₃ ↦ y.1.1) hfix
  have hcomm_gx : (g : G) * x = x * g := by
    calc (g : G) * x = ((g : G) * x * (g : G)⁻¹) * (g : G) := by group
      _ = x * (g : G) := by rw [hcg]
  have hord_prod : orderOf ((g : G) * x) = 10 := by
    have hg' : orderOf (g : G) = 5 := (Subgroup.orderOf_coe g).trans hg5
    have hx' : orderOf x = 2 := hord_in hxQ (fun h ↦ hx1 (Subtype.ext h))
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hcomm_gx (by rw [hg', hx']; decide),
      hg', hx']
  rcases hord_mem ((g : G) * x) with h | h | h | h <;> omega

private lemma sylow_two_disjoint_of_ord_in {G : Type*} [Group G] [Finite G]
    (hP2 : ∀ Q : Sylow 2 G, Nat.card Q.toSubgroup = 4)
    (hord : ∀ {Q : Sylow 2 G} {x : G}, x ∈ Q → x ≠ 1 → orderOf x = 2)
    (hcent : ∀ x : G, orderOf x = 2 → Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ 4)
    {Q₁ Q₂ : Sylow 2 G} (hne : Q₁ ≠ Q₂) : Q₁.toSubgroup ⊓ Q₂.toSubgroup = ⊥ := by
  classical
  by_contra hnbot
  obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hnbot
  have hx2 : orderOf x = 2 := hord hx.1 (fun h ↦ hx1 (Subtype.ext h))
  have hsq : ∀ Q : Sylow 2 G, ∀ a : Q.toSubgroup, a * a = 1 := fun Q ⟨a, ha⟩ ↦ Subtype.ext <| by
    by_cases ha1 : a = 1
    · subst ha1; simp
    · change a * a = 1; rw [← sq, ← hord ha ha1, pow_orderOf_eq_one]
  have hQ_le : ∀ Q : Sylow 2 G, x ∈ Q → Q.toSubgroup ≤ Subgroup.centralizer ({x} : Set G) :=
    fun Q hxQ y hy ↦ Subgroup.mem_centralizer_singleton_iff.mpr <|
      (congrArg Subtype.val (mul_comm_of_sq_eq_one (hsq Q) ⟨x, hxQ⟩ ⟨y, hy⟩)).symm
  have hle4 := hcent x hx2
  have heq1 : Q₁.toSubgroup = Subgroup.centralizer ({x} : Set G) :=
    Subgroup.eq_of_le_of_card_ge (hQ_le Q₁ hx.1) (by rw [hP2 Q₁]; omega)
  have heq2 : Q₂.toSubgroup = Subgroup.centralizer ({x} : Set G) :=
    Subgroup.eq_of_le_of_card_ge (hQ_le Q₂ hx.2) (by rw [hP2 Q₂]; omega)
  exact hne (Sylow.ext (heq1.trans heq2.symm))

/-- **Klein–Faber–Beauville classification for $\mathrm{PSL}_2(K)$**: over an algebraically closed
field $K$, every finite subgroup $G \le \mathrm{PSL}_2(K)$ whose order is coprime to
$\mathrm{char}(K)$ (`ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G`) is cyclic, dihedral of order
$2n$ ($2 \le n$), or isomorphic to $A_4$, $S_4$, or $A_5$. -/
theorem coprime_finite_subgroup_classification {K : Type*} [Field K] [IsAlgClosed K]
    (G : Subgroup PSL(2, K)) [Finite G]
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G) :
    IsCyclic G ∨
      (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃* DihedralGroup n)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (G ≃* Perm (Fin 4)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  by_cases hG2 : Fintype.card G ≤ 2
  · left
    rcases (show Fintype.card G = 1 ∨ Fintype.card G = 2 by
        have := Fintype.card_pos (α := G); omega) with h1 | h2
    · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp h1.le
      infer_instance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_prime_card (p := 2) (by rw [Nat.card_eq_fintype_card]; exact h2)
  push Not at hG2
  have hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint K) g.1) = 2 :=
    fun _ hg ↦ natCard_fixedBy_eq_two_of_mem_coprime_subgroup hcop hg
  let S_set : Set (OnePoint K) := {x | ∃ g : G, g ≠ 1 ∧ g.1 • x = x}
  have hS_fin : S_set.Finite := by
    have hcov : S_set ⊆ ⋃ g : {g : G // g ≠ 1}, MulAction.fixedBy (OnePoint K) g.1.1 := by
      rintro x ⟨g, hg1, hgx⟩
      exact Set.mem_iUnion.mpr ⟨⟨g, hg1⟩, hgx⟩
    refine Set.Finite.subset (Set.finite_iUnion fun g ↦ ?_) hcov
    exact Nat.finite_of_card_ne_zero (by rw [hfix2 g.1 g.2]; omega)
  let S := S_set
  have : Finite S := hS_fin.to_subtype
  let _ : MulAction G S :=
    { smul := fun g x ↦ ⟨g.1 • x.1, by
        obtain ⟨h, hh1, hhx⟩ := x.2
        refine ⟨g * h * g⁻¹, fun hc ↦ hh1 ?_, ?_⟩
        · calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
            _ = 1 := by rw [hc]; group
        · change (g.1 * h.1 * g.1⁻¹) • (g.1 • x.1) = g.1 • x.1
          rw [mul_smul, mul_smul, inv_smul_smul, hhx]⟩
      one_smul := fun x ↦ Subtype.ext (one_smul _ x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁.1 g₂.1 x.1) }
  have hS_fix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2 := by
    intro g hg1
    let f : MulAction.fixedBy S g ≃ MulAction.fixedBy (OnePoint K) g.1 :=
      { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, ⟨g, hg1, y.2⟩⟩, Subtype.ext y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr f, hfix2 g hg1]
  have hS_stab_eq : ∀ x : S, MulAction.stabilizer G x = MulAction.stabilizer G x.1 := by
    intro x; ext g; exact Subtype.ext_iff
  have hS_act : ∀ x : S, ∃ g : G, g ≠ 1 ∧ g • x = x := by
    intro x; obtain ⟨g, hg1, hgx⟩ := x.2; exact ⟨g, hg1, Subtype.ext hgx⟩
  let Ω := Quotient (MulAction.orbitRel G S)
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hform := Matrix.SpecialLinearGroup.burnside_generalized_orbit_formula
    (G := G) (X := S) ∅ (by simp) (by simp) (fun g hg _ ↦ hS_fix2 g hg)
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hform
  have hstab_ge2 : ∀ ω : Ω, 2 ≤ Nat.card (MulAction.stabilizer G ω.out) := by
    intro ω; obtain ⟨g, hg1, hgx⟩ := hS_act ω.out
    have : Nontrivial (MulAction.stabilizer G ω.out) :=
      ⟨⟨1, one_mem _⟩, ⟨g, hgx⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hstab_le_G : ∀ ω : Ω, Nat.card (MulAction.stabilizer G ω.out) ≤ Fintype.card G := by
    intro ω; rw [← Nat.card_eq_fintype_card (α := G)]
    exact Subgroup.card_le_card_group _
  have hΩ_le3 : Fintype.card Ω ≤ 3 := by
    have hsum_ge : (Fintype.card Ω : ℚ) / 2 ≤
        ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
      calc (Fintype.card Ω : ℚ) / 2 = ∑ _ω : Ω, (1 / 2 : ℚ) := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ by
            have h2 : (2 : ℚ) ≤ Nat.card (MulAction.stabilizer G ω.out) := by
              exact_mod_cast hstab_ge2 ω
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]
    have hpos : (0 : ℚ) < 2 / (Fintype.card G : ℚ) := by
      have := Fintype.card_pos (α := G); positivity
    have : Fintype.card Ω < 4 := by exact_mod_cast (show (Fintype.card Ω : ℚ) < 4 by linarith)
    omega
  have hΩ_ge2 : 2 ≤ Fintype.card Ω := by
    have hsum_le : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) <
        (Fintype.card Ω : ℚ) ∨ Fintype.card Ω = 0 := by
      by_cases h0 : Fintype.card Ω = 0
      · exact Or.inr h0
      · left
        have : Nonempty Ω := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
        calc _ < ∑ _ω : Ω, (1 : ℚ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              fun ω _ ↦ by
                have : (0 : ℚ) < 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ) := by
                  have := hstab_ge2 ω; positivity
                linarith
          _ = (Fintype.card Ω : ℚ) := by simp
    have h2div : (2 : ℚ) / (Fintype.card G : ℚ) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hG2)
    rcases hsum_le with hlt | h0
    · have : 1 < Fintype.card Ω := by exact_mod_cast (show (1 : ℚ) < Fintype.card Ω by linarith)
      omega
    · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h0
      have h0sum : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ IsEmpty.elim ‹IsEmpty Ω› ω
      rw [h0sum] at hform; linarith
  rcases (show Fintype.card Ω = 2 ∨ Fintype.card Ω = 3 by omega) with h2 | h3
  · left
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h2
    let x₀ := (e.symm 0).out
    let x₁ := (e.symm 1).out
    have hsum2 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) =
        (1 - 1 / (Nat.card (MulAction.stabilizer G x₀) : ℚ)) +
          (1 - 1 / (Nat.card (MulAction.stabilizer G x₁) : ℚ)) := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    rw [hsum2] at hform
    have hle0 : (1 : ℚ) / Fintype.card G ≤ 1 / Nat.card (MulAction.stabilizer G x₀) :=
      one_div_le_one_div_of_le (by have := hstab_ge2 (e.symm 0); positivity)
        (by exact_mod_cast hstab_le_G (e.symm 0))
    have hle1 : (1 : ℚ) / Fintype.card G ≤ 1 / Nat.card (MulAction.stabilizer G x₁) :=
      one_div_le_one_div_of_le (by have := hstab_ge2 (e.symm 1); positivity)
        (by exact_mod_cast hstab_le_G (e.symm 1))
    have heq0 : (1 : ℚ) / Nat.card (MulAction.stabilizer G x₀) = 1 / Fintype.card G := by
      linarith [show (2 : ℚ) / Fintype.card G = 1 / Fintype.card G + 1 / Fintype.card G by ring]
    have hcard_eq : Nat.card (MulAction.stabilizer G x₀) = Nat.card G := by
      rw [Nat.card_eq_fintype_card (α := G)]
      have hne1 : (Nat.card (MulAction.stabilizer G x₀) : ℚ) ≠ 0 := by
        have := hstab_ge2 (e.symm 0); positivity
      have hne2 : (Fintype.card G : ℚ) ≠ 0 := by have := Fintype.card_pos (α := G); positivity
      exact_mod_cast (by field_simp [hne1, hne2] at heq0; linarith :
        (Nat.card (MulAction.stabilizer G x₀) : ℚ) = Fintype.card G)
    have htop : MulAction.stabilizer G x₀.1 = ⊤ := by
      rw [← hS_stab_eq x₀]
      exact Subgroup.eq_top_of_card_eq _ hcard_eq
    have : IsCyclic (MulAction.stabilizer G x₀.1) := isCyclic_stabilizer_of_fixedBy_two hfix2 x₀.1
    have htop_eq : MulAction.stabilizer G x₀.1 ≃* G :=
      (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact isCyclic_of_surjective htop_eq.toMonoidHom htop_eq.surjective
  · obtain ⟨e₀⟩ := Fintype.truncEquivFinOfCardEq h3
    let sz : Fin 3 → ℕ := fun i ↦ Nat.card (MulAction.stabilizer G (e₀.symm i).out)
    obtain ⟨σ, hle01, hle12⟩ : ∃ σ : Perm (Fin 3), sz (σ 0) ≤ sz (σ 1) ∧ sz (σ 1) ≤ sz (σ 2) := by
      rcases le_total (sz 0) (sz 1) with h01 | h10
      · rcases le_total (sz 1) (sz 2) with h12 | h21
        · exact ⟨1, h01, h12⟩
        · rcases le_total (sz 0) (sz 2) with h02 | h20
          · exact ⟨swap 1 2, by simpa [Equiv.swap_apply_of_ne_of_ne] using h02, by simpa using h21⟩
          · exact ⟨[0, 2, 1].formPerm, by simpa using h20, by simpa using h01⟩
      · rcases le_total (sz 0) (sz 2) with h02 | h20
        · exact ⟨swap 0 1, by simpa using h10, by simpa [Equiv.swap_apply_of_ne_of_ne] using h02⟩
        · rcases le_total (sz 1) (sz 2) with h12 | h21
          · exact ⟨[0, 1, 2].formPerm, by simpa using h12, by simpa using h20⟩
          · exact ⟨swap 0 2, by simpa [Equiv.swap_apply_of_ne_of_ne] using h21,
              by simpa [Equiv.swap_apply_of_ne_of_ne] using h10⟩
    let e := e₀.trans σ.symm
    let ω₀ := e.symm 0
    let ω₁ := e.symm 1
    let ω₂ := e.symm 2
    have hsz0 : Nat.card (MulAction.stabilizer G ω₀.out) = sz (σ 0) := by simp [ω₀, e, sz]
    have hsz1 : Nat.card (MulAction.stabilizer G ω₁.out) = sz (σ 1) := by simp [ω₁, e, sz]
    have hsz2 : Nat.card (MulAction.stabilizer G ω₂.out) = sz (σ 2) := by simp [ω₂, e, sz]
    have hsum3 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) =
        3 - (1 / (sz (σ 0) : ℚ) + 1 / (sz (σ 1) : ℚ) + 1 / (sz (σ 2) : ℚ)) := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three, hsz0, hsz1, hsz2]; ring
    rw [hsum3] at hform
    have hrecip : (1 : ℚ) / sz (σ 0) + 1 / sz (σ 1) + 1 / sz (σ 2) = 1 + 2 / Fintype.card G := by
      linarith
    have h2_0 : 2 ≤ sz (σ 0) := hsz0 ▸ hstab_ge2 ω₀
    have horb_eq : ∀ x : S, Nat.card (MulAction.orbit G x.1) *
        Nat.card (MulAction.stabilizer G x) = Fintype.card G := by
      intro x
      rw [hS_stab_eq x, Nat.card_eq_fintype_card (α := MulAction.stabilizer G x.1)]
      have : Finite (MulAction.orbit G x.1) := Set.finite_range (fun g : G ↦ g • x.1)
      let _ : Fintype (MulAction.orbit G x.1) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card (α := MulAction.orbit G x.1)]
      exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x.1
    have hstab_in : ∀ x : OnePoint K, Nat.card (MulAction.stabilizer G x) = 1 ∨
        Nat.card (MulAction.stabilizer G x) = sz (σ 0) ∨
        Nat.card (MulAction.stabilizer G x) = sz (σ 1) ∨
        Nat.card (MulAction.stabilizer G x) = sz (σ 2) := by
      intro x
      by_cases hx : ∃ g : G, g ≠ 1 ∧ g.1 • x = x
      · let xs : S := ⟨x, hx⟩
        rw [← hS_stab_eq xs]
        let ωx : Ω := Quotient.mk'' xs
        obtain ⟨k, hk⟩ := Quotient.exact' (Quotient.out_eq' ωx)
        rw [Nat.card_congr (MulAction.stabilizerEquivStabilizer (G := G) hk.symm).toEquiv]
        match hex : e ωx with
        | 0 => right; left; rw [show ωx = ω₀ from e.injective (by simp [ω₀, hex]), hsz0]
        | 1 => right; right; left; rw [show ωx = ω₁ from e.injective (by simp [ω₁, hex]), hsz1]
        | 2 => right; right; right; rw [show ωx = ω₂ from e.injective (by simp [ω₂, hex]), hsz2]
      · push Not at hx
        have hbot : MulAction.stabilizer G x = ⊥ := by
          ext g; rw [Subgroup.mem_bot]
          exact ⟨fun hg ↦ by by_contra hg1; exact hx g hg1 hg, fun h ↦ h ▸ one_smul _ x⟩
        left; rw [hbot, Subgroup.card_bot]
    rcases recip_triple_classification h2_0 hle01 hle12 Fintype.card_pos hrecip with
      ⟨hn1, hn2, hNdih⟩ | ⟨hn1, hn2, hn3, hN12⟩ | ⟨hn1, hn2, hn3, hN24⟩ | ⟨hn1, hn2, hn3, hN60⟩
    · right; left
      let C := MulAction.stabilizer G ω₂.out.1
      have hC_card : Nat.card C = sz (σ 2) := by
        change Nat.card (MulAction.stabilizer G ω₂.out.1) = _
        rw [← hS_stab_eq ω₂.out]; exact hsz2
      have : IsCyclic C := isCyclic_stabilizer_of_fixedBy_two hfix2 ω₂.out.1
      have hC_idx : C.index = 2 := by
        have hm := Subgroup.card_mul_index C
        rw [Nat.card_eq_fintype_card (α := G), hNdih, hC_card] at hm
        have hpos : 0 < sz (σ 2) := by omega
        nlinarith
      have hinv : ∀ g : G, g ∉ C → g * g = 1 := by
        intro g hg_notC
        by_cases hg1 : g = 1
        · subst hg1; simp
        have hpos_fix : 0 < Nat.card (MulAction.fixedBy S g) := by rw [hS_fix2 g hg1]; omega
        have : Nonempty (MulAction.fixedBy S g) := (Nat.card_pos_iff.mp hpos_fix).1
        obtain ⟨⟨y, hy_fix⟩⟩ := ‹Nonempty (MulAction.fixedBy S g)›
        let ωy : Ω := Quotient.mk'' y
        have hstab_y_card : Nat.card (MulAction.stabilizer G y) =
            Nat.card (MulAction.stabilizer G ωy.out) := by
          obtain ⟨k, hk⟩ := Quotient.exact' (Quotient.out_eq' ωy)
          exact Nat.card_congr (MulAction.stabilizerEquivStabilizer (G := G) hk.symm).toEquiv
        have hωy_ne2 : ωy ≠ ω₂ := by
          intro h_eq
          have hrel : (Quotient.mk'' y : Ω) = (Quotient.mk'' ω₂.out : Ω) := by
            simpa [ωy] using h_eq.trans (Quotient.out_eq' ω₂).symm
          obtain ⟨k, hk⟩ := Quotient.exact' hrel
          have hC_norm : C.Normal := Subgroup.normal_of_index_eq_two hC_idx
          have hyC : g ∈ MulAction.stabilizer G y.1 := by rw [← hS_stab_eq y]; exact hy_fix
          have hk_val : k • ω₂.out.1 = y.1 := congrArg Subtype.val hk
          have hg_in_C : k⁻¹ * g * k ∈ C := by
            change (k⁻¹ * g * k).1 • ω₂.out.1 = ω₂.out.1
            rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul,
              show k.1 • ω₂.out.1 = y.1 from hk_val]
            have hgy : g.1 • y.1 = y.1 := hyC
            rw [hgy, ← hk_val]
            exact inv_smul_smul k.1 ω₂.out.1
          have hgC : g ∈ C := by
            have := hC_norm.conj_mem _ hg_in_C k
            simpa [mul_assoc] using this
          exact hg_notC hgC
        have hstab2 : Nat.card (MulAction.stabilizer G y) = 2 := by
          rw [hstab_y_card]
          have hne2 : e ωy ≠ 2 := fun h2e ↦ hωy_ne2 (e.injective (by simp [ω₂, h2e]))
          match hew : e ωy with
          | 0 => rw [show ωy = ω₀ from e.injective (by simp [ω₀, hew]), hsz0, hn1]
          | 1 => rw [show ωy = ω₁ from e.injective (by simp [ω₁, hew]), hsz1, hn2]
          | 2 => exact False.elim (hne2 hew)
        have hpow := pow_card_eq_one' (x := (⟨g, hy_fix⟩ : MulAction.stabilizer G y))
        rw [hstab2, sq] at hpow
        exact congrArg Subtype.val hpow
      have hdih : Nonempty (G ≃* DihedralGroup (Nat.card C)) :=
        dihedral_of_index_two_cyclic (C := C) hC_idx hinv
      exact ⟨sz (σ 2), h2_0.trans (hle01.trans hle12), hC_card ▸ hdih⟩
    · right; right; left
      have horb4 : Nat.card (MulAction.orbit G ω₁.out.1) = 4 := by
        have hm := horb_eq ω₁.out; rw [hsz1, hn2, hN12] at hm; omega
      obtain ⟨H, _, ⟨eGH⟩⟩ := embed_perm_of_orbit_card hfix2 (by decide) horb4
      have hH_card : Nat.card H = 12 := by
        rw [← Nat.card_congr eGH.toEquiv, Nat.card_eq_fintype_card, hN12]
      have hH_idx : H.index = 2 := by
        have hm := Subgroup.card_mul_index H
        rw [hH_card, Nat.card_perm, Nat.card_fin] at hm; simp only [Nat.factorial] at hm; omega
      exact ⟨eGH.trans (MulEquiv.subgroupCongr (Perm.eq_alternatingGroup_of_index_eq_two hH_idx))⟩
    · right; right; right; left
      have hcardG : Nat.card G = 24 := by rw [Nat.card_eq_fintype_card]; exact hN24
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨P₃⟩ := Sylow.nonempty (p := 3) (G := G)
      have hP₃_card : Nat.card P₃ = 3 :=
        P₃.card_eq_of_dvd_of_not_sq_dvd (by rw [hcardG]; decide) (by rw [hcardG]; decide)
      have hP₃_idx : P₃.toSubgroup.index = 8 := by
        have hm := Subgroup.card_mul_index P₃.toSubgroup; rw [hP₃_card, hcardG] at hm; omega
      have hn3_dvd : Nat.card (Sylow 3 G) ∣ 8 := hP₃_idx ▸ P₃.card_dvd_index
      have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
      have hmax_stab : ∀ x : OnePoint K, Nat.card (MulAction.stabilizer G x) ≤ 4 := fun x ↦ by
        rcases hstab_in x with h | h | h | h <;> rw [h] <;> omega
      have hno_prime : ∀ {N : Subgroup G} {p : ℕ}, p.Prime → Nat.card N = p → N.Normal → False :=
        fun hp hNc hNn ↦
          no_prime_normal_subgroup_of_max_stab hfix2 hmax_stab (by rw [hcardG]; decide) hp hNc hNn
      have hn3_eq4 : Nat.card (Sylow 3 G) = 4 := by
        have hle8 := Nat.le_of_dvd (by decide) hn3_dvd
        have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
        rw [Nat.ModEq] at hn3_mod
        rcases (show Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨
            Nat.card (Sylow 3 G) = 7 by omega) with h1 | h4 | h7
        · exfalso
          have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h1).1
          exact hno_prime Nat.prime_three hP₃_card P₃.normal_of_subsingleton
        · exact h4
        · exfalso; rw [h7] at hn3_dvd; revert hn3_dvd; decide
      let _ : Fintype (Sylow 3 G) := Fintype.ofFinite _
      have hf4 : Fintype.card (Sylow 3 G) = Fintype.card (Fin 4) := by
        rw [← Nat.card_eq_fintype_card, hn3_eq4, Fintype.card_fin]
      let eSyl : Sylow 3 G ≃ Fin 4 := Fintype.equivOfCardEq hf4
      let φ₀ : G →* Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
      let φ : G →* Perm (Fin 4) := (Equiv.permCongrHom eSyl).toMonoidHom.comp φ₀
      have h4_dvd_range : 4 ∣ Nat.card φ.range := by
        have htr_range : MulAction.IsPretransitive φ.range (Fin 4) := by
          rw [MulAction.isPretransitive_iff_orbit_eq_univ (eSyl P₃)]
          apply Set.eq_univ_of_forall; intro i
          obtain ⟨Q, rfl⟩ := eSyl.surjective i
          obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P₃ Q
          refine ⟨⟨φ g, ⟨g, rfl⟩⟩, ?_⟩
          change (eSyl.permCongr (φ₀ g)) (eSyl P₃) = eSyl (g • P₃)
          simp [φ₀]
        exact (TauCeti.card_dvd_natCard_and_natCard_dvd_factorial_of_isPretransitive φ.range).1
      have hker_dvd6 : Nat.card φ.ker ∣ 6 := by
        have hm := Subgroup.card_mul_index φ.ker
        rw [Subgroup.index_ker, hcardG] at hm
        obtain ⟨k, hk⟩ := h4_dvd_range
        change Nat.card φ.ker * Nat.card φ.range = 24 at hm
        rw [hk] at hm
        have hk4 : 4 * (Nat.card φ.ker * k) = 4 * 6 := by linarith
        exact ⟨k, (mul_left_cancel₀ (by decide) hk4).symm⟩
      have hker_eq_bot : φ.ker = ⊥ := by
        have hle6 : Nat.card φ.ker ≤ 6 := Nat.le_of_dvd (by decide) hker_dvd6
        have hpos_ker : 0 < Nat.card φ.ker := Nat.card_pos
        have hnot3 : ¬ 3 ∣ Nat.card φ.ker := by
          intro h3d
          obtain ⟨g, hg3⟩ := exists_prime_orderOf_dvd_card' 3 h3d
          have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
          let Z : Subgroup φ.ker := Subgroup.zpowers g
          have hZ_card : Nat.card Z = 3 := by rw [Nat.card_zpowers, hg3]
          have h1_syl : Nat.card (Sylow 3 φ.ker) = 1 := by
            obtain ⟨S₀⟩ := Sylow.nonempty (p := 3) (G := φ.ker)
            have hS₀_card : Nat.card S₀ = 3 :=
              S₀.card_eq_of_dvd_of_not_sq_dvd h3d (fun h9 ↦ by
                have := Nat.le_of_dvd Nat.card_pos h9; omega)
            have hidx_pos : 0 < S₀.toSubgroup.index := by
              have hm := Subgroup.card_mul_index S₀.toSubgroup; rw [hS₀_card] at hm; omega
            have hidxS : S₀.toSubgroup.index ≤ 2 := by
              have hm := Subgroup.card_mul_index S₀.toSubgroup; rw [hS₀_card] at hm
              have h3le : 3 * S₀.toSubgroup.index ≤ 6 := hm.symm ▸ hle6
              omega
            have hle2 := le_trans (Nat.le_of_dvd hidx_pos S₀.card_dvd_index) hidxS
            have hmod := card_sylow_modEq_one 3 φ.ker
            have hpos : 0 < Nat.card (Sylow 3 φ.ker) := Nat.card_pos
            rw [Nat.ModEq] at hmod
            rcases (show Nat.card (Sylow 3 φ.ker) = 1 ∨ Nat.card (Sylow 3 φ.ker) = 2 by
                omega) with h1 | h2
            · exact h1
            · rw [h2] at hmod; simp at hmod
          have : Subsingleton (Sylow 3 φ.ker) := (Nat.card_eq_one_iff_unique.mp h1_syl).1
          let Zsyl : Sylow 3 φ.ker :=
            (IsPGroup.of_card (by rw [hZ_card]; exact (pow_one 3).symm)).toSylow (by
              intro h3d'
              have hm := Subgroup.card_mul_index Z; rw [hZ_card] at hm
              obtain ⟨m, hm'⟩ := h3d'
              have hle' : 3 * (3 * m) ≤ 6 := by rw [← hm', hm]; exact hle6
              have hm0 : m = 0 := by omega
              rw [hm0, mul_zero] at hm'; rw [hm', mul_zero] at hm; omega)
          have hZ_char : Z.Characteristic :=
            Zsyl.characteristic_of_normal Zsyl.normal_of_subsingleton
          have : φ.ker.Normal := φ.normal_ker
          let Qmap : Subgroup G := Z.map φ.ker.subtype
          have : Qmap.Normal := inferInstance
          have hQm_card : Nat.card Qmap = 3 := by
            have he := (Z.equivMapOfInjective _ φ.ker.subtype_injective).toEquiv
            exact (Nat.card_congr he).symm.trans hZ_card
          exact hno_prime Nat.prime_three hQm_card this
        rcases (show Nat.card φ.ker = 1 ∨ Nat.card φ.ker = 2 ∨ Nat.card φ.ker = 3 ∨
            Nat.card φ.ker = 4 ∨ Nat.card φ.ker = 5 ∨ Nat.card φ.ker = 6 by omega) with
          h1 | h2 | h3 | h4 | h5 | h6
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · exact absurd h2 (fun h ↦ hno_prime Nat.prime_two h φ.normal_ker)
        · exact absurd (h3 ▸ dvd_rfl) hnot3
        · exfalso; rw [h4] at hker_dvd6; revert hker_dvd6; decide
        · exfalso; rw [h5] at hker_dvd6; revert hker_dvd6; decide
        · exact absurd (h6 ▸ by decide) hnot3
      have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun g hg ↦
        Subgroup.mem_bot.mp (hker_eq_bot ▸ hg)
      have hφ_bij : Function.Bijective φ := by
        let _ : Fintype G := Fintype.ofFinite G
        exact (Fintype.bijective_iff_injective_and_card φ).mpr
          ⟨hφ_inj, by rw [hN24, Fintype.card_perm, Fintype.card_fin]; decide⟩
      exact ⟨MulEquiv.ofBijective φ hφ_bij⟩
    · right; right; right; right
      have hcardG : Nat.card G = 60 := by rw [Nat.card_eq_fintype_card]; exact hN60
      have hmax_stab : ∀ x : OnePoint K, Nat.card (MulAction.stabilizer G x) ≤ 5 := fun x ↦ by
        rcases hstab_in x with h | h | h | h <;> rw [h] <;> omega
      have hord_mem : ∀ g : G, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5 := by
        intro g
        by_cases hg1 : g = 1
        · subst hg1; exact Or.inl orderOf_one
        · have hpos_f : 0 < Nat.card (MulAction.fixedBy (OnePoint K) g.1) := by
            rw [hfix2 g hg1]; omega
          have : Nonempty (MulAction.fixedBy (OnePoint K) g.1) := (Nat.card_pos_iff.mp hpos_f).1
          obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty (MulAction.fixedBy (OnePoint K) g.1)›
          have hdvd_st : orderOf g ∣ Nat.card (MulAction.stabilizer G x) :=
            Subgroup.orderOf_dvd_natCard _ hx
          have hgt1 : 1 < orderOf g := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
            ⟨(orderOf_pos g).ne', fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)⟩
          have hcard_st : Nat.card (MulAction.stabilizer G x) = 2 ∨
              Nat.card (MulAction.stabilizer G x) = 3 ∨
              Nat.card (MulAction.stabilizer G x) = 5 := by
            rcases hstab_in x with h | h | h | h
            · rw [h] at hdvd_st; have := Nat.le_of_dvd (by decide) hdvd_st; omega
            · left; omega
            · right; left; omega
            · right; right; omega
          rcases hcard_st with h2s | h3s | h5s
          · rw [h2s] at hdvd_st; right; left
            exact (Nat.dvd_prime Nat.prime_two).mp hdvd_st |>.resolve_left hgt1.ne'
          · rw [h3s] at hdvd_st; right; right; left
            exact (Nat.dvd_prime Nat.prime_three).mp hdvd_st |>.resolve_left hgt1.ne'
          · rw [h5s] at hdvd_st; right; right; right
            exact (Nat.dvd_prime Nat.prime_five).mp hdvd_st |>.resolve_left hgt1.ne'
      have hno_prime : ∀ {N : Subgroup G} {p : ℕ}, p.Prime → Nat.card N = p → N.Normal → False :=
        fun hp hNc hNn ↦
          no_prime_normal_subgroup_of_max_stab hfix2 hmax_stab (by rw [hcardG]; decide) hp hNc hNn
      have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      obtain ⟨P₅⟩ := Sylow.nonempty (p := 5) (G := G)
      have hP₅_card : Nat.card P₅ = 5 :=
        P₅.card_eq_of_dvd_of_not_sq_dvd (by rw [hcardG]; decide) (by rw [hcardG]; decide)
      have hP₅_idx : P₅.toSubgroup.index = 12 := by
        have hm := Subgroup.card_mul_index P₅.toSubgroup; rw [hP₅_card, hcardG] at hm; omega
      have hn5_eq6 : Nat.card (Sylow 5 G) = 6 := by
        have hdvd : Nat.card (Sylow 5 G) ∣ 12 := hP₅_idx ▸ P₅.card_dvd_index
        have hmod := card_sylow_modEq_one 5 G
        have hle : Nat.card (Sylow 5 G) ≤ 12 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
        rw [Nat.ModEq] at hmod
        rcases (show Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨
            Nat.card (Sylow 5 G) = 11 by omega) with h1 | h6 | h11
        · exfalso
          have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp h1).1
          exact hno_prime Nat.prime_five hP₅_card P₅.normal_of_subsingleton
        · exact h6
        · exfalso; rw [h11] at hdvd; revert hdvd; decide
      have hcard_ord5 : 24 ≤ (Finset.univ.filter fun g : G ↦ orderOf g = 5).card := by
        let _ : Fintype (Sylow 5 G) := Fintype.ofFinite _
        let pairs : Finset (Σ P : Sylow 5 G, P) :=
          (Finset.univ : Finset (Sylow 5 G)).sigma fun P ↦
            (Finset.univ : Finset P).filter fun x : P ↦ (x : G) ≠ 1
        let eval : (Σ P : Sylow 5 G, P) → G := fun p ↦ p.2.1
        have heval_inj : Set.InjOn eval pairs := by
          rintro ⟨P₁, x₁⟩ hx₁ ⟨P₂, x₂⟩ hx₂ heq
          have hx₁P : (x₁ : G) ∈ P₁.toSubgroup := x₁.2
          have hx₂P : (x₂ : G) ∈ P₂.toSubgroup := x₂.2
          have hx₁ne : (x₁ : G) ≠ 1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2
          change (x₁ : G) = x₂ at heq
          have hP_eq : P₁ = P₂ := by
            have hP1c : Nat.card P₁ = 5 :=
              P₁.card_eq_of_dvd_of_not_sq_dvd (by rw [hcardG]; decide) (by rw [hcardG]; decide)
            have hle1 : P₁.toSubgroup ≤ Subgroup.zpowers (x₁ : G) := by
              refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx₁P) ?_).ge
              rw [Nat.card_zpowers, hP1c]
              have hd : orderOf (x₁ : G) ∣ 5 := by
                have := Subgroup.orderOf_dvd_natCard P₁.toSubgroup hx₁P
                rwa [hP1c] at this
              have hgt1 : orderOf (x₁ : G) ≠ 1 := fun h1 ↦ hx₁ne (orderOf_eq_one_iff.mp h1)
              have := (Nat.dvd_prime Nat.prime_five).mp hd |>.resolve_left hgt1; omega
            have hsub12 : P₁.toSubgroup ≤ P₂.toSubgroup :=
              hle1.trans (Subgroup.zpowers_le.mpr (heq ▸ hx₂P))
            exact Sylow.ext (Subgroup.eq_of_le_of_card_ge hsub12 (by
              rw [hP1c, P₂.card_eq_of_dvd_of_not_sq_dvd
                (by rw [hcardG]; decide) (by rw [hcardG]; decide)]))
          subst hP_eq; congr 1; exact Subtype.ext heq
        have heval_mem : ∀ p ∈ pairs, eval p ∈ Finset.univ.filter fun g : G ↦ orderOf g = 5 := by
          rintro ⟨P, x⟩ hp
          have hxne : (x : G) ≠ 1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have hPc : Nat.card P = 5 :=
            P.card_eq_of_dvd_of_not_sq_dvd (by rw [hcardG]; decide) (by rw [hcardG]; decide)
          have hd : orderOf (x : G) ∣ 5 := by
            have := Subgroup.orderOf_dvd_natCard P.toSubgroup x.2
            rwa [hPc] at this
          exact (Nat.dvd_prime Nat.prime_five).mp hd |>.resolve_left
            fun h1 ↦ hxne (orderOf_eq_one_iff.mp h1)
        have hle := Finset.card_le_card_of_injOn eval heval_mem heval_inj
        have hpairs_card : pairs.card = 24 := by
          rw [Finset.card_sigma]
          have hterm : ∀ P : Sylow 5 G,
              ((Finset.univ : Finset P).filter fun x : P ↦ (x : G) ≠ 1).card = 4 := fun P ↦
            card_sylow_ne_one P
              (P.card_eq_of_dvd_of_not_sq_dvd (by rw [hcardG]; decide) (by rw [hcardG]; decide))
          rw [Finset.sum_congr rfl fun P _ ↦ hterm P, Finset.sum_const, Finset.card_univ,
            ← Nat.card_eq_fintype_card, hn5_eq6]
          decide
        exact hpairs_card ▸ hle
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨P₂⟩ := Sylow.nonempty (p := 2) (G := G)
      have hP₂_card : ∀ Q : Sylow 2 G, Nat.card Q = 4 := fun Q ↦ by
        rw [Sylow.card_eq_multiplicity, hcardG]
        have : 60 = 2 ^ 2 * 15 := by decide
        rw [this, Nat.factorization_mul_apply_of_coprime (by decide), Nat.factorization_pow,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide)]
        norm_num
      have hord_in_syl2 : ∀ {Q : Sylow 2 G} {x : G}, x ∈ Q → x ≠ 1 → orderOf x = 2 := by
        intro Q x hxQ hx1
        have hd : orderOf x ∣ 4 := by
          have := Subgroup.orderOf_dvd_natCard Q.toSubgroup hxQ; rwa [hP₂_card Q] at this
        rcases hord_mem x with h1 | h2 | h3 | h5
        · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
        · exact h2
        · exfalso; rw [h3] at hd; revert hd; decide
        · exfalso; rw [h5] at hd; revert hd; decide
      have hcent_inv_le4 : ∀ x : G, orderOf x = 2 →
          Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ 4 := fun x hx2 ↦
        centralizer_card_le_four_of_orderOf_two hfix2 hx2 fun p₀ hp₀ ↦ by
          have hd2 : 2 ∣ Nat.card (MulAction.stabilizer G p₀) := by
            have := Subgroup.orderOf_dvd_natCard (MulAction.stabilizer G p₀) hp₀
            rwa [hx2] at this
          rcases hstab_in p₀ with h | h | h | h <;> rw [h] at hd2 ⊢ <;> omega
      have hsyl2_disj : ∀ Q₁ Q₂ : Sylow 2 G, Q₁ ≠ Q₂ →
          Q₁.toSubgroup ⊓ Q₂.toSubgroup = ⊥ := fun _ _ ↦
        sylow_two_disjoint_of_ord_in hP₂_card (fun {_} ↦ hord_in_syl2) hcent_inv_le4
      have h5_not_dvd_norm : ∀ Q : Sylow 2 G,
          ¬ 5 ∣ Nat.card (Subgroup.normalizer (Q : Set G)) := fun Q ↦
        not_five_dvd_normalizer_of_card_four hord_mem (hP₂_card Q)
          (fun {_} hx hx1 ↦ hord_in_syl2 hx hx1)
      have hcard_ord2_ge : ∀ m : ℕ, Nat.card (Sylow 2 G) = m →
          3 * m ≤ (Finset.univ.filter fun g : G ↦ orderOf g = 2).card := by
        intro m hm_eq
        let _ : Fintype (Sylow 2 G) := Fintype.ofFinite _
        let pairs : Finset (Σ Q : Sylow 2 G, Q) :=
          (Finset.univ : Finset (Sylow 2 G)).sigma fun Q ↦
            (Finset.univ : Finset Q).filter fun x : Q ↦ (x : G) ≠ 1
        let eval : (Σ Q : Sylow 2 G, Q) → G := fun p ↦ p.2.1
        have heval_inj : Set.InjOn eval pairs := by
          rintro ⟨Q₁, x₁⟩ hx₁ ⟨Q₂, x₂⟩ hx₂ heq
          have hx₁Q : (x₁ : G) ∈ Q₁.toSubgroup := x₁.2
          have hx₂Q : (x₂ : G) ∈ Q₂.toSubgroup := x₂.2
          have hx₁ne : (x₁ : G) ≠ 1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2
          change (x₁ : G) = x₂ at heq
          have hQ_eq : Q₁ = Q₂ := by
            by_contra hne
            have hx_mem : (x₁ : G) ∈ Q₁.toSubgroup ⊓ Q₂.toSubgroup := ⟨hx₁Q, heq ▸ hx₂Q⟩
            rw [hsyl2_disj Q₁ Q₂ hne, Subgroup.mem_bot] at hx_mem
            exact hx₁ne hx_mem
          subst hQ_eq; congr 1; exact Subtype.ext heq
        have heval_mem : ∀ p ∈ pairs, eval p ∈ Finset.univ.filter fun g : G ↦ orderOf g = 2 := by
          rintro ⟨Q, x⟩ hp
          have hxne : (x : G) ≠ 1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hord_in_syl2 x.2 hxne⟩
        have hle := Finset.card_le_card_of_injOn eval heval_mem heval_inj
        have hpairs_card : pairs.card = 3 * m := by
          rw [Finset.card_sigma]
          have hterm : ∀ Q : Sylow 2 G,
              ((Finset.univ : Finset Q).filter fun x : Q ↦ (x : G) ≠ 1).card = 3 := fun Q ↦
            card_sylow_ne_one Q (hP₂_card Q)
          rw [Finset.sum_congr rfl fun Q _ ↦ hterm Q, Finset.sum_const, Finset.card_univ,
            ← Nat.card_eq_fintype_card, hm_eq, smul_eq_mul, mul_comm]
        exact hpairs_card ▸ hle
      have hn2_eq5 : Nat.card (Sylow 2 G) = 5 := by
        have hP₂_idx : P₂.toSubgroup.index = 15 := by
          have hm := Subgroup.card_mul_index P₂.toSubgroup; rw [hP₂_card P₂, hcardG] at hm; omega
        have hn2_dvd : Nat.card (Sylow 2 G) ∣ 15 := hP₂_idx ▸ P₂.card_dvd_index
        have hn2_5 : 5 ∣ Nat.card (Sylow 2 G) := by
          have hmul := (Subgroup.normalizer (P₂ : Set G)).index_mul_card
          rw [← P₂.card_eq_index_normalizer, hcardG] at hmul
          have h5_60 : 5 ∣ Nat.card (Sylow 2 G) * Nat.card (Subgroup.normalizer (P₂ : Set G)) := by
            rw [hmul]; decide
          exact (Nat.Prime.dvd_mul Nat.prime_five).mp h5_60 |>.resolve_right (h5_not_dvd_norm P₂)
        have hdisj25 : Disjoint (Finset.univ.filter fun g : G ↦ orderOf g = 2)
            (Finset.univ.filter fun g : G ↦ orderOf g = 5) := by
          rw [Finset.disjoint_left]; intro g h2 h5; rw [Finset.mem_filter] at h2 h5; omega
        have hsum_lt60 : (Finset.univ.filter fun g : G ↦ orderOf g = 2).card +
            (Finset.univ.filter fun g : G ↦ orderOf g = 5).card < 60 := by
          have hsub : Finset.univ.filter (fun g : G ↦ orderOf g = 2) ∪
              Finset.univ.filter (fun g : G ↦ orderOf g = 5) ⊆ Finset.univ.erase (1 : G) := by
            intro g hg; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
            rintro rfl
            rcases Finset.mem_union.mp hg with h | h <;> rw [Finset.mem_filter] at h <;>
              rw [orderOf_one] at h <;> omega
          rw [← Finset.card_union_of_disjoint hdisj25]
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ← Nat.card_eq_fintype_card, hcardG] at hle
          omega
        exact sylow2_card_five_of_dvd_15_and_5_dvd hn2_dvd hn2_5
          (hcard_ord2_ge (Nat.card (Sylow 2 G)) rfl) hcard_ord5 hsum_lt60
      exact alternating_five_of_sylow2_five hcardG (fun hp hNc hNn ↦ hno_prime hp hNc hNn)
        P₂ hn2_eq5 (by have := hcard_ord2_ge 5 hn2_eq5; omega)

end CoprimeClassification

end Matrix.ProjectiveSpecialLinearGroup

/-! ### 2. Klein–Faber–Beauville Classification in $\mathrm{PGL}_2(K)$ -/

namespace Matrix.ProjGenLinGroup

section Classification

/-- **Klein–Faber–Beauville classification for $\mathrm{PGL}_2(K)$**: over an algebraically closed
field $K$, every finite subgroup $G \le \mathrm{PGL}_2(K)$ whose order is coprime to
$\mathrm{char}(K)$ (`ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G`) is cyclic, dihedral of order
$2n$ ($2 \le n$), or isomorphic to $A_4$, $S_4$, or $A_5$. -/
theorem coprime_finite_subgroup_classification {K : Type*} [Field K] [IsAlgClosed K]
    (G : Subgroup PGL(2, K)) [Finite G]
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G) :
    IsCyclic G ∨
      (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃* DihedralGroup n)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (G ≃* Perm (Fin 4)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  let e : PGL(2, K) ≃* PSL(2, K) :=
    Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosedOfNonempty
  let G' : Subgroup PSL(2, K) := G.map e.toMonoidHom
  have eG : G ≃* G' := e.subgroupMap G
  have : Finite G' := Finite.of_equiv G eG.toEquiv
  have hcard : Nat.card G' = Nat.card G := (Nat.card_congr eG.toEquiv).symm
  have hcop' : ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G' := hcard ▸ hcop
  rcases Matrix.ProjectiveSpecialLinearGroup.coprime_finite_subgroup_classification G' hcop' with
    hcyc | ⟨n, hn, h⟩ | h | h | h
  · exact Or.inl (isCyclic_of_surjective eG.symm.toMonoidHom eG.symm.surjective)
  · exact Or.inr (Or.inl ⟨n, hn, h.elim fun e' ↦ ⟨eG.trans e'⟩⟩)
  · exact Or.inr (Or.inr (Or.inl (h.elim fun e' ↦ ⟨eG.trans e'⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.elim fun e' ↦ ⟨eG.trans e'⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.elim fun e' ↦ ⟨eG.trans e'⟩))))

/-- In characteristic zero over an algebraically closed field $K$, every finite subgroup of
$\mathrm{PGL}_2(K)$ is cyclic, dihedral of order $2n$ ($2 \le n$), or isomorphic to $A_4$, $S_4$,
or $A_5$. -/
theorem charZero_finite_subgroup_classification {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (G : Subgroup PGL(2, K)) [Finite G] :
    IsCyclic G ∨
      (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃* DihedralGroup n)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (G ≃* Perm (Fin 4)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 5)) :=
  coprime_finite_subgroup_classification G (Or.inl ringChar.eq_zero)

end Classification

end Matrix.ProjGenLinGroup
