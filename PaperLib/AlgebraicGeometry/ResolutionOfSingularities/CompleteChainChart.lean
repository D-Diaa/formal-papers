/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompleteChainBridge
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LocalHypersurfaceChain
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ExceptionalTransversality
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompletionDerivation
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Complete-Ring Blowup Chart Extraction and Monomial Pullback Obstruction

This module provides the local algebraic chart-extraction theorems used by `CompleteChainStop`
to lift scheme-level 3D point and curve blowups to complete-ring polyhedron steps:

1. `mem_pow_span_pair_of_monomial_pullback`: if `φ_r : S →+* S'_r` sends `(u, v, z)` to
   `(u', u'^r v', u'^r z')` and `φ_r g ∈ ⟨u'⟩^(r * m)` for every `r ≥ 1`, then `g ∈ ⟨v, z⟩^m`.
2. `pointBlowup_not_finrank_directrix_eq_three`, `curveBlowup_not_finrank_directrix_eq_three`,
   `curveBlowup_not_finrank_directrix_eq_two`: immediate multiplicity-drop obstructions.
3. `pointBlowup_dim2_aligned_step`: step-by-step preservation of `dim Dir = 2` aligned coordinates
   `(u, v, z)` with `φ u = u'`, `φ v = u'(v' + φ a₁ u')`, `φ z = u'(z' + φ a₂ u')`.
4. `complete_pointBlowup_chart_dim1` and `complete_curveBlowup_chart_dim1`: complete-ring chart
   extraction on arbitrary regular parameter systems `(u, v, z)` of `AdicCompletion 𝔪 A` when
   `initialForm F = C c * X 2 ^ m` (`c ≠ 0`), yielding Rows 1–5 directly.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial TauCeti.Localization

namespace AlgebraicGeometry

section MonomialPullback

variable {S : Type u} [CommRing S]

private lemma exists_unit_taylor_poly [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (g : S) (M : ℕ) :
    ∃ P : MvPolynomial (Fin 3) S,
      (∀ s ∈ P.support, s 0 + s 1 + s 2 < M ∧ IsUnit (P.coeff s)) ∧
      g - eval (paramTuple u v z) P ∈ maximalIdeal S ^ M := by
  classical
  induction M with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨P, hP_supp, hP_rem⟩ := ih
    let F := initialForm hdim hspan M hP_rem
    let Q : MvPolynomial (Fin 3) S :=
      ∑ s ∈ F.support, monomial s (residueSection S (F.coeff s))
    have hQ_coeff : ∀ s, Q.coeff s = if s ∈ F.support then residueSection S (F.coeff s) else 0 := by
      intro s; dsimp only [Q]; rw [coeff_sum]
      simp_rw [coeff_monomial]
      by_cases hs : s ∈ F.support
      · simp only [hs, ↓reduceIte]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts; simp [hts]
        · intro h; exact absurd hs h
      · simp only [hs, ↓reduceIte]
        exact Finset.sum_eq_zero fun t ht ↦ by simp [show t ≠ s from fun h ↦ hs (h ▸ ht)]
    have hQ_hom : Q.IsHomogeneous M := by
      refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
      exact isHomogeneous_monomial (R := S) (residueSection S (F.coeff s)) (by
        rw [Finsupp.degree_eq_weight_one]
        exact initialForm_isHomogeneous hdim hspan M hP_rem (mem_support_iff.mp hs))
    have hQ_map : MvPolynomial.map (residue S) Q = F := by
      dsimp only [Q]; rw [map_sum]; conv_rhs => rw [F.as_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [map_monomial, residue_residueSection]
    have hrem' : g - eval (paramTuple u v z) (P + Q) ∈ maximalIdeal S ^ (M + 1) := by
      rw [map_add, show g - (eval (paramTuple u v z) P + eval (paramTuple u v z) Q) =
        (g - eval (paramTuple u v z) P) - eval (paramTuple u v z) Q by ring]
      exact sub_eval_lift_mem_pow_succ hdim hspan hP_rem hQ_hom hQ_map
    refine ⟨P + Q, fun s hs ↦ ?_, hrem'⟩
    have hQ_deg : ∀ t ∈ F.support, t 0 + t 1 + t 2 = M := fun t ht ↦ by
      have h1 := initialForm_isHomogeneous hdim hspan M hP_rem (mem_support_iff.mp ht)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h1
      simpa using h1
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hPs | hQs
    · have hnotQ : s ∉ F.support := fun hFs ↦ by
        have hlt := (hP_supp s hPs).1; have heq := hQ_deg s hFs; omega
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hQ_coeff s]
      simp only [hnotQ, ↓reduceIte, add_zero]
      exact ⟨Nat.lt_succ_of_lt (hP_supp s hPs).1, (hP_supp s hPs).2⟩
    · have hFs : s ∈ F.support := by
        by_contra hnot
        exact mem_support_iff.mp hQs (by simp [hQ_coeff s, hnot])
      have hnotP : s ∉ P.support := fun hPs ↦ by
        have hlt := (hP_supp s hPs).1; have heq := hQ_deg s hFs; omega
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, notMem_support_iff.mp hnotP, zero_add,
        hQ_coeff s]
      simp only [hFs, ↓reduceIte]
      refine ⟨by have := hQ_deg s hFs; omega, ?_⟩
      by_contra hnu
      have h0 : residue S (residueSection S (F.coeff s)) = 0 :=
        (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hnu)
      rw [residue_residueSection] at h0
      exact mem_support_iff.mp hFs h0

private lemma exists_notMem_sup_maximalIdeal_pow [IsLocalRing S] [IsNoetherianRing S]
    {I : Ideal S} {g : S} (hg : g ∉ I) :
    ∃ N : ℕ, 1 ≤ N ∧ g ∉ I ⊔ maximalIdeal S ^ N := by
  by_contra hall
  push Not at hall
  have hmem_iInf : (Ideal.Quotient.mk I g : S ⧸ I) ∈
      ⨅ n : ℕ, (maximalIdeal S ^ n) • (⊤ : Submodule S (S ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 := hall n hn
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h1
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
      have hbq : Ideal.Quotient.mk I b = b • (1 : S ⧸ I) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [hbq]
      exact Submodule.smul_mem_smul hb trivial
  have hbot : (⨅ n : ℕ, (maximalIdeal S ^ n) • (⊤ : Submodule S (S ⧸ I))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal S)
      (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  rw [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem_iInf
  exact hg hmem_iInf

/-- **Monomial Pullback Obstruction**: if for every `r ≥ 1` there is a 3D regular local ring `S'`,
regular parameters `(u', v', z')`, and local homomorphism `φ : S →+* S'` with `φ u = u'`,
`φ v = u'^r * v'`, `φ z = u'^r * z'`, and `φ g ∈ Ideal.span {u'} ^ (r * m)`, then
`g ∈ Ideal.span {v, z} ^ m`. -/
theorem mem_pow_span_pair_of_monomial_pullback [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) {g : S}
    (hpull : ∀ r : ℕ, 1 ≤ r →
      ∃ (S' : Type u) (_ : CommRing S') (_ : IsRegularLocalRing S') (_ : ringKrullDim S' = 3)
        (u' v' z' : S') (_ : Ideal.span {u', v', z'} = maximalIdeal S')
        (φ : S →+* S') (_ : IsLocalHom φ),
        φ u = u' ∧ φ v = u' ^ r * v' ∧ φ z = u' ^ r * z' ∧
        φ g ∈ Ideal.span ({u'} : Set S') ^ (r * m)) :
    g ∈ Ideal.span ({v, z} : Set S) ^ m := by
  classical
  by_contra hg_not
  obtain ⟨r, hr1, hgr_not⟩ := exists_notMem_sup_maximalIdeal_pow hg_not
  obtain ⟨S', _, _, hdim', u', v', z', hspan', φ, hloc, hφu, hφv, hφz, hφg⟩ := hpull r hr1
  have _ : IsLocalHom φ := hloc
  obtain ⟨P, hP_supp, hP_rem⟩ := exists_unit_taylor_poly hdim hspan g (r * m)
  let A : Finset (Fin 3 →₀ ℕ) := P.support.filter (fun s ↦ s 1 + s 2 < m)
  have hA_good : ∃ s₁ ∈ A, s₁ 0 + s₁ 1 + s₁ 2 < r := by
    by_contra hnone
    push Not at hnone
    apply hgr_not
    have hev_mem : eval (paramTuple u v z) P ∈ Ideal.span ({v, z} : Set S) ^ m ⊔
        maximalIdeal S ^ r := by
      rw [P.as_sum, map_sum]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
      by_cases hlt : s 1 + s 2 < m
      · have hge : r ≤ s 0 + s 1 + s 2 := hnone s (Finset.mem_filter.mpr ⟨hs, hlt⟩)
        refine Ideal.mem_sup_right (Ideal.mul_mem_left _ _ ?_)
        have hm0 : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
        have hm1 : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
        have hm2 : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
        have hmul : u ^ s 0 * v ^ s 1 * z ^ s 2 ∈ maximalIdeal S ^ (s 0 + s 1 + s 2) := by
          rw [pow_add, pow_add]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hm0 _)
            (Ideal.pow_mem_pow hm1 _)) (Ideal.pow_mem_pow hm2 _)
        exact Ideal.pow_le_pow_right hge hmul
      · push Not at hlt
        refine Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ?_)
        rw [mul_assoc]
        refine Ideal.mul_mem_left _ _ ?_
        have hv1 : v ∈ Ideal.span ({v, z} : Set S) := Ideal.subset_span (by simp)
        have hz1 : z ∈ Ideal.span ({v, z} : Set S) := Ideal.subset_span (by simp)
        have hmul : v ^ s 1 * z ^ s 2 ∈ Ideal.span ({v, z} : Set S) ^ (s 1 + s 2) := by
          rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hv1 _) (Ideal.pow_mem_pow hz1 _)
        exact Ideal.pow_le_pow_right hlt hmul
    have hrem_mem : g - eval (paramTuple u v z) P ∈ Ideal.span ({v, z} : Set S) ^ m ⊔
        maximalIdeal S ^ r :=
      Ideal.mem_sup_right (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right r hm) hP_rem)
    have hge_eq : g = eval (paramTuple u v z) P + (g - eval (paramTuple u v z) P) := by ring
    rw [hge_eq]
    exact add_mem hev_mem hrem_mem
  obtain ⟨s₁, hs₁A, hs₁_deg⟩ := hA_good
  let ε : ℚ := 1 / ((m + 1 : ℕ) : ℚ)
  have hε_pos : (0 : ℚ) < ε := by positivity
  let wt : (Fin 3 →₀ ℕ) → ℚ := fun s ↦
    ((s 0 + r * (s 1 + s 2) : ℕ) : ℚ) + ((s 1 + s 2 : ℕ) : ℚ) * ε
  obtain ⟨s₀, hs₀A, hs₀_min⟩ := Finset.exists_min_image A wt ⟨s₁, hs₁A⟩
  set L : ℚ := wt s₀
  have hL_lt : L < ((r * m : ℕ) : ℚ) := by
    have hle : L ≤ wt s₁ := hs₀_min s₁ hs₁A
    have hs₁_lt : s₁ 1 + s₁ 2 < m := (Finset.mem_filter.mp hs₁A).2
    have h1 : s₁ 0 + r * (s₁ 1 + s₁ 2) ≤ r * m - 1 := by
      have ha : s₁ 0 ≤ r - 1 := by omega
      have hbc : s₁ 1 + s₁ 2 ≤ m - 1 := by omega
      have hrm : 1 ≤ r * m := Nat.mul_pos hr1 hm
      have hmul : r * (s₁ 1 + s₁ 2) ≤ r * (m - 1) := Nat.mul_le_mul_left r hbc
      have : r * (m - 1) + r = r * m := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
      omega
    have h2 : ((s₁ 1 + s₁ 2 : ℕ) : ℚ) * ε < 1 := by
      dsimp only [ε]
      rw [mul_one_div, div_lt_one (by positivity)]
      exact_mod_cast (show s₁ 1 + s₁ 2 < m + 1 by omega)
    have h3 : ((s₁ 0 + r * (s₁ 1 + s₁ 2) : ℕ) : ℚ) ≤ ((r * m : ℕ) : ℚ) - 1 := by
      have hrm : 1 ≤ r * m := Nat.mul_pos hr1 hm
      have hcast : ((r * m - 1 : ℕ) : ℚ) = ((r * m : ℕ) : ℚ) - 1 := by
        rw [Nat.cast_sub hrm]; simp
      rw [← hcast]; exact_mod_cast h1
    dsimp only [L, wt] at hle ⊢; linarith
  have hspan'_rot : Ideal.span ({v', z', u'} : Set S') = maximalIdeal S' := by
    rw [show ({v', z', u'} : Set S') = {u', v', z'} by ext t; simp; tauto, hspan']
  let enc : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun s ↦
    Finsupp.single (0 : Fin 3) (s 1) + Finsupp.single (1 : Fin 3) (s 2) +
      Finsupp.single (2 : Fin 3) (s 0 + r * (s 1 + s 2))
  have henc_apply : ∀ s : Fin 3 →₀ ℕ,
      enc s 0 = s 1 ∧ enc s 1 = s 2 ∧ enc s 2 = s 0 + r * (s 1 + s 2) := fun s ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [enc]
  have henc_inj : Function.Injective enc := fun a b hab ↦ by
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hab
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hab
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) hab
    rw [(henc_apply a).1, (henc_apply b).1] at h0
    rw [(henc_apply a).2.1, (henc_apply b).2.1] at h1
    rw [(henc_apply a).2.2, (henc_apply b).2.2, h0, h1] at h2
    ext i; fin_cases i
    · exact Nat.add_right_cancel h2
    · exact h0
    · exact h1
  have henc_wt : ∀ s : Fin 3 →₀ ℕ, monomialWeight ε ε (enc s) = wt s := fun s ↦ by
    rw [monomialWeight_def, (henc_apply s).1, (henc_apply s).2.1, (henc_apply s).2.2]
    dsimp only [wt]; push_cast; ring
  have heval_mon : ∀ (s : Fin 3 →₀ ℕ) (c : S),
      φ (eval (paramTuple u v z) (monomial s c)) =
        eval (paramTuple v' z' u') (monomial (enc s) (φ c)) := fun s c ↦ by
    rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [paramTuple_zero, paramTuple_one, paramTuple_two,
      (henc_apply s).1, (henc_apply s).2.1, (henc_apply s).2.2]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hφu, hφv, hφz, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, mul_add, pow_add, pow_add]
    ring
  have hspan_u'_gt : Ideal.span ({u'} : Set S') ^ (r * m) ≤
      weightedIdealGT v' z' u' ε ε L := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have hmon := monomial_mem_weightedIdealGT v' z' u' (α := ε) (β := ε) (r := L)
      (i := 0) (j := 0) (l := r * m) (by simpa using hL_lt)
    simpa using hmon
  let A_min : Finset (Fin 3 →₀ ℕ) := A.filter (fun s ↦ wt s = L)
  let Q_top : MvPolynomial (Fin 3) S' :=
    ∑ s ∈ A_min, monomial (enc s) (φ (P.coeff s))
  have hQ_wt : IsWeightedHomogeneous3 ε ε L Q_top := by
    intro t ht
    obtain ⟨s, hs, ht_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ht)
    have hts : t = enc s := by
      by_contra hne
      exact mem_support_iff.mp ht_supp (by simp [coeff_monomial, Ne.symm hne])
    rw [hts, henc_wt, (Finset.mem_filter.mp hs).2]
  have hφg_gt : φ g ∈ weightedIdealGT v' z' u' ε ε L := hspan_u'_gt hφg
  have hφg_w : φ g ∈ weightedIdeal v' z' u' ε ε L :=
    weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hφg_gt
  have hsub_gt : φ g - eval (paramTuple v' z' u') Q_top ∈ weightedIdealGT v' z' u' ε ε L := by
    have hsplit : φ g - eval (paramTuple v' z' u') Q_top =
        φ (g - eval (paramTuple u v z) P) +
          ∑ s ∈ P.support \ A_min,
            eval (paramTuple v' z' u') (monomial (enc s) (φ (P.coeff s))) := by
      have hA_sub : A_min ⊆ P.support :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hP_eval : φ (eval (paramTuple u v z) P) =
          eval (paramTuple v' z' u') Q_top +
            ∑ s ∈ P.support \ A_min,
              eval (paramTuple v' z' u') (monomial (enc s) (φ (P.coeff s))) := by
        conv_lhs => rw [P.as_sum, map_sum, map_sum]
        rw [← Finset.sum_sdiff hA_sub, add_comm]
        congr 1
        · dsimp only [Q_top]; rw [map_sum]
          exact Finset.sum_congr rfl fun s _ ↦ heval_mon s (P.coeff s)
        · exact Finset.sum_congr rfl fun s _ ↦ heval_mon s (P.coeff s)
      rw [map_sub, hP_eval]; ring
    rw [hsplit]
    refine add_mem ?_ (Ideal.sum_mem _ fun s hs ↦ ?_)
    · have hφm : (maximalIdeal S).map φ ≤ Ideal.span ({u'} : Set S') := by
        rw [← hspan, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨x, (rfl | rfl | rfl), rfl⟩
        · rw [hφu]; exact Ideal.subset_span rfl
        · rw [hφv, show u' ^ r * v' = u' * (u' ^ (r - 1) * v') by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr1]]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        · rw [hφz, show u' ^ r * z' = u' * (u' ^ (r - 1) * z') by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr1]]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      exact hspan_u'_gt (pow_le_pow_left' hφm (r * m)
        (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ hP_rem))
    · have hsP : s ∈ P.support := (Finset.mem_sdiff.mp hs).1
      have hsNot : s ∉ A_min := (Finset.mem_sdiff.mp hs).2
      have hwt_gt : L < wt s := by
        by_cases hsA : s ∈ A
        · exact lt_of_le_of_ne (hs₀_min s hsA) fun heq ↦
            hsNot (Finset.mem_filter.mpr ⟨hsA, heq.symm⟩)
        · have hge : m ≤ s 1 + s 2 := by
            by_contra hlt; push Not at hlt
            exact hsA (Finset.mem_filter.mpr ⟨hsP, hlt⟩)
          have hrm_le : ((r * m : ℕ) : ℚ) ≤ wt s := by
            dsimp only [wt]
            have h1 : r * m ≤ s 0 + r * (s 1 + s 2) :=
              (Nat.mul_le_mul_left r hge).trans (Nat.le_add_left _ _)
            have h2 : (0 : ℚ) ≤ ((s 1 + s 2 : ℕ) : ℚ) * ε := by positivity
            have h3 : ((r * m : ℕ) : ℚ) ≤ ((s 0 + r * (s 1 + s 2) : ℕ) : ℚ) := by exact_mod_cast h1
            linarith
          exact lt_of_lt_of_le hL_lt hrm_le
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
      refine Ideal.mul_mem_left _ _ ?_
      have hgt : L < ((enc s 0 : ℕ) : ℚ) * ε + ((enc s 1 : ℕ) : ℚ) * ε +
          ((enc s 2 : ℕ) : ℚ) := by
        rw [← monomialWeight_def, henc_wt]; exact hwt_gt
      exact monomial_mem_weightedIdealGT v' z' u' hgt
  have hQ0 : MvPolynomial.map (residue S') Q_top = 0 := by
    have h1 := weightedInitialForm_eq_of_sub_mem hdim' hspan'_rot hε_pos hε_pos L
      hφg_w hQ_wt hsub_gt
    have h2 := weightedInitialForm_eq_of_sub_mem hdim' hspan'_rot hε_pos hε_pos L hφg_w
      (F := 0) (fun _ h ↦ by simp at h) (by simpa using hφg_gt)
    rw [map_zero] at h2
    exact h1.symm.trans h2
  have hc0 : (MvPolynomial.map (residue S') Q_top).coeff (enc s₀) = 0 := by
    rw [hQ0]; simp
  rw [coeff_map] at hc0
  have hQ_s0 : Q_top.coeff (enc s₀) = φ (P.coeff s₀) := by
    dsimp only [Q_top]; rw [coeff_sum]; simp_rw [coeff_monomial]
    have hs₀_min' : s₀ ∈ A_min := Finset.mem_filter.mpr ⟨hs₀A, (rfl : wt s₀ = L)⟩
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro t _ hts; simp [show enc t ≠ enc s₀ from fun h ↦ hts (henc_inj h)]
    · intro hnot; exact absurd hs₀_min' hnot
  rw [hQ_s0] at hc0
  have hu0 : IsUnit (φ (P.coeff s₀)) := (hP_supp s₀ (Finset.mem_filter.mp hs₀A).1).2.map φ
  exact (mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp hc0) hu0

end MonomialPullback

section DirectrixObstructions

variable {A A' : Type u} [CommRing A] [CommRing A']

theorem ordMax_eq_of_ringEquiv [IsRegularLocalRing A] [IsRegularLocalRing A']
    (e : A ≃+* A') {x : A} (hx0 : x ≠ 0) :
    ordMax (e x) = ordMax x := by
  have hex0 : e x ≠ 0 := fun h ↦ hx0 (e.injective (by simpa using h))
  have hmem : ∀ n, e x ∈ maximalIdeal A' ^ n ↔ x ∈ maximalIdeal A ^ n := fun n ↦ by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective, ← Ideal.map_pow]
    constructor
    · intro h
      have h' := Ideal.mem_map_of_mem e.symm.toRingHom h
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by ext y; simp
      rw [Ideal.map_map, hcomp, Ideal.map_id] at h'
      simpa using h'
    · intro h; exact Ideal.mem_map_of_mem e.toRingHom h
  exact le_antisymm
    (Nat.le_of_lt_succ (lt_of_not_ge fun hge ↦ notMem_maximalIdeal_pow_ordMax_succ hx0
      ((hmem _).mp (Ideal.pow_le_pow_right hge (mem_maximalIdeal_pow_ordMax hex0)))))
    (Nat.le_of_lt_succ (lt_of_not_ge fun hge ↦ notMem_maximalIdeal_pow_ordMax_succ hex0
      ((hmem _).mpr (Ideal.pow_le_pow_right hge (mem_maximalIdeal_pow_ordMax hx0)))))

theorem ordMax_mul_unit [IsRegularLocalRing A] {u x : A} (hu : IsUnit u) (hx0 : x ≠ 0) :
    ordMax (u * x) = ordMax x := by
  have hux0 : u * x ≠ 0 := fun h ↦ hx0 (hu.mul_right_eq_zero.mp h)
  have hmem : ∀ n, u * x ∈ maximalIdeal A ^ n ↔ x ∈ maximalIdeal A ^ n := fun n ↦
    ⟨fun h ↦ by
      have h1 := Ideal.mul_mem_left _ (↑hu.unit⁻¹ : A) h
      rwa [← mul_assoc, Units.inv_mul_of_eq hu.unit_spec, one_mul] at h1,
      fun h ↦ Ideal.mul_mem_left _ u h⟩
  exact le_antisymm
    (Nat.le_of_lt_succ (lt_of_not_ge fun hge ↦ notMem_maximalIdeal_pow_ordMax_succ hx0
      ((hmem _).mp (Ideal.pow_le_pow_right hge (mem_maximalIdeal_pow_ordMax hux0)))))
    (Nat.le_of_lt_succ (lt_of_not_ge fun hge ↦ notMem_maximalIdeal_pow_ordMax_succ hux0
      ((hmem _).mpr (Ideal.pow_le_pow_right hge (mem_maximalIdeal_pow_ordMax hx0)))))

/-- **Point blowup drops multiplicity when `dim Dir = 3`**: there is no equimultiple point-blowup
step at a 3D regular local ring where `Module.finrank (ResidueField A) (directrix (in_m f)) = 3`.
-/
theorem pointBlowup_not_finrank_directrix_eq_three
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3)
    {u v z : A} (hspan : Ideal.span {u, v, z} = maximalIdeal A)
    {m : ℕ} (hm : 1 ≤ m) {f : A} {f' : A'}
    (hf0 : f ≠ 0) (hf'0 : f' ≠ 0) (hord : ordMax f = m) (hord' : ordMax f' = m)
    {a : A} (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))}
    [P.IsMaximal] (hP_over : P.comap (algebraMap A
      ((maximalIdeal A).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (φ : A →+* A')
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    (hdir3 : Module.finrank (ResidueField A)
      (directrix (initialForm hdim hspan m (hord ▸ mem_maximalIdeal_pow_ordMax hf0))) = 3) :
    False := by
  obtain ⟨b, c, hspan_a⟩ := extend_regParam_dim_three hdim ha_m ha_2
  let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
  have hRegB : IsRegularRing B := isRegularRing_pointBlowup hdim hspan_a 0
  have _ : IsRegularLocalRing (Localization.AtPrime P) :=
    hRegB.isRegularLocalRing_localization P
  have hdir3_a : Module.finrank (ResidueField A) (directrix (initialForm hdim hspan_a (ordMax f)
      (mem_maximalIdeal_pow_ordMax hf0))) = 3 := by
    have heq := finrank_directrix_initialForm_eq_of_span_eq hdim hspan hspan_a
      (mem_maximalIdeal_pow_ordMax hf0)
    subst hord; rw [← heq]; exact hdir3
  obtain ⟨f_B, ⟨hf_B_eq, -⟩, -⟩ :=
    existsUnique_strictTransform_pointBlowup hdim hspan_a 0 (mem_maximalIdeal_pow_ordMax hf0)
  let P' : Ideal ((maximalIdeal A).affineBlowup (paramTuple a b c 0)
      (Localization.Away (paramTuple a b c 0))) := P
  have _ : P'.IsMaximal := ‹P.IsMaximal›
  have hlt := ordMax_pointBlowup_lt_of_finrank_directrix_eq_three hdim hspan_a 0 hf0
    (hord ▸ hm) hdir3_a hf_B_eq P' hP_over
  have hφa0 : φ a ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega), mul_zero, zero_mul] at hf_eq
    have hφ_inj : Function.Injective φ := by
      rw [hφ_eq]
      have ha0 : a ≠ 0 := fun h ↦ ha_2 (h ▸ Ideal.zero_mem _)
      have h1 : Function.Injective (algebraMap A (Localization.Away a)) :=
        IsLocalization.injective (Localization.Away a)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
      have _ : IsDomain (Localization.Away a) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
      have _ : IsDomain B := inferInstance
      have h2 : Function.Injective (algebraMap A B) := fun x y hxy ↦
        h1 (congrArg Subtype.val hxy)
      have h3 : Function.Injective (algebraMap B (Localization.AtPrime P)) :=
        IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
      exact e.injective.comp (h3.comp h2)
    exact hf0 (hφ_inj (by rw [hf_eq, map_zero]))
  let f_B' : B := f_B
  have hefB_eq : e (algebraMap B (Localization.AtPrime P) f_B') = u_f * f' := by
    apply mul_left_cancel₀ (pow_ne_zero m hφa0)
    have h1 : φ a ^ m * e (algebraMap B (Localization.AtPrime P) f_B') = φ f := by
      rw [hφ_eq]; simp only [RingHom.comp_apply]
      change e (algebraMap B (Localization.AtPrime P) (algebraMap A B a)) ^ m *
        e (algebraMap B (Localization.AtPrime P) f_B') =
        e (algebraMap B (Localization.AtPrime P) (algebraMap A B f))
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← hord]
      congr 2; exact hf_B_eq.symm
    rw [h1, hf_eq]; ring
  have hfB_loc0 : algebraMap B (Localization.AtPrime P) f_B' ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hefB_eq
    exact hf'0 (hu_f.mul_right_eq_zero.mp hefB_eq.symm)
  have hord_fB : ordMax (algebraMap B (Localization.AtPrime P) f_B') = m := by
    rw [← ordMax_eq_of_ringEquiv e hfB_loc0, hefB_eq, ordMax_mul_unit hu_f hf'0, hord']
  have hlt' : ordMax (algebraMap B (Localization.AtPrime P) f_B') < ordMax f := hlt
  omega

/-- **Curve blowup impossible when `dim Dir = 3`**: if `f ∈ p ^ m` for a regular height-2 prime `p`,
then `Module.finrank (ResidueField A) (directrix (in_m f)) ≤ 2`. -/
theorem curveBlowup_not_finrank_directrix_eq_three [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 3) {u v z : A} (hspan : Ideal.span {u, v, z} = maximalIdeal A)
    {p : Ideal A} [p.IsPrime] [IsRegularLocalRing (A ⧸ p)]
    (hdim_p : ringKrullDim (A ⧸ p) = 1)
    {a : A} (ha_p : a ∈ p) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {m : ℕ} {f : A} (hf : f ∈ maximalIdeal A ^ m) (hf_p : f ∈ p ^ m)
    (hdir3 : Module.finrank (ResidueField A) (directrix (initialForm hdim hspan m hf)) = 3) :
    False := by
  classical
  obtain ⟨v₀, z₀, hp_eq, hspan_a⟩ :=
    extend_regParam_curve_dim_three hdim hdim_p ha_p ha_2
  rw [hp_eq] at hf_p
  obtain ⟨coeffs, hcoeffs⟩ := exists_homog_expansion_pair m hf_p
  let P_S : MvPolynomial (Fin 3) A :=
    ∑ k : Fin (m + 1), C (coeffs k) * X (0 : Fin 3) ^ (m - k.1) * X (2 : Fin 3) ^ k.1
  have hPS_hom : P_S.IsHomogeneous m := by
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    have hk : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
    have h1 : (C (coeffs k) * (X (0 : Fin 3) : MvPolynomial (Fin 3) A) ^ (m - k.1)).IsHomogeneous
        (m - k.1) := by
      simpa using (isHomogeneous_C (Fin 3) (coeffs k)).mul
        ((isHomogeneous_X A (0 : Fin 3)).pow (m - k.1))
    have h2 := h1.mul ((isHomogeneous_X A (2 : Fin 3)).pow k.1)
    rwa [one_mul, Nat.sub_add_cancel hk] at h2
  have hPS_ev : eval (paramTuple a v₀ z₀) P_S = f := by
    rw [hcoeffs]; dsimp only [P_S]; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [paramTuple_zero, paramTuple_two]
  have hinit : initialForm hdim hspan_a m hf = MvPolynomial.map (residue A) P_S :=
    initialForm_eq_of_sub_eval_mem hdim hspan_a hf hPS_hom
      (by rw [hPS_ev, sub_self]; exact Ideal.zero_mem _)
  let k := ResidueField A
  let e₀ : Fin 3 → k := ![1, 0, 0]
  let e₂ : Fin 3 → k := ![0, 0, 1]
  let W : Submodule k (Fin 3 → k) := Submodule.span k ({e₀, e₂} : Set (Fin 3 → k))
  have hmemW : initialForm hdim hspan_a m hf ∈ Algebra.adjoin k (lipLinF '' (W : Set _)) := by
    rw [hinit]; dsimp only [P_S]; rw [map_sum]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    rw [map_mul, map_mul, map_C, map_pow, map_pow, map_X, map_X]
    have hX0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) k) ∈
        Algebra.adjoin k (lipLinF '' (W : Set _)) := by
      have : lipLinF e₀ = X 0 := by
        change ∑ i : Fin 3, C (e₀ i) * X i = X 0; simp [Fin.sum_univ_three, e₀]
      rw [← this]
      exact Algebra.subset_adjoin ⟨e₀, Submodule.subset_span (by simp), rfl⟩
    have hX2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) k) ∈
        Algebra.adjoin k (lipLinF '' (W : Set _)) := by
      have : lipLinF e₂ = X 2 := by
        change ∑ i : Fin 3, C (e₂ i) * X i = X 2; simp [Fin.sum_univ_three, e₂]
      rw [← this]
      exact Algebra.subset_adjoin ⟨e₂, Submodule.subset_span (by simp), rfl⟩
    rw [← algebraMap_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ hX0 _)) (Subalgebra.pow_mem _ hX2 _)
  have hle : Module.finrank k (directrix (initialForm hdim hspan_a m hf)) ≤ 2 := by
    calc Module.finrank k (directrix (initialForm hdim hspan_a m hf))
        ≤ Module.finrank k W := Submodule.finrank_mono ((mem_adjoin_linForm_iff _ W).mp hmemW)
      _ ≤ ({e₀, e₂} : Set (Fin 3 → k)).toFinset.card := finrank_span_le_card ({e₀, e₂} : Set _)
      _ ≤ 2 := by simpa using Finset.card_le_two (a := e₀) (b := e₂)
  rw [← finrank_directrix_initialForm_eq_of_span_eq hdim hspan hspan_a hf, hdir3] at hle
  omega

/-- The kernel of `curveBlowupFiberHom` is contained in `⟨algebraMap a, algebraMap v₀⟩`. -/
theorem curveBlowupFiberHom_ker_le_span [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 3) {a v₀ z₀ : A}
    (hspan_a : Ideal.span {a, v₀, z₀} = maximalIdeal A) :
    RingHom.ker (curveBlowupFiberHom hdim hspan_a) ≤
      Ideal.span ({algebraMap A ((Ideal.span {a, z₀}).affineBlowup a (Localization.Away a)) a,
        algebraMap A ((Ideal.span {a, z₀}).affineBlowup a (Localization.Away a)) v₀} : Set _) := by
  classical
  let B := (Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a)
  let ψ : B →+* Polynomial (ResidueField A) := curveBlowupFiberHom hdim hspan_a
  let eQ : (B ⧸ Ideal.span {algebraMap A B a}) ≃+*
      MvPolynomial {j : Fin 2 // j ≠ 0} (A ⧸ Ideal.span ({a, z₀} : Set A)) :=
    curveBlowupQuotEquiv hdim hspan_a
  have hz₀_mem : z₀ ∈ Ideal.span ({a, z₀} : Set A) := Ideal.subset_span (by simp)
  let w_B : B := ⟨divBy z₀ a, Ideal.divBy_mem_affineBlowup hz₀_mem⟩
  let toRes : (A ⧸ Ideal.span ({a, z₀} : Set A)) →+* ResidueField A :=
    Ideal.Quotient.factor (Ideal.span_le.mpr fun t ht ↦ by
      rcases ht with rfl | rfl <;> exact hspan_a ▸ Ideal.subset_span (by simp))
  have hj_eq : ∀ j : {j : Fin 2 // j ≠ 0}, j = ⟨1, by decide⟩ := fun j ↦ by
    rcases j with ⟨⟨k, hk⟩, hne⟩
    have hk0 : k ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    have hk1 : k = 1 := by omega
    subst hk1; rfl
  intro y hy
  let mkQ : B →+* (B ⧸ Ideal.span {algebraMap A B a}) := Ideal.Quotient.mk _
  let py := eQ (mkQ y)
  have hpy0 :
      MvPolynomial.eval₂Hom (Polynomial.C.comp toRes) (fun _ ↦ Polynomial.X) py = 0 := by
    have hlift : ∃ t' : B, eQ (mkQ t') = py ∧
        ψ t' = MvPolynomial.eval₂Hom (Polynomial.C.comp toRes) (fun _ ↦ Polynomial.X) py := by
      induction py using MvPolynomial.induction_on with
      | C qA =>
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective qA
        refine ⟨algebraMap A B r, curveBlowupQuotEquiv_algebraMap hdim hspan_a r, ?_⟩
        rw [curveBlowupFiberHom_algebraMap hdim hspan_a r, eval₂Hom_C]; rfl
      | add p₁ p₂ ih₁ ih₂ =>
        obtain ⟨t₁, ht₁, hψ₁⟩ := ih₁; obtain ⟨t₂, ht₂, hψ₂⟩ := ih₂
        exact ⟨t₁ + t₂, by rw [mkQ.map_add, eQ.map_add, ht₁, ht₂],
          by rw [ψ.map_add, map_add, hψ₁, hψ₂]⟩
      | mul_X p₁ j ih₁ =>
        obtain ⟨t₁, ht₁, hψ₁⟩ := ih₁
        rw [hj_eq j]
        refine ⟨t₁ * w_B, ?_, ?_⟩
        · rw [mkQ.map_mul, eQ.map_mul, ht₁, curveBlowupQuotEquiv_divBy_z hdim hspan_a]
        · rw [ψ.map_mul, map_mul, hψ₁, curveBlowupFiberHom_divBy_z hdim hspan_a, eval₂Hom_X']
    obtain ⟨t', ht', hψt'⟩ := hlift
    have hdiff : y - t' ∈ Ideal.span {algebraMap A B a} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact eQ.injective (by rw [eQ.map_zero]; change eQ (mkQ (y - t')) = 0
                             rw [mkQ.map_sub, eQ.map_sub, ht', sub_self])
    obtain ⟨c_a, hc_a⟩ := Ideal.mem_span_singleton.mp hdiff
    have hψa : ψ (algebraMap A B a) = 0 := by
      rw [curveBlowupFiberHom_algebraMap hdim hspan_a a,
        (residue_eq_zero_iff _).mpr (hspan_a ▸ Ideal.subset_span (by simp)), map_zero]
    have hψeq : ψ y = ψ t' := by
      rw [← sub_eq_zero, ← ψ.map_sub, hc_a, ψ.map_mul, hψa, zero_mul]
    rw [← hψt', ← hψeq]; exact hy
  have hcoeff_v : ∀ s : {j : Fin 2 // j ≠ 0} →₀ ℕ,
      ∃ r_s : A, py.coeff s = Ideal.Quotient.mk _ (v₀ * r_s) := fun s ↦ by
    have hcs0 : toRes (py.coeff s) = 0 := by
      let n := s ⟨1, by decide⟩
      have hcn := congrArg (fun p : Polynomial (ResidueField A) ↦ p.coeff n) hpy0
      rw [Polynomial.coeff_zero, py.as_sum, map_sum] at hcn
      have hsum_c :
          (∑ x ∈ py.support, (eval₂Hom (Polynomial.C.comp toRes) fun _ ↦ Polynomial.X)
            ((monomial x) (py.coeff x))).coeff n =
          ∑ x ∈ py.support, ((eval₂Hom (Polynomial.C.comp toRes) fun _ ↦ Polynomial.X)
            ((monomial x) (py.coeff x))).coeff n :=
        map_sum (Polynomial.lcoeff (ResidueField A) n)
          (fun x ↦ (eval₂Hom (Polynomial.C.comp toRes) fun _ ↦ Polynomial.X)
            ((monomial x) (py.coeff x))) py.support
      rw [hsum_c] at hcn
      have hterm : ∀ t ∈ py.support,
          ((MvPolynomial.eval₂Hom (Polynomial.C.comp toRes) (fun _ ↦ Polynomial.X))
            (monomial t (py.coeff t))).coeff n =
            if t = s then toRes (py.coeff s) else 0 := fun t _ ↦ by
        rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hprod : ∏ i : {j : Fin 2 // j ≠ 0},
            (Polynomial.X : Polynomial (ResidueField A)) ^ t i =
            Polynomial.X ^ t ⟨1, by decide⟩ := by
          rw [Finset.prod_eq_single ⟨1, by decide⟩]
          · intro j _ hj; exact absurd (hj_eq j) hj
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hprod, RingHom.comp_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hts : t = s
        · subst hts; simp [n]
        · simp only [hts, ↓reduceIte]
          have hne : n ≠ t ⟨1, by decide⟩ := fun heq ↦ hts (by
            ext j; rw [hj_eq j]; exact heq.symm)
          simp [hne]
      rw [Finset.sum_congr rfl hterm] at hcn
      by_cases hs : s ∈ py.support
      · simpa [Finset.sum_ite_eq', hs] using hcn
      · rw [notMem_support_iff.mp hs, map_zero]
    obtain ⟨r_s, hr_s⟩ := Ideal.Quotient.mk_surjective (py.coeff s)
    have hr_m : r_s ∈ maximalIdeal A := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [← hr_s] at hcs0; exact hcs0)
    rw [← hspan_a, Ideal.mem_span_insert] at hr_m
    obtain ⟨c₁, t₁, ht₁, hr_eq⟩ := hr_m
    rw [Ideal.mem_span_pair] at ht₁
    obtain ⟨c₂, c₃, ht₁_eq⟩ := ht₁
    refine ⟨c₂, ?_⟩
    rw [← hr_s, hr_eq, ← ht₁_eq, Ideal.Quotient.eq]
    have hsub : c₁ * a + (c₂ * v₀ + c₃ * z₀) - v₀ * c₂ = c₁ * a + c₃ * z₀ := by ring
    rw [hsub]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  let y₁ : B := ∑ s ∈ py.support,
    algebraMap A B (hcoeff_v s).choose * w_B ^ (s ⟨1, by decide⟩)
  have hsub_a : y - algebraMap A B v₀ * y₁ ∈ Ideal.span {algebraMap A B a} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply eQ.injective
    rw [eQ.map_zero]
    change eQ (mkQ (y - algebraMap A B v₀ * y₁)) = 0
    rw [mkQ.map_sub, mkQ.map_mul, eQ.map_sub, eQ.map_mul, sub_eq_zero]
    have hlhs : eQ (mkQ y) = py := rfl
    rw [hlhs]
    have heq_y1 : eQ (mkQ y₁) =
        ∑ s ∈ py.support,
          eQ (mkQ (algebraMap A B (hcoeff_v s).choose * w_B ^ s ⟨1, by decide⟩)) := by
      dsimp only [y₁]
      let fQ : B →+* MvPolynomial {j : Fin 2 // j ≠ 0} (A ⧸ Ideal.span ({a, z₀} : Set A)) :=
        eQ.toRingHom.comp mkQ
      exact map_sum fQ _ py.support
    rw [heq_y1, Finset.mul_sum]
    conv_lhs => rw [py.as_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mkQ.map_mul, mkQ.map_pow, eQ.map_mul, eQ.map_pow,
      curveBlowupQuotEquiv_algebraMap hdim hspan_a,
      curveBlowupQuotEquiv_algebraMap hdim hspan_a, curveBlowupQuotEquiv_divBy_z hdim hspan_a]
    rw [← mul_assoc, ← C_mul, ← map_mul, ← (hcoeff_v s).choose_spec]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    congr 1
    rw [Finset.prod_eq_single ⟨1, by decide⟩]
    · intro j _ hj; exact absurd (hj_eq j) hj
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton.mp hsub_a
  have hyeq : y = algebraMap A B a * y₂ + algebraMap A B v₀ * y₁ := by linear_combination hy₂
  rw [hyeq]
  have ha_in : algebraMap A B a ∈
      Ideal.span ({algebraMap A B a, algebraMap A B v₀} : Set B) :=
    Ideal.subset_span (Or.inl rfl)
  have hv_in : algebraMap A B v₀ ∈
      Ideal.span ({algebraMap A B a, algebraMap A B v₀} : Set B) :=
    Ideal.subset_span (Or.inr rfl)
  exact add_mem (Ideal.mul_mem_right y₂ _ ha_in) (Ideal.mul_mem_right y₁ _ hv_in)

/-- **Curve blowup drops multiplicity when `dim Dir = 2`**: no regular equimultiple curve blowup
at a 3D regular local ring with `dim Dir = 2` can preserve multiplicity `m ≥ 1`. -/
theorem curveBlowup_not_finrank_directrix_eq_two
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3) (hdim' : ringKrullDim A' = 3)
    {u v z : A} (hspan : Ideal.span {u, v, z} = maximalIdeal A)
    {p : Ideal A} [p.IsPrime] [IsRegularLocalRing (A ⧸ p)]
    (hdim_p : ringKrullDim (A ⧸ p) = 1)
    {m : ℕ} (hm : 1 ≤ m) {f : A} {f' : A'}
    (hf0 : f ≠ 0) (hf_p : f ∈ p ^ m) (hord : ordMax f = m) (hord' : ordMax f' = m)
    {a : A} (ha_p : a ∈ p) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal (p.affineBlowup a (Localization.Away a))}
    [P.IsMaximal] (hP_over : P.comap (algebraMap A
      (p.affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (φ : A →+* A')
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap (p.affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A (p.affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    (hdir2 : Module.finrank (ResidueField A)
      (directrix (initialForm hdim hspan m (hord ▸ mem_maximalIdeal_pow_ordMax hf0))) = 2) :
    False := by
  classical
  obtain ⟨v₀, z₀, hp_eq, hspan_a⟩ :=
    extend_regParam_curve_dim_three hdim hdim_p ha_p ha_2
  subst hp_eq
  let B := (Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a)
  let ψ := curveBlowupFiberHom hdim hspan_a
  have hψ_surj := curveBlowupFiberHom_surjective hdim hspan_a
  have hψ_ker := curveBlowupFiberHom_ker_le hdim hspan_a P hP_over
  have h𝔫_max : (P.map ψ).IsMaximal := isMaximal_map_of_surjective_ker_le hψ_surj hψ_ker
  have h𝔫_ne_bot : P.map ψ ≠ ⊥ := fun hbot ↦ by
    have h0 : (0 : Polynomial (ResidueField A)) ∈ P.map ψ := Ideal.zero_mem _
    have hprime_bot : (⊥ : Ideal (Polynomial (ResidueField A))).IsMaximal := hbot ▸ h𝔫_max
    have : Polynomial.X ∉ (⊥ : Ideal (Polynomial (ResidueField A))) := by
      simp [Polynomial.X_ne_zero]
    have htop := hprime_bot.eq_of_le (Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr
      Polynomial.prime_X).ne_top bot_le
    exact this (htop ▸ Ideal.subset_span rfl)
  obtain ⟨q₀, hq₀_span⟩ := IsPrincipalIdealRing.principal (P.map ψ)
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ h𝔫_ne_bot (by rw [hq₀_span, h0, Ideal.submodule_span_eq,
    Ideal.span_singleton_zero])
  let q : Polynomial (ResidueField A) := Polynomial.C q₀.leadingCoeff⁻¹ * q₀
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₀_ne)
  have hq_span : P.map ψ = Ideal.span {q} := by
    rw [hq₀_span, Ideal.submodule_span_eq]; apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have : q₀ = Polynomial.C q₀.leadingCoeff * q := by
        dsimp only [q]; rw [← mul_assoc, ← Polynomial.C_mul,
          mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₀_ne), map_one, one_mul]
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hq_irr : Irreducible q := by
    have hprime : Prime q := (Ideal.span_singleton_prime hq_monic.ne_zero).mp
      (hq_span ▸ h𝔫_max.isPrime)
    exact hprime.irreducible
  -- Lift monic `q` to monic `Q : Polynomial A`.
  let d := q.natDegree
  let Q : Polynomial A := Polynomial.X ^ d +
    ∑ i ∈ Finset.range d, Polynomial.monomial i (residueSection A (q.coeff i))
  have hQ_map : Q.map (residue A) = q := by
    dsimp only [Q]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hsum_coeff :
        (∑ i ∈ Finset.range d,
          Polynomial.map (residue A) (Polynomial.monomial i (residueSection A (q.coeff i)))).coeff
            n =
        ∑ i ∈ Finset.range d,
          (Polynomial.map (residue A)
            (Polynomial.monomial i (residueSection A (q.coeff i)))).coeff n :=
      map_sum (Polynomial.lcoeff (ResidueField A) n) _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.map_monomial, Polynomial.coeff_monomial, residue_residueSection]
    by_cases hn : n < d
    · simp only [ne_of_lt hn, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [hbn]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · push Not at hn
      rw [Finset.sum_eq_zero (fun b hb ↦ by
        simp [ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hb) hn)]), add_zero]
      by_cases hnd : n = d
      · subst hnd; simpa [d] using hq_monic.coeff_natDegree.symm
      · simp only [hnd, ↓reduceIte]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hQ_monic : Q.Monic := by
    have hlt : (∑ i ∈ Finset.range d,
        Polynomial.monomial i (residueSection A (q.coeff i))).degree <
        (Polynomial.X ^ d : Polynomial A).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr WithBot.coe_ne_bot)]
      intro i hi
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le i _)
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  have hz₀_mem : z₀ ∈ Ideal.span ({a, z₀} : Set A) := Ideal.subset_span (by simp)
  let w_B : B := ⟨divBy z₀ a, Ideal.divBy_mem_affineBlowup hz₀_mem⟩
  let w' : A' := e (algebraMap B (Localization.AtPrime P) w_B)
  let z' : A' := (Q.map φ).eval w'
  have hφz₀ : φ z₀ = φ a * w' := by
    rw [hφ_eq]; simp only [RingHom.comp_apply, w']
    change e (algebraMap B (Localization.AtPrime P) (algebraMap A B z₀)) =
      e (algebraMap B (Localization.AtPrime P) (algebraMap A B a)) *
        e (algebraMap B (Localization.AtPrime P) w_B)
    rw [← map_mul, ← map_mul]
    congr 2; exact Subtype.ext (algebraMap_mul_divBy z₀ a).symm
  have hψQ_eq : ψ ((Q.map (algebraMap A B)).eval w_B) = q := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcomp : ψ.comp (algebraMap A B) = Polynomial.C.comp (residue A) :=
      RingHom.ext fun r ↦ curveBlowupFiberHom_algebraMap hdim hspan_a r
    rw [hcomp, curveBlowupFiberHom_divBy_z hdim hspan_a,
      ← Polynomial.eval₂_map (f := residue A) (g := Polynomial.C), hQ_map, Polynomial.eval₂_C_X]
  have hQ_wB_mem : (Q.map (algebraMap A B)).eval w_B ∈ P := by
    have hmem : ψ ((Q.map (algebraMap A B)).eval w_B) ∈ P.map ψ := by
      rw [hψQ_eq, hq_span]; exact Ideal.subset_span rfl
    rw [← comap_map_of_surjective_ker_le hψ_surj hψ_ker]; exact hmem
  have hspan' : Ideal.span ({φ a, φ v₀, z'} : Set A') = maximalIdeal A' := by
    have hP_eq : P = Ideal.span ({algebraMap A B a, algebraMap A B v₀,
        (Q.map (algebraMap A B)).eval w_B} : Set B) := by
      apply le_antisymm
      · intro x hx
        have hψx : ψ x ∈ Ideal.span {q} := hq_span ▸ Ideal.mem_map_of_mem ψ hx
        rw [Ideal.mem_span_singleton] at hψx
        obtain ⟨r, hr⟩ := hψx
        obtain ⟨b, hb⟩ := hψ_surj r
        have hker : x - b * (Q.map (algebraMap A B)).eval w_B ∈ RingHom.ker ψ := by
          rw [RingHom.mem_ker, map_sub, map_mul, hb, hψQ_eq, hr, mul_comm, sub_self]
        have hker_mem := curveBlowupFiberHom_ker_le_span hdim hspan_a hker
        have hxe : x = (x - b * (Q.map (algebraMap A B)).eval w_B) +
            b * (Q.map (algebraMap A B)).eval w_B := by ring
        rw [hxe]
        exact add_mem
          (Ideal.span_mono (by intro t ht; rcases ht with rfl | rfl <;> simp [B]) hker_mem)
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · rw [Ideal.span_le]; rintro t (rfl | rfl | rfl)
        · change algebraMap A B a ∈ P
          rw [← Ideal.mem_comap, hP_over]; exact hspan_a ▸ Ideal.subset_span (by simp)
        · change algebraMap A B v₀ ∈ P
          rw [← Ideal.mem_comap, hP_over]; exact hspan_a ▸ Ideal.subset_span (by simp)
        · exact hQ_wB_mem
    have hmax_loc : maximalIdeal (Localization.AtPrime P) =
        P.map (algebraMap B (Localization.AtPrime P)) :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)).symm
    have hmap_P : P.map (algebraMap B (Localization.AtPrime P)) =
        (Ideal.span ({algebraMap A B a, algebraMap A B v₀,
          (Q.map (algebraMap A B)).eval w_B} : Set B)).map
          (algebraMap B (Localization.AtPrime P)) :=
      congrArg (Ideal.map (algebraMap B (Localization.AtPrime P))) hP_eq
    rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective, hmax_loc, hmap_P]
    simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    congr 1
    have hev_z' :
        e.toRingHom (algebraMap B (Localization.AtPrime P)
          ((Q.map (algebraMap A B)).eval w_B)) = z' := by
      dsimp only [z', w']
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      congr 1; exact hφ_eq.symm
    rw [hev_z']
    simp [hφ_eq, B]
  have hf_m : f ∈ maximalIdeal A ^ m := hord ▸ mem_maximalIdeal_pow_ordMax hf0
  have hdir2_a : Module.finrank (ResidueField A)
      (directrix (initialForm hdim hspan_a m hf_m)) = 2 := by
    rw [← finrank_directrix_initialForm_eq_of_span_eq hdim hspan hspan_a hf_m]; exact hdir2
  have hnot := notMem_pow_curveBlowup_of_finrank_directrix_eq_two hdim hdim' hspan_a hspan' φ hm
    hQ_monic (hQ_map ▸ hq_irr) rfl rfl hφz₀ rfl (u_f := hu_f.unit) hf_m hf_p
    (by simpa using hf_eq) hdir2_a
  have hf'_0 : f' ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hf_eq
    have hφ_inj : Function.Injective φ := by
      rw [hφ_eq]
      have ha0 : a ≠ 0 := fun h ↦ ha_2 (h ▸ Ideal.zero_mem _)
      have h1 : Function.Injective (algebraMap A (Localization.Away a)) :=
        IsLocalization.injective (Localization.Away a)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
      have _ : IsDomain (Localization.Away a) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
      have _ : IsDomain B := inferInstance
      exact e.injective.comp ((IsLocalization.injective (Localization.AtPrime P)
        P.primeCompl_le_nonZeroDivisors).comp fun x y hxy ↦ h1 (congrArg Subtype.val hxy))
    exact hf0 (hφ_inj (by rw [hf_eq, map_zero]))
  exact hnot (hord' ▸ mem_maximalIdeal_pow_ordMax hf'_0)

end DirectrixObstructions

section ParamTransition

variable {A A' : Type u} [CommRing A] [CommRing A']

/-- Given two regular systems of parameters `(a₀, a₁, a₂)` and `(u₀, u₁, u₂)` of a 3D regular
local ring `S`, there exist `3 × 3` transition matrices `M, N` over `S` expressing each system in
terms of the other, whose reductions modulo `𝔪` are mutual inverses in `GL₃(ResidueField S)`. -/
theorem exists_param_transition_matrices {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3)
    {a₀ a₁ a₂ u₀ u₁ u₂ : S}
    (hspan_a : Ideal.span {a₀, a₁, a₂} = maximalIdeal S)
    (hspan_u : Ideal.span {u₀, u₁, u₂} = maximalIdeal S) :
    ∃ M N : Matrix (Fin 3) (Fin 3) S,
      (∀ i : Fin 3, paramTuple u₀ u₁ u₂ i = ∑ j : Fin 3, M i j * paramTuple a₀ a₁ a₂ j) ∧
      (∀ i : Fin 3, paramTuple a₀ a₁ a₂ i = ∑ j : Fin 3, N i j * paramTuple u₀ u₁ u₂ j) ∧
      (M.map (residue S)) * (N.map (residue S)) = 1 ∧
      (N.map (residue S)) * (M.map (residue S)) = 1 := by
  classical
  have hmem_triple : ∀ {x₀ x₁ x₂ y : S}, y ∈ Ideal.span ({x₀, x₁, x₂} : Set S) →
      ∃ c : Fin 3 → S, y = ∑ j : Fin 3, c j * paramTuple x₀ x₁ x₂ j := fun {x₀ x₁ x₂ y} hy ↦ by
    rw [Ideal.mem_span_insert] at hy
    obtain ⟨c₀, z₁, hz₁, rfl⟩ := hy
    rw [Ideal.mem_span_pair] at hz₁
    obtain ⟨c₁, c₂, rfl⟩ := hz₁
    refine ⟨![c₀, c₁, c₂], ?_⟩
    simp [Fin.sum_univ_three]; ring
  have hM_ex : ∀ i : Fin 3, ∃ c : Fin 3 → S,
      paramTuple u₀ u₁ u₂ i = ∑ j : Fin 3, c j * paramTuple a₀ a₁ a₂ j := fun i ↦
    hmem_triple (hspan_a.symm ▸ hspan_u ▸ Ideal.subset_span (by fin_cases i <;> simp))
  have hN_ex : ∀ i : Fin 3, ∃ c : Fin 3 → S,
      paramTuple a₀ a₁ a₂ i = ∑ j : Fin 3, c j * paramTuple u₀ u₁ u₂ j := fun i ↦
    hmem_triple (hspan_u.symm ▸ hspan_a ▸ Ideal.subset_span (by fin_cases i <;> simp))
  let M : Matrix (Fin 3) (Fin 3) S := fun i j ↦ (hM_ex i).choose j
  let N : Matrix (Fin 3) (Fin 3) S := fun i j ↦ (hN_ex i).choose j
  have hM : ∀ i, paramTuple u₀ u₁ u₂ i = ∑ j, M i j * paramTuple a₀ a₁ a₂ j :=
    fun i ↦ (hM_ex i).choose_spec
  have hN : ∀ i, paramTuple a₀ a₁ a₂ i = ∑ j, N i j * paramTuple u₀ u₁ u₂ j :=
    fun i ↦ (hN_ex i).choose_spec
  have hprod_id : ∀ {x₀ x₁ x₂ : S} (hsp : Ideal.span {x₀, x₁, x₂} = maximalIdeal S)
      (T : Matrix (Fin 3) (Fin 3) S),
      (∀ i, paramTuple x₀ x₁ x₂ i = ∑ k, T i k * paramTuple x₀ x₁ x₂ k) →
      T.map (residue S) = 1 := fun {x₀ x₁ x₂} hsp T hT ↦ by
    ext i k
    have hx_m : paramTuple x₀ x₁ x₂ i ∈ maximalIdeal S ^ 1 := by
      rw [pow_one, ← hsp]; exact Ideal.subset_span (by fin_cases i <;> simp)
    let P₁ : MvPolynomial (Fin 3) S := X i
    let P₂ : MvPolynomial (Fin 3) S := ∑ j : Fin 3, C (T i j) * X j
    have hP₂_hom : P₂.IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun j _ ↦ by
        simpa using (isHomogeneous_C (Fin 3) (T i j)).mul (isHomogeneous_X S j)
    have h1 := initialForm_eq_of_sub_eval_mem hdim hsp hx_m (isHomogeneous_X S i)
      (by simp)
    have h2 := initialForm_eq_of_sub_eval_mem hdim hsp hx_m hP₂_hom (by
      rw [map_sum]; simp only [map_mul, eval_C, eval_X, ← hT i, sub_self]; exact Ideal.zero_mem _)
    have heq : MvPolynomial.map (residue S) P₂ = MvPolynomial.map (residue S) P₁ :=
      h2.symm.trans h1
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) (ResidueField S) ↦
      p.coeff (Finsupp.single k 1)) heq
    simp only [P₁, P₂, map_sum, map_mul, map_C, map_X, coeff_sum, coeff_C_mul,
      MvPolynomial.coeff_X] at hcoeff
    have hsum : ∑ j : Fin 3, residue S (T i j) * (if Finsupp.single j 1 = Finsupp.single k 1
        then (1 : ResidueField S) else 0) = residue S (T i k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single k 1 :=
          fun h ↦ hjk ((Finsupp.single_left_injective (by decide : 1 ≠ 0)) h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum] at hcoeff
    rw [Matrix.map_apply, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik; simpa using hcoeff
    · have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single k 1 :=
        fun h ↦ hik ((Finsupp.single_left_injective (by decide : 1 ≠ 0)) h)
      simpa [hik, hne] using hcoeff
  have hMN : (M.map (residue S)) * (N.map (residue S)) = 1 := by
    have hmul : (M * N).map (residue S) = M.map (residue S) * N.map (residue S) :=
      Matrix.map_mul
    rw [← hmul]
    refine hprod_id hspan_u (M * N) fun i ↦ ?_
    rw [hM i]
    simp_rw [hN, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hNM : (N.map (residue S)) * (M.map (residue S)) = 1 := by
    have hmul : (N * M).map (residue S) = N.map (residue S) * M.map (residue S) :=
      Matrix.map_mul
    rw [← hmul]
    refine hprod_id hspan_a (N * M) fun i ↦ ?_
    rw [hN i]
    simp_rw [hM, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  exact ⟨M, N, hM, hN, hMN, hNM⟩

theorem initialForm_change_of_vars {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3)
    {a₀ a₁ a₂ u₀ u₁ u₂ : S}
    (hspan_a : Ideal.span {a₀, a₁, a₂} = maximalIdeal S)
    (hspan_u : Ideal.span {u₀, u₁, u₂} = maximalIdeal S)
    (M : Matrix (Fin 3) (Fin 3) S)
    (hM : ∀ i, paramTuple u₀ u₁ u₂ i = ∑ j, M i j * paramTuple a₀ a₁ a₂ j)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m) :
    initialForm hdim hspan_a m hf =
      aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (residue S (M i j)) * X j)
        (initialForm hdim hspan_u m hf) := by
  classical
  let F := initialForm hdim hspan_u m hf
  have hF_hom : F.IsHomogeneous m := initialForm_isHomogeneous hdim hspan_u m hf
  let P : MvPolynomial (Fin 3) S :=
    ∑ s ∈ F.support, monomial s (residueSection S (F.coeff s))
  have hP_hom : P.IsHomogeneous m := IsHomogeneous.sum _ _ _ fun s hs ↦
    isHomogeneous_monomial (R := S) _ (by
      rw [Finsupp.degree_eq_weight_one]; exact hF_hom (mem_support_iff.mp hs))
  have hP_map : MvPolynomial.map (residue S) P = F := by
    dsimp only [P]; rw [map_sum]; conv_rhs => rw [F.as_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_monomial, residue_residueSection]
  have hsub := sub_eval_lift_mem_pow_succ hdim hspan_u hf hP_hom hP_map
  let Q : MvPolynomial (Fin 3) S :=
    aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (M i j) * X j) P
  have hQ_eval : eval (paramTuple a₀ a₁ a₂) Q = eval (paramTuple u₀ u₁ u₂) P := by
    dsimp only [Q]
    have hcomp : (eval (paramTuple a₀ a₁ a₂)).comp
        (aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (M i j) * X j)).toRingHom =
        eval (paramTuple u₀ u₁ u₂) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp [hM i]
    exact RingHom.congr_fun hcomp P
  have hQ_hom : Q.IsHomogeneous m := by
    dsimp only [Q]; rw [P.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    have hs_deg : s 0 + s 1 + s 2 = m := by
      have h1 := hP_hom (mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h1
      simpa using h1
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    have hlin : ∀ i : Fin 3, (∑ j : Fin 3, C (M i j) * X j).IsHomogeneous 1 := fun i ↦
      IsHomogeneous.sum _ _ _ fun j _ ↦ by
        simpa using (isHomogeneous_C (Fin 3) (M i j)).mul (isHomogeneous_X S j)
    have h0 := (hlin 0).pow (s 0); have h1 := (hlin 1).pow (s 1); have h2 := (hlin 2).pow (s 2)
    rw [one_mul] at h0 h1 h2
    have hprod := ((h0.mul h1).mul h2)
    rw [hs_deg] at hprod
    simpa [algebraMap_eq] using (isHomogeneous_C (Fin 3) (P.coeff s)).mul hprod
  have hQ_map : MvPolynomial.map (residue S) Q =
      aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (residue S (M i j)) * X j) F := by
    rw [← hP_map]; dsimp only [Q]
    have hcomp : (MvPolynomial.map (residue S)).comp
        (aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (M i j) * X j)).toRingHom =
        (aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (residue S (M i j)) * X j)).toRingHom.comp
          (MvPolynomial.map (residue S)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    exact RingHom.congr_fun hcomp P
  rw [initialForm_eq_of_sub_eval_mem hdim hspan_a hf hQ_hom (by rw [hQ_eval]; exact hsub), hQ_map]


end ParamTransition

end AlgebraicGeometry
