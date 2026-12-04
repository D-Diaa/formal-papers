/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.DeRhamGalois

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.AlgebraicClosure
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# The Ax–Sen–Tate Theorem for $\mathbb{C}_p$

Proves the Ax–Sen–Tate theorem ($\mathbb{C}_p^{G_L} = \widehat{L}$ for every intermediate field
$L \subseteq \overline{\mathbb{Q}}_p$, and in particular $\mathbb{C}_p^{G_{\mathbb{Q}_p}} =
\mathbb{Q}_p$) via Ax's Hasse-derivative distance bound (J. Ax, *J. Algebra* **15**, 1970).

All results are proved unconditionally under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`).
-/

public section

noncomputable section

open Polynomial TauCeti
open scoped IntermediateField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding

section AxSenTate

variable (p : ℕ) [hp : Fact p.Prime]

private lemma digits_sum_add_mul_pow {k r q : ℕ} (hr : r < p ^ k) (hq : q < p) :
    (p.digits (r + p ^ k * q)).sum = (p.digits r).sum + q := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp only [pow_zero, one_mul, zero_add, Nat.digits_zero, List.sum_nil, zero_add]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [Nat.digits_of_lt p q hq0 hq]; simp
  | succ k ih =>
    have hp1 : 1 < p := hp.out.one_lt
    have hp0 : 0 < p := hp.out.pos
    rcases eq_or_ne (r + p ^ (k + 1) * q) 0 with h0 | hne
    · have hr0 : r = 0 := by omega
      have hq0 : q = 0 := by
        have hpk : 0 < p ^ (k + 1) := pow_pos hp0 _
        nlinarith
      simp [hr0, hq0]
    · have hmod : (r + p ^ (k + 1) * q) % p = r % p := by
        rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
      have hdiv : (r + p ^ (k + 1) * q) / p = r / p + p ^ k * q := by
        rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ hp0]
      have hrd : r / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]; exact hr
      rw [Nat.digits_def' hp1 (Nat.pos_of_ne_zero hne), List.sum_cons, hmod, hdiv, ih hrd]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · conv_rhs => rw [Nat.digits_def' hp1 (Nat.pos_of_ne_zero hr0), List.sum_cons]
        ring

private lemma digits_sum_prime_pow (k : ℕ) : (p.digits (p ^ k)).sum = 1 := by
  have := digits_sum_add_mul_pow p (k := k) (r := 0) (q := 1) (pow_pos hp.out.pos k) hp.out.one_lt
  simpa using this

private lemma multiplicity_choose_pow_of_lt {d k : ℕ} (h1 : p ^ k < d) (h2 : d < p ^ (k + 1)) :
    multiplicity p (d.choose (p ^ k)) = 0 := by
  have hle : p ^ k ≤ d := h1.le
  have hkum := sub_one_mul_multiplicity_choose_eq_sub_sum_digits (p := p) hle
  let q : ℕ := d / p ^ k
  let r : ℕ := d % p ^ k
  have hpk : 0 < p ^ k := pow_pos hp.out.pos k
  have hr : r < p ^ k := Nat.mod_lt d hpk
  have hq_pos : 1 ≤ q := Nat.div_pos hle hpk
  have hq_lt : q < p := by
    rw [Nat.div_lt_iff_lt_mul hpk, ← pow_succ']; exact h2
  have hd_eq : d = r + p ^ k * q := by
    rw [add_comm]; exact (Nat.div_add_mod d (p ^ k)).symm
  have hd_sub : d - p ^ k = r + p ^ k * (q - 1) := by
    have hmul : p ^ k * q = p ^ k * (q - 1) + p ^ k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
    omega
  have hs1 : (p.digits d).sum = (p.digits r).sum + q := by
    rw [hd_eq]; exact digits_sum_add_mul_pow p hr hq_lt
  have hs2 : (p.digits (d - p ^ k)).sum = (p.digits r).sum + (q - 1) := by
    rw [hd_sub]; exact digits_sum_add_mul_pow p hr (by omega)
  rw [digits_sum_prime_pow, hs1, hs2] at hkum
  have hzero : (p - 1) * multiplicity p (d.choose (p ^ k)) = 0 := by omega
  have hp1 : p - 1 ≠ 0 := by have := hp.out.one_lt; omega
  exact (mul_eq_zero.mp hzero).resolve_left hp1

private lemma multiplicity_choose_prime_pow_pred {k : ℕ} (hk : 1 ≤ k) :
    multiplicity p ((p ^ k).choose (p ^ (k - 1))) = 1 := by
  have hle : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos (Nat.sub_le k 1)
  have hkum := sub_one_mul_multiplicity_choose_eq_sub_sum_digits (p := p) hle
  have hsub : p ^ k - p ^ (k - 1) = 0 + p ^ (k - 1) * (p - 1) := by
    have h1 : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have h2 : p ^ (k - 1) * p = p ^ (k - 1) * (p - 1) + p ^ (k - 1) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hp.out.pos]
    omega
  have hs : (p.digits (p ^ k - p ^ (k - 1))).sum = p - 1 := by
    rw [hsub, digits_sum_add_mul_pow p (pow_pos hp.out.pos _) (by have := hp.out.one_lt; omega)]
    simp
  rw [digits_sum_prime_pow, digits_sum_prime_pow, hs] at hkum
  have h1 : (p - 1) * multiplicity p ((p ^ k).choose (p ^ (k - 1))) = (p - 1) * 1 := by omega
  have hp1 : 0 < p - 1 := by have := hp.out.one_lt; omega
  exact Nat.eq_of_mul_eq_mul_left hp1 h1

private lemma padic_norm_natCast_eq_zpow_multiplicity {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(multiplicity p n : ℤ)) := by
  let e : ℕ := multiplicity p n
  have hfin : FiniteMultiplicity p n :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one, Nat.pos_of_ne_zero hn⟩
  rcases pow_multiplicity_dvd p n with ⟨u, hu⟩
  have hu_ndvd : ¬ p ∣ u := fun ⟨v, hv⟩ ↦ by
    have hle := hfin.le_multiplicity_of_pow_dvd (k := e + 1) ⟨v, by rw [hu, hv, pow_succ]; ring⟩
    omega
  have hu_norm : ‖(u : ℚ_[p])‖ = 1 := by
    have hle : ‖(u : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have hnot_lt : ¬ ‖(u : ℤ_[p])‖ < 1 := fun hlt ↦ by
      have hdvd : (p : ℤ_[p]) ∣ (u : ℤ_[p]) := (PadicInt.norm_lt_one_iff_dvd (u : ℤ_[p])).mp hlt
      have hz0 : (u : ZMod p) = 0 := by
        have h1 : PadicInt.toZMod (u : ℤ_[p]) = 0 := by
          rcases hdvd with ⟨c, hc⟩
          rw [hc, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
        simpa [map_natCast] using h1
      exact hu_ndvd ((ZMod.natCast_eq_zero_iff u p).mp hz0)
    have heq : ‖(u : ℤ_[p])‖ = 1 := le_antisymm hle (not_lt.mp hnot_lt)
    simpa [PadicInt.norm_def] using heq
  have hn_cast : (n : ℚ_[p]) = (p : ℚ_[p]) ^ e * (u : ℚ_[p]) := by exact_mod_cast hu
  rw [hn_cast, norm_mul, norm_pow, Padic.norm_p, hu_norm, mul_one, inv_pow, ← zpow_natCast,
    ← zpow_neg]

private lemma norm_coeff_prod_X_add_C_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Multiset K) {δ : ℝ} (hδ : 0 ≤ δ) (hs : ∀ r ∈ s, ‖r‖ ≤ δ) (m : ℕ) :
    ‖((s.map (fun r ↦ X + C r)).prod).coeff m‖ ≤ if m ≤ s.card then δ ^ (s.card - m) else 0 := by
  induction s using Multiset.induction_on generalizing m with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, coeff_one]
    rcases m with _ | m
    · simp
    · simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have ha : ‖a‖ ≤ δ := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, ‖r‖ ≤ δ := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    set P : K[X] := (t.map (fun r ↦ X + C r)).prod
    have hcoeff : ((X + C a) * P).coeff m =
        (if m = 0 then 0 else P.coeff (m - 1)) + a * P.coeff m := by
      rw [add_mul, coeff_add, coeff_C_mul]
      rcases m with _ | m <;> simp
    rw [hcoeff]
    by_cases hm : m ≤ t.card + 1
    · simp only [hm, ↓reduceIte]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rcases m with _ | m
        · simp [pow_nonneg hδ]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          have hm' : m ≤ t.card := by omega
          have h1 := ih ht m
          simp only [hm', ↓reduceIte] at h1
          have hexp : t.card - m = t.card + 1 - (m + 1) := by omega
          rwa [← hexp]
      · rw [norm_mul]
        by_cases hmt : m ≤ t.card
        · have h1 := ih ht m
          simp only [hmt, ↓reduceIte] at h1
          have hexp : t.card + 1 - m = (t.card - m) + 1 := by omega
          rw [hexp, pow_succ']
          exact mul_le_mul ha h1 (norm_nonneg _) hδ
        · have h1 := ih ht m
          simp only [hmt, ↓reduceIte] at h1
          have h0 : ‖P.coeff m‖ = 0 := le_antisymm h1 (norm_nonneg _)
          rw [h0, mul_zero]
          exact pow_nonneg hδ _
    · simp only [hm, ↓reduceIte]
      have hgt1 : ¬ m ≤ t.card := by omega
      have h1 := ih ht m
      simp only [hgt1, ↓reduceIte] at h1
      have h0 : P.coeff m = 0 := norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
      have h2 : (if m = 0 then 0 else P.coeff (m - 1)) = 0 := by
        rcases m with _ | m
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hgt2 : ¬ m ≤ t.card := by omega
          have h3 := ih ht m
          simp only [hgt2, ↓reduceIte] at h3
          exact norm_eq_zero.mp (le_antisymm h3 (norm_nonneg _))
      rw [h0, mul_zero, h2, add_zero, norm_zero]

private lemma exists_root_hasseDeriv_norm_le
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (α : PadicAlgCl p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgal : ∀ σ : Gal(AlgebraicClosure ℚ_[p]/L), ‖σ α - α‖ ≤ δ)
    {m : ℕ} (_hm0 : 0 < m) (hmd : m < (minpoly L α).natDegree) :
    ∃ β : PadicAlgCl p,
      (minpoly L β).natDegree ≤ (minpoly L α).natDegree - m ∧
      ‖α - β‖ ≤
        ((p : ℝ) ^ ((multiplicity p ((minpoly L α).natDegree.choose m) : ℝ) /
          (((minpoly L α).natDegree - m : ℕ) : ℝ))) * δ := by
  let f : L[X] := minpoly L α
  let d : ℕ := f.natDegree
  have hα_int : IsIntegral L α := Algebra.IsIntegral.isIntegral α
  have hf_mon : f.Monic := minpoly.monic hα_int
  have hf_irr : Irreducible f := minpoly.irreducible hα_int
  let ι : L →+* PadicAlgCl p := algebraMap L (PadicAlgCl p)
  have hf_map_mon : (f.map ι).Monic := hf_mon.map ι
  have hf_splits : (f.map ι).Splits := IsAlgClosed.splits (f.map ι)
  let s : Multiset (PadicAlgCl p) := (f.map ι).roots
  have hs_card : s.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hf_splits,
      Polynomial.natDegree_map_eq_of_injective ι.injective]
  have hf_prod : f.map ι = (s.map (fun r ↦ X - C r)).prod :=
    hf_splits.eq_prod_roots_of_monic hf_map_mon
  have hs_bound : ∀ r ∈ s, ‖α - r‖ ≤ δ := fun r hr ↦ by
    have hroot : Polynomial.IsRoot (f.map ι) r := (Polynomial.mem_roots hf_map_mon.ne_zero).mp hr
    have haev : Polynomial.aeval r f = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hmin : minpoly L r = f :=
      (minpoly.eq_of_irreducible_of_monic hf_irr haev hf_mon).symm
    let pbα := IntermediateField.adjoin.powerBasis hα_int
    let pbr := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := L) r)
    have hmin_pb : minpoly L pbα.gen = minpoly L pbr.gen := by
      rw [← minpoly.algHom_eq L⟮α⟯.val L⟮α⟯.val.injective,
        ← minpoly.algHom_eq L⟮r⟯.val L⟮r⟯.val.injective]
      change minpoly L α = minpoly L r
      exact hmin.symm
    let e1 : L⟮α⟯ ≃ₐ[L] L⟮r⟯ := pbα.equivOfMinpoly pbr hmin_pb
    have he1_α : (e1 ⟨α, IntermediateField.mem_adjoin_simple_self L α⟩ : PadicAlgCl p) = r :=
      congrArg Subtype.val (PowerBasis.equivOfMinpoly_gen pbα pbr hmin_pb)
    have _ : Normal L (AlgebraicClosure ℚ_[p]) :=
      Normal.tower_top_of_normal ℚ_[p] L (AlgebraicClosure ℚ_[p])
    let σ : Gal(AlgebraicClosure ℚ_[p]/L) := e1.liftNormal (AlgebraicClosure ℚ_[p])
    have hσα : σ α = r := by
      have h1 := e1.liftNormal_commutes (AlgebraicClosure ℚ_[p])
        ⟨α, IntermediateField.mem_adjoin_simple_self L α⟩
      simpa [he1_α] using h1
    rw [← hσα, norm_sub_rev]
    exact hgal σ
  let h : L[X] := Polynomial.hasseDeriv m f
  have h_coeff : ∀ n, h.coeff n = ((n + m).choose m : L) * f.coeff (n + m) :=
    fun n ↦ Polynomial.hasseDeriv_coeff m f n
  have h_deg : h.natDegree = d - m := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [h_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · rw [h_coeff, Nat.sub_add_cancel hmd.le]
      have hlc : f.coeff d = 1 := hf_mon.coeff_natDegree
      rw [hlc, mul_one]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos hmd.le).ne'
  have h_lc : h.leadingCoeff = (d.choose m : L) := by
    rw [Polynomial.leadingCoeff, h_deg, h_coeff, Nat.sub_add_cancel hmd.le,
      hf_mon.coeff_natDegree, mul_one]
  have h_ne : h ≠ 0 := by
    intro h0
    have := h_lc; rw [h0, Polynomial.leadingCoeff_zero] at this
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hmd.le).ne' this.symm
  have h_eval_bound : ‖(h.map ι).eval α‖ ≤ δ ^ (d - m) := by
    have h1 : (h.map ι).eval α = (Polynomial.taylor α (f.map ι)).coeff m := by
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map]
    rw [h1, hf_prod]
    have htay : Polynomial.taylor α ((s.map (fun r ↦ X - C r)).prod) =
        (s.map (fun r ↦ X + C (α - r))).prod := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.taylor_mul, ih, Multiset.map_cons,
          Multiset.prod_cons]
        congr 1
        rw [Polynomial.taylor_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
          map_sub]
        ring
    rw [htay]
    have hb := norm_coeff_prod_X_add_C_le (s.map (fun r ↦ α - r)) hδ (by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact hs_bound r hr) m
    have hmap : ((s.map (fun r ↦ α - r)).map (fun r ↦ X + C r)) =
        s.map (fun r ↦ X + C (α - r)) := by simp [Multiset.map_map]
    rw [hmap, Multiset.card_map, hs_card] at hb
    have hmd' : m ≤ d := hmd.le
    simpa [hmd'] using hb
  let hm_poly : (PadicAlgCl p)[X] := h.map ι
  have hmp_ne : hm_poly ≠ 0 := Polynomial.map_ne_zero h_ne
  have hmp_deg : hm_poly.natDegree = d - m := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective, h_deg]
  have hmp_lc : hm_poly.leadingCoeff = (d.choose m : PadicAlgCl p) := by
    rw [Polynomial.leadingCoeff_map_of_injective ι.injective, h_lc, map_natCast]
  have hmp_splits : hm_poly.Splits := IsAlgClosed.splits hm_poly
  let sh : Multiset (PadicAlgCl p) := hm_poly.roots
  have hsh_card : sh.card = d - m := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hmp_splits, hmp_deg]
  have hsh_ne : sh ≠ 0 := fun h0 ↦ by
    have hmd' : m < d := hmd
    have : d - m = 0 := by rw [← hsh_card, h0, Multiset.card_zero]
    omega
  have hmp_prod : hm_poly = C hm_poly.leadingCoeff * (sh.map (fun r ↦ X - C r)).prod :=
    hmp_splits.eq_prod_roots
  have hprod_eval :
      ‖(d.choose m : PadicAlgCl p)‖ * (sh.map (fun r ↦ ‖α - r‖)).prod ≤ δ ^ (d - m) := by
    have hev : hm_poly.eval α = (d.choose m : PadicAlgCl p) * (sh.map (fun r ↦ α - r)).prod := by
      conv_lhs => rw [hmp_prod]
      rw [Polynomial.eval_mul, Polynomial.eval_C, hmp_lc, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      congr 1; simp
    have hnorm_mprod : ∀ t : Multiset (PadicAlgCl p), ‖t.prod‖ = (t.map norm).prod := fun t ↦ by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
    have hnorm : ‖hm_poly.eval α‖ =
        ‖(d.choose m : PadicAlgCl p)‖ * (sh.map (fun r ↦ ‖α - r‖)).prod := by
      rw [hev, norm_mul, hnorm_mprod, Multiset.map_map]
      rfl
    exact hnorm ▸ h_eval_bound
  have hmin_ex : ∃ β ∈ sh, ∀ r ∈ sh, ‖α - β‖ ≤ ‖α - r‖ := by
    classical
    obtain ⟨β, hβ, hmin⟩ := Finset.exists_min_image sh.toFinset (fun r ↦ ‖α - r‖)
      (by
        rcases Multiset.exists_mem_of_ne_zero hsh_ne with ⟨r, hr⟩
        exact ⟨r, Multiset.mem_toFinset.mpr hr⟩)
    exact ⟨β, Multiset.mem_toFinset.mp hβ, fun r hr ↦ hmin r (Multiset.mem_toFinset.mpr hr)⟩
  obtain ⟨β, hβ_mem, hβ_min⟩ := hmin_ex
  have hpow_le : ‖α - β‖ ^ (d - m) ≤ (sh.map (fun r ↦ ‖α - r‖)).prod := by
    have h1 : ∀ t : Multiset (PadicAlgCl p), (∀ r ∈ t, ‖α - β‖ ≤ ‖α - r‖) →
        ‖α - β‖ ^ t.card ≤ (t.map (fun r ↦ ‖α - r‖)).prod := fun t ↦ by
      induction t using Multiset.induction_on with
      | empty => intro _; simp
      | cons a u ih =>
        intro hu
        rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        exact mul_le_mul (hu a (Multiset.mem_cons_self a u))
          (ih fun r hr ↦ hu r (Multiset.mem_cons_of_mem hr))
          (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    rw [← hsh_card]
    exact h1 sh hβ_min
  have hch_norm : ‖(d.choose m : PadicAlgCl p)‖ =
      (p : ℝ) ^ (-(multiplicity p (d.choose m) : ℤ)) := by
    have h1 : (d.choose m : PadicAlgCl p) =
        algebraMap ℚ_[p] (PadicAlgCl p) (d.choose m : ℚ_[p]) := by
      simp
    rw [h1, ← PadicComplex.norm_extends, PadicComplex.coe_eq,
      ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], norm_algebraMap']
    exact padic_norm_natCast_eq_zpow_multiplicity p (Nat.choose_pos hmd.le).ne'
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hdm_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmd)
  have hpow_bound : ‖α - β‖ ^ (d - m) ≤
      (p : ℝ) ^ (multiplicity p (d.choose m) : ℤ) * δ ^ (d - m) := by
    have hmul :
        (p : ℝ) ^ (-(multiplicity p (d.choose m) : ℤ)) * ‖α - β‖ ^ (d - m) ≤ δ ^ (d - m) := by
      calc (p : ℝ) ^ (-(multiplicity p (d.choose m) : ℤ)) * ‖α - β‖ ^ (d - m)
          ≤ ‖(d.choose m : PadicAlgCl p)‖ * (sh.map (fun r ↦ ‖α - r‖)).prod := by
            rw [hch_norm]; exact mul_le_mul_of_nonneg_left hpow_le (zpow_nonneg hp_pos.le _)
        _ ≤ δ ^ (d - m) := hprod_eval
    have hmul2 := mul_le_mul_of_nonneg_left hmul
      (zpow_nonneg hp_pos.le (multiplicity p (d.choose m) : ℤ))
    rwa [← mul_assoc, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero, one_mul] at hmul2
  refine ⟨β, ?_, ?_⟩
  · have hroot : Polynomial.IsRoot hm_poly β := (Polynomial.mem_roots hmp_ne).mp hβ_mem
    have haev : Polynomial.aeval β h = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd L β haev) h_ne).trans h_deg.le
  · have hinv_pos : 0 ≤ (((d - m : ℕ) : ℝ)⁻¹) := inv_nonneg.mpr hdm_pos.le
    have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_bound hinv_pos
    rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (Nat.sub_pos_of_lt hmd).ne',
      Real.mul_rpow (zpow_nonneg hp_pos.le _) (pow_nonneg hδ _),
      Real.pow_rpow_inv_natCast hδ (Nat.sub_pos_of_lt hmd).ne',
      ← Real.rpow_intCast (p : ℝ), ← Real.rpow_mul hp_pos.le, Int.cast_natCast,
      ← div_eq_mul_inv] at hrpow
    exact hrpow

private def axConst (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (p : ℝ) ^ (1 / (((p : ℝ) - 1) * (p : ℝ) ^ j))

private lemma one_le_axConst (k : ℕ) : 1 ≤ axConst p k := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  rw [axConst, ← Real.rpow_sum_of_pos (by linarith)]
  exact Real.one_le_rpow hp1.le (Finset.sum_nonneg fun j _ ↦
    div_nonneg zero_le_one (mul_nonneg (by linarith) (pow_nonneg (by linarith) j)))

private lemma axConst_mono {k l : ℕ} (hkl : k ≤ l) : axConst p k ≤ axConst p l := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  rw [axConst, axConst, ← Real.rpow_sum_of_pos (by linarith), ← Real.rpow_sum_of_pos (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hp1.le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hkl) fun j _ _ ↦
      div_nonneg zero_le_one (mul_nonneg (by linarith) (pow_nonneg (by linarith) j)))

private lemma axConst_le_uniform (k : ℕ) :
    axConst p k ≤ (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hprod : axConst p k =
      (p : ℝ) ^ (∑ j ∈ Finset.range k, (1 / (((p : ℝ) - 1) * (p : ℝ) ^ j))) := by
    rw [axConst, ← Real.rpow_sum_of_pos hp_pos]
  rw [hprod]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  have hsum : ∑ j ∈ Finset.range k, (1 / (((p : ℝ) - 1) * (p : ℝ) ^ j)) =
      ((p : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range k, ((p : ℝ)⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inv_pow, one_div, mul_inv]
  rw [hsum, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hp1))]
  have hsub_neg : (p : ℝ)⁻¹ - 1 < 0 := sub_neg.mpr (inv_lt_one_of_one_lt₀ hp1)
  have hgeom_le : ((p : ℝ)⁻¹ ^ k - 1) / ((p : ℝ)⁻¹ - 1) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    have h1 : ((p : ℝ)⁻¹ ^ k - 1) / ((p : ℝ)⁻¹ - 1) =
        (1 - (p : ℝ)⁻¹ ^ k) / (1 - (p : ℝ)⁻¹) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have h2 : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
    rw [h1, h2, div_div_eq_mul_div, mul_comm (1 - (p : ℝ)⁻¹ ^ k) (p : ℝ)]
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have hnn : 0 ≤ (p : ℝ)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hp_pos.le) k
    nlinarith
  have hpos : 0 ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ((p : ℝ) - 1)⁻¹ * (((p : ℝ)⁻¹ ^ k - 1) / ((p : ℝ)⁻¹ - 1))
      ≤ ((p : ℝ) - 1)⁻¹ * ((p : ℝ) / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_left hgeom_le hpos
    _ = (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by rw [inv_mul_eq_div, div_div, sq]

/-- **Ax's distance inequality** (Ax 1970): for any intermediate field
$L \subseteq \overline{\mathbb{Q}}_p$ and any $\alpha \in \overline{\mathbb{Q}}_p$,
$\mathrm{dist}(\alpha, L) \le p^{p/(p-1)^2} \sup_{\sigma \in G_L} \|\sigma(\alpha) - \alpha\|$. -/
theorem ax_distance_bound (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (α : PadicAlgCl p)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgal : ∀ σ : Gal(AlgebraicClosure ℚ_[p]/L), ‖σ α - α‖ ≤ δ) :
    ∃ c : L, ‖α - c‖ ≤ (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δ := by
  have hmain : ∀ (d : ℕ) (x : PadicAlgCl p) (δx : ℝ),
      (minpoly L x).natDegree = d → 0 ≤ δx →
      (∀ σ : Gal(AlgebraicClosure ℚ_[p]/L), ‖σ x - x‖ ≤ δx) →
      ∃ c : L, ‖x - c‖ ≤ axConst p (Nat.log p d) * δx := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x δx hd hδx hgalx
      have hd_pos : 1 ≤ d := by
        rw [← hd]; exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
      rcases eq_or_lt_of_le hd_pos with rfl | hd_gt1
      · have hxL : x ∈ L := by
          have hdeg : (minpoly L x).natDegree = 1 := hd
          have h1 : (minpoly L x) = X - C (-(minpoly L x).coeff 0) := by
            have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := L) x)
            have hle : (minpoly L x).degree ≤ 1 := by
              rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; exact le_rfl
            have hlin := Polynomial.eq_X_add_C_of_degree_le_one hle
            rw [show (minpoly L x).coeff 1 = 1 by rw [← hdeg, hmon.coeff_natDegree],
              map_one, one_mul] at hlin
            rw [map_neg, sub_neg_eq_add]
            exact hlin
          have hroot : Polynomial.aeval x (minpoly L x) = 0 := minpoly.aeval L x
          rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hroot
          rw [hroot]; exact (-(minpoly L x).coeff 0).2
        refine ⟨⟨x, hxL⟩, ?_⟩
        simp only [sub_self, norm_zero]
        exact mul_nonneg (le_trans zero_le_one (one_le_axConst p _)) hδx
      · let k : ℕ := Nat.log p d
        have hpk_le : p ^ k ≤ d := Nat.pow_log_le_self p (by omega)
        have hd_lt : d < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp.out.one_lt d
        rcases eq_or_lt_of_le hpk_le with hpk_eq | hpk_lt
        · have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            rw [this, pow_zero] at hpk_eq; omega
          have hm0 : 0 < p ^ (k - 1) := pow_pos hp.out.pos _
          have hmd : p ^ (k - 1) < (minpoly L x).natDegree := by
            rw [hd, ← hpk_eq]
            exact Nat.pow_lt_pow_right hp.out.one_lt (by omega)
          obtain ⟨β, hβ_deg, hβ_norm⟩ := exists_root_hasseDeriv_norm_le p L x hδx hgalx hm0 hmd
          rw [hd] at hβ_deg hβ_norm
          rw [← hpk_eq, multiplicity_choose_prime_pow_pred p hk1] at hβ_norm
          have hsub_eq : p ^ k - p ^ (k - 1) = (p - 1) * p ^ (k - 1) := by
            have h1 : p ^ k = p * p ^ (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
            have h2 : p * p ^ (k - 1) = (p - 1) * p ^ (k - 1) + p ^ (k - 1) := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.out.pos]
            omega
          let ρ : ℝ := (p : ℝ) ^ (1 / (((p : ℝ) - 1) * (p : ℝ) ^ (k - 1)))
          have hρ_ge1 : 1 ≤ ρ := by
            have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
            refine Real.one_le_rpow hp1.le (div_nonneg zero_le_one ?_)
            exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
          have hxβ : ‖x - β‖ ≤ ρ * δx := by
            have hcast : (((p ^ k - p ^ (k - 1) : ℕ) : ℝ)) = ((p : ℝ) - 1) * (p : ℝ) ^ (k - 1) := by
              rw [hsub_eq, Nat.cast_mul, Nat.cast_sub hp.out.pos, Nat.cast_one, Nat.cast_pow]
            simpa [ρ, hcast] using hβ_norm
          have hgalβ : ∀ σ : Gal(AlgebraicClosure ℚ_[p]/L), ‖σ β - β‖ ≤ ρ * δx := fun σ ↦ by
            have hdecomp : σ β - β = (σ β - σ x) + ((σ x - x) + (x - β)) := by ring
            rw [hdecomp]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
              ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hxβ)))
            · rw [← map_sub]
              let σ0 : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] :=
                σ.restrictScalars ℚ_[p]
              have hiso : ‖σ (β - x)‖ = ‖β - x‖ := AlgEquiv.norm_apply σ0 (β - x)
              rw [hiso, norm_sub_rev]; exact hxβ
            · exact (hgalx σ).trans (le_mul_of_one_le_left hδx hρ_ge1)
          have hβ_lt_d : (minpoly L β).natDegree < d := by omega
          have hlog_le : Nat.log p (minpoly L β).natDegree ≤ k - 1 := by
            have hlt : (minpoly L β).natDegree < p ^ k := hpk_eq ▸ hβ_lt_d
            have hposβ : 0 < (minpoly L β).natDegree :=
              minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral β)
            have h1 : Nat.log p (minpoly L β).natDegree < k :=
              (Nat.log_lt_iff_lt_pow hp.out.one_lt hposβ.ne').mpr hlt
            omega
          obtain ⟨c, hc⟩ := ih _ hβ_lt_d β (ρ * δx) rfl
            (mul_nonneg (zero_le_one.trans hρ_ge1) hδx) hgalβ
          have hconst : axConst p (Nat.log p (minpoly L β).natDegree) * ρ ≤ axConst p k := by
            have hsplit : axConst p k = axConst p (k - 1) * ρ := by
              unfold axConst
              conv_lhs => rw [← Nat.sub_add_cancel hk1, Finset.prod_range_succ]
            rw [hsplit]
            exact mul_le_mul_of_nonneg_right (axConst_mono p hlog_le) (zero_le_one.trans hρ_ge1)
          refine ⟨c, ?_⟩
          have htri : x - c = (x - β) + (β - c) := by ring
          rw [htri]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · refine hxβ.trans (mul_le_mul_of_nonneg_right ?_ hδx)
            have hsplit : axConst p k = axConst p (k - 1) * ρ := by
              unfold axConst
              conv_lhs => rw [← Nat.sub_add_cancel hk1, Finset.prod_range_succ]
            rw [hsplit]; exact le_mul_of_one_le_left (zero_le_one.trans hρ_ge1) (one_le_axConst p _)
          · exact hc.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hconst hδx)
        · have hm0 : 0 < p ^ k := pow_pos hp.out.pos k
          have hmd : p ^ k < (minpoly L x).natDegree := hd ▸ hpk_lt
          obtain ⟨β, hβ_deg, hβ_norm⟩ := exists_root_hasseDeriv_norm_le p L x hδx hgalx hm0 hmd
          rw [hd] at hβ_deg hβ_norm
          rw [multiplicity_choose_pow_of_lt p hpk_lt hd_lt] at hβ_norm
          have hxβ : ‖x - β‖ ≤ δx := by simpa using hβ_norm
          have hgalβ : ∀ σ : Gal(AlgebraicClosure ℚ_[p]/L), ‖σ β - β‖ ≤ δx := fun σ ↦ by
            have hdecomp : σ β - β = (σ β - σ x) + ((σ x - x) + (x - β)) := by ring
            rw [hdecomp]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
              ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hgalx σ) hxβ)))
            rw [← map_sub]
            let σ0 : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] :=
              σ.restrictScalars ℚ_[p]
            have hiso : ‖σ (β - x)‖ = ‖β - x‖ := AlgEquiv.norm_apply σ0 (β - x)
            rw [hiso, norm_sub_rev]; exact hxβ
          have hβ_lt_d : (minpoly L β).natDegree < d := by omega
          have hlog_le : Nat.log p (minpoly L β).natDegree ≤ k :=
            Nat.log_mono_right hβ_lt_d.le
          obtain ⟨c, hc⟩ := ih _ hβ_lt_d β δx rfl hδx hgalβ
          refine ⟨c, ?_⟩
          have htri : x - c = (x - β) + (β - c) := by ring
          rw [htri]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · exact hxβ.trans (le_mul_of_one_le_left hδx (one_le_axConst p k))
          · exact hc.trans (mul_le_mul_of_nonneg_right (axConst_mono p hlog_le) hδx)
  obtain ⟨c, hc⟩ := hmain (minpoly L α).natDegree α δ rfl hδ hgal
  exact ⟨c, hc.trans (mul_le_mul_of_nonneg_right (axConst_le_uniform p _) hδ)⟩

/-- **Ax–Sen–Tate theorem for an intermediate field $L \subseteq \overline{\mathbb{Q}}_p$**:
every $x \in \mathbb{C}_p$ fixed by all $\sigma \in G_{\mathbb{Q}_p}$ fixing $L$ lies in the
closure of $L$ in $\mathbb{C}_p$. -/
theorem ax_sen_tate_intermediateField (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : ℂ_[p])
    (hx : ∀ g : Field.absoluteGaloisGroup ℚ_[p],
      (∀ c : L, g.toRingEquiv (c : PadicAlgCl p) = c) → padicComplexGalRingHom p g x = x) :
    x ∈ closure ((fun c : L ↦ ((c : PadicAlgCl p) : ℂ_[p])) '' Set.univ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let C : ℝ := (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2)
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hC_ge1 : 1 ≤ C := Real.one_le_rpow hp1.le
    (div_nonneg (by linarith) (sq_nonneg _))
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hεC : 0 < ε / (2 * C) := div_pos hε (by positivity)
  have hdense := UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)
  rw [DenseRange, Metric.dense_iff] at hdense
  obtain ⟨y, hy_ball, α, rfl⟩ := hdense x (ε / (2 * C)) hεC
  have hdist : ‖x - (α : ℂ_[p])‖ < ε / (2 * C) := by
    rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hy_ball
  let δ : ℝ := ‖x - (α : ℂ_[p])‖
  have hgal : ∀ σ : Gal(AlgebraicClosure ℚ_[p]/L), ‖σ α - α‖ ≤ δ := fun σ ↦ by
    let g : Field.absoluteGaloisGroup ℚ_[p] := σ.restrictScalars ℚ_[p]
    have hg_fix : ∀ c : L, g.toRingEquiv (c : PadicAlgCl p) = c := fun c ↦ σ.commutes c
    have hgx : padicComplexGalRingHom p g x = x := hx g hg_fix
    have hcoe : ((σ α - α : PadicAlgCl p) : ℂ_[p]) =
        padicComplexGalRingHom p g ((α : ℂ_[p]) - x) + (x - (α : ℂ_[p])) := by
      rw [map_sub, hgx, padicComplexGalRingHom_coe, PadicComplex.coe_eq, map_sub,
        ← PadicComplex.coe_eq, ← PadicComplex.coe_eq]
      change ((g.toRingEquiv α : PadicAlgCl p) : ℂ_[p]) - (α : ℂ_[p]) = _
      ring
    rw [← PadicComplex.norm_extends, hcoe]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_padicComplexGalRingHom, norm_sub_rev]
  obtain ⟨c, hc⟩ := ax_distance_bound p L α (norm_nonneg _) hgal
  refine ⟨((c : PadicAlgCl p) : ℂ_[p]), ⟨c, Set.mem_univ c, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hdecomp : x - ((c : PadicAlgCl p) : ℂ_[p]) =
      (x - (α : ℂ_[p])) + (((α - c : PadicAlgCl p) : ℂ_[p])) := by
    have hsub : (((α - c : PadicAlgCl p) : ℂ_[p])) =
        (α : ℂ_[p]) - ((c : PadicAlgCl p) : ℂ_[p]) := by
      rw [PadicComplex.coe_eq, map_sub, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq]
    rw [hsub]; ring
  rw [hdecomp]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · exact hdist.trans (by
      have : ε / (2 * C) ≤ ε / 2 := div_le_div_of_nonneg_left hε.le zero_lt_two (by linarith)
      linarith)
  · rw [PadicComplex.norm_extends]
    calc ‖α - c‖ ≤ C * δ := hc
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hdist hC_pos
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

/-- **Ax–Sen–Tate theorem**: $\mathbb{C}_p^{G_{\mathbb{Q}_p}} = \mathbb{Q}_p$. -/
theorem ax_sen_tate (x : ℂ_[p])
    (hx : ∀ g : Field.absoluteGaloisGroup ℚ_[p], padicComplexGalRingHom p g x = x) :
    ∃ q : ℚ_[p], x = algebraMap ℚ_[p] ℂ_[p] q := by
  have hmem := ax_sen_tate_intermediateField p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) x
    fun g _ ↦ hx g
  have hset : ((fun c : (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ↦
      ((c : PadicAlgCl p) : ℂ_[p])) '' Set.univ) = Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, _, rfl⟩
      rcases IntermediateField.mem_bot.mp hz with ⟨q, rfl⟩
      exact ⟨q, (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] q).symm⟩
    · rintro ⟨q, rfl⟩
      refine ⟨⟨algebraMap ℚ_[p] (PadicAlgCl p) q, IntermediateField.algebraMap_mem _ q⟩,
        Set.mem_univ _, ?_⟩
      exact (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] q).symm
  rw [hset] at hmem
  have hiso : Isometry (algebraMap ℚ_[p] ℂ_[p]) :=
    AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[p] ℂ_[p]) (norm_algebraMap' ℂ_[p])
  have hclosed : IsClosed (Set.range (algebraMap ℚ_[p] ℂ_[p])) :=
    hiso.isUniformInducing.isComplete_range.isClosed
  rw [hclosed.closure_eq] at hmem
  rcases hmem with ⟨q, hq⟩
  exact ⟨q, hq.symm⟩

end AxSenTate

end PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding
