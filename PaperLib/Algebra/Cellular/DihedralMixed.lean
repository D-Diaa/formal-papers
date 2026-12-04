module

public import PaperLib.Algebra.Cellular.DihedralTower

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Converse Splitting Criterion and Mixed Modular Cellularity of Dihedral Group Algebras

Converse cellularity theorem for finite dihedral group algebras `MonoidAlgebra K (DihedralGroup n)`
(`n ≥ 1`) over an arbitrary field `K` (of characteristic `0`, odd prime `p`, or `2`): whenever the
minimal polynomial over `K` of the canonical central trace element
`dihedralTrace K n = single (r 1) 1 + single (r (-1)) 1` splits into linear factors in `K[X]`,
`MonoidAlgebra K (DihedralGroup n)` is cellular with respect to group inversion
`PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)`.

## Main declarations

* `DihedralGroup.isCellularWith_of_minpoly_splits`: splitting of `minpoly K (dihedralTrace K n)`
  implies `IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n))`.
-/

public section

open Module Submodule MulOpposite Polynomial TauCeti CellularAlgebra

namespace DihedralGroup

/-! ### 1. Elementary Dihedral Group-Algebra Identities on `DihedralGroup (d * m)` -/

private theorem single_r_mul_single_r {K : Type*} [CommSemiring K] {n : ℕ} (x y : ZMod n) :
    (MonoidAlgebra.single (r x) (1 : K)) * MonoidAlgebra.single (r y) 1 =
      MonoidAlgebra.single (r (x + y)) 1 := by
  rw [MonoidAlgebra.single_mul_single, r_mul_r, mul_one]

private theorem commute_single_r {K : Type*} [CommSemiring K] {n : ℕ} (x y : ZMod n) :
    Commute (MonoidAlgebra.single (r x) (1 : K)) (MonoidAlgebra.single (r y) 1) := by
  change _ * _ = _ * _
  rw [single_r_mul_single_r, single_r_mul_single_r, add_comm]

private theorem single_sr0_mul_single_r {K : Type*} [CommSemiring K] {n : ℕ} (x : ZMod n) :
    MonoidAlgebra.single (sr (0 : ZMod n)) (1 : K) * MonoidAlgebra.single (r x) 1 =
      MonoidAlgebra.single (sr x) 1 := by
  rw [MonoidAlgebra.single_mul_single, sr_mul_r, zero_add, mul_one]

private theorem single_r_mul_single_sr0 {K : Type*} [CommSemiring K] {n : ℕ} (x : ZMod n) :
    MonoidAlgebra.single (r x) (1 : K) * MonoidAlgebra.single (sr (0 : ZMod n)) 1 =
      MonoidAlgebra.single (sr (-x)) 1 := by
  rw [MonoidAlgebra.single_mul_single, r_mul_sr, zero_sub, mul_one]

private theorem single_r_pow {K : Type*} [CommSemiring K] {n : ℕ} (c : ZMod n) :
    ∀ k : ℕ, (MonoidAlgebra.single (r c) (1 : K)) ^ k = MonoidAlgebra.single (r (k • c)) 1
  | 0 => by simp [r_zero, MonoidAlgebra.one_def]
  | k + 1 => by rw [pow_succ, single_r_pow c k, single_r_mul_single_r, succ_nsmul]

private noncomputable def centralCompressAlgHom (K : Type*) {A : Type*} [CommSemiring K]
    [Semiring A] [Algebra K A] {e : A} (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e) :
    A →ₐ[K] he.Corner where
  toFun := he.compress
  map_one' := Subtype.ext <| by simp [he.eq]
  map_mul' a b := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_mul,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
    calc e * (a * b) * e = (e * e) * (a * b) * e := by rw [he.eq]
      _ = e * ((e * a) * b) * e := by simp only [mul_assoc]
      _ = e * ((a * e) * b) * e := by rw [hc a]
      _ = e * a * (e * b * e) := by simp only [mul_assoc]
      _ = e * a * ((e * e) * b * e) := by rw [he.eq]
      _ = (e * a * e) * (e * b * e) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' k := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one, mul_smul_comm, mul_one, smul_mul_assoc, he.eq]

private theorem val_centralCompressAlgHom (K : Type*) {A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] {e : A} (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e) (a : A) :
    (centralCompressAlgHom K he hc a).1 = a * e := by
  change (he.compress a).1 = a * e
  rw [IsIdempotentElem.val_compress, hc a, mul_assoc, he.eq]

private theorem unop_cornerAntiInvolution_centralCompressAlgHom (K : Type*) {A : Type*}
    [CommSemiring K] [Semiring A] [Algebra K A] {e : A} (he : IsIdempotentElem e)
    (hc : ∀ a : A, e * a = a * e) (ι : A ≃ₐ[K] Aᵐᵒᵖ) (hι : (ι e).unop = e) (a : A) :
    (he.cornerAntiInvolution ι hι (centralCompressAlgHom K he hc a)).unop =
      centralCompressAlgHom K he hc (ι a).unop := by
  apply Subtype.ext
  rw [he.unop_cornerAntiInvolution_val ι hι (centralCompressAlgHom K he hc a),
    val_centralCompressAlgHom K, val_centralCompressAlgHom K, map_mul, MulOpposite.unop_mul, hι,
    hc]

/-! ### 2. Lagrange Central Orthogonal Idempotents from Splitting of `minpoly` -/

private theorem exists_lagrange_idempotents_of_splits {K : Type*} [Field K] (d m : ℕ) [NeZero d]
    [NeZero m] (hmK : (m : K) ≠ 0)
    (hsp : (minpoly K (dihedralTrace K (d * m))).Splits) :
    let g : MonoidAlgebra K (DihedralGroup (d * m)) :=
      MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1
    let gInv : MonoidAlgebra K (DihedralGroup (d * m)) :=
      MonoidAlgebra.single (r (-((d : ℕ) : ZMod (d * m)))) 1
    let gSpan : Submodule K (MonoidAlgebra K (DihedralGroup (d * m))) :=
      span K (Set.range fun j : ZMod m ↦
        MonoidAlgebra.single (r ((j.val * d : ℕ) : ZMod (d * m))) (1 : K))
    ∃ (S : Finset K) (ε : S → MonoidAlgebra K (DihedralGroup (d * m))),
      (∀ lam, IsIdempotentElem (ε lam)) ∧
      (Pairwise fun lam₁ lam₂ ↦ ε lam₁ * ε lam₂ = 0) ∧
      (∑ lam, ε lam = 1) ∧
      (∀ lam b, ε lam * b = b * ε lam) ∧
      (∀ lam, (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m)) (ε lam)).unop = ε lam) ∧
      (∀ lam, ε lam ≠ 0) ∧
      (∀ lam, ε lam ∈ gSpan) ∧
      (∀ lam, ((g + gInv) - lam.1 • 1) * ε lam = 0) ∧
      (∀ lam, (g ^ 2 - lam.1 • g + 1) * ε lam = 0) ∧
      (∀ lam (δ : K), ((g - δ • 1) * ε lam) * ((g - δ • 1) * ε lam) = 0 →
        g * ε lam = δ • ε lam) := by
  classical
  have : NeZero (d * m) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  let ι := PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m))
  let r₁ : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (1 : ZMod (d * m))) 1
  let r₁Inv : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (-1 : ZMod (d * m))) 1
  let g : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1
  let gInv : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (-((d : ℕ) : ZMod (d * m)))) 1
  have hr₁_inv : r₁ * r₁Inv = 1 := by
    dsimp only [r₁, r₁Inv]
    rw [single_r_mul_single_r, add_neg_cancel, r_zero, ← MonoidAlgebra.one_def]
  have hr₁Inv_r₁ : r₁Inv * r₁ = 1 := by
    dsimp only [r₁, r₁Inv]
    rw [single_r_mul_single_r, neg_add_cancel, r_zero, ← MonoidAlgebra.one_def]
  have hg_pow_m : g ^ m = 1 := by
    dsimp only [g]
    rw [single_r_pow, nsmul_eq_mul, ← Nat.cast_mul, mul_comm m d, ZMod.natCast_self (d * m),
      r_zero, MonoidAlgebra.one_def]
  have hg_inv : g * gInv = 1 := by
    dsimp only [g, gInv]
    rw [single_r_mul_single_r, add_neg_cancel, r_zero, ← MonoidAlgebra.one_def]
  have hgInv_g : gInv * g = 1 := by
    dsimp only [g, gInv]
    rw [single_r_mul_single_r, neg_add_cancel, r_zero, ← MonoidAlgebra.one_def]
  have hgInv_eq_pow : gInv = g ^ (m - 1) := by
    calc gInv = gInv * (g * g ^ (m - 1)) := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)),
            hg_pow_m, mul_one]
      _ = (gInv * g) * g ^ (m - 1) := (mul_assoc _ _ _).symm
      _ = g ^ (m - 1) := by rw [hgInv_g, one_mul]
  let zm : MonoidAlgebra K (DihedralGroup (d * m)) := g + gInv
  have hzm_cheb : zm = Polynomial.aeval (dihedralTrace K (d * m)) (chebyshevTracePoly K d) := by
    rw [dihedralTrace_def, aeval_chebyshevTracePoly hr₁_inv hr₁Inv_r₁ d]
    dsimp only [zm, g, gInv]
    rw [single_r_pow, single_r_pow, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one]
  have hzm_splits : (minpoly K zm).Splits := by
    rw [hzm_cheb]; exact minpoly_aeval_splits hsp _
  have hzm_comm (b : MonoidAlgebra K (DihedralGroup (d * m))) : zm * b = b * zm := by
    rw [hzm_cheb]
    induction (chebyshevTracePoly K d) using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, add_mul, mul_add, ih₁, ih₂]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm]
      congr 1
      exact (Commute.pow_left (dihedralTrace_mul_comm K (d * m) b) k).eq
  have hzm_inv : (ι zm).unop = zm := by
    dsimp only [zm, g, gInv, ι]
    rw [map_add, MulOpposite.unop_add, PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
      PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r, inv_r, neg_neg, add_comm]
  have hι_zm_pow (k : ℕ) : (ι (zm ^ k)).unop = zm ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul, MulOpposite.unop_mul, hzm_inv, ih, (Commute.self_pow zm k).eq,
        ← pow_succ]
  have haeval_zm_comm (P : K[X]) (b : MonoidAlgebra K (DihedralGroup (d * m))) :
      Polynomial.aeval zm P * b = b * Polynomial.aeval zm P := by
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, add_mul, mul_add, ih₁, ih₂]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm]
      congr 1
      exact (Commute.pow_left (hzm_comm b) k).eq
  have haeval_zm_inv (P : K[X]) : (ι (Polynomial.aeval zm P)).unop = Polynomial.aeval zm P := by
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, MulOpposite.unop_add, ih₁, ih₂]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, MulOpposite.unop_smul,
        hι_zm_pow]
  have hzm_eq_aeval_g : zm = Polynomial.aeval g (X + X ^ (m - 1) : K[X]) := by
    simp [zm, hgInv_eq_pow]
  have haeval_zm_sq_zero (P : K[X])
      (hsq : Polynomial.aeval zm P * Polynomial.aeval zm P = 0) :
      Polynomial.aeval zm P = 0 := by
    rw [hzm_eq_aeval_g, ← Polynomial.aeval_comp] at hsq ⊢
    exact aeval_eq_zero_of_sq_eq_zero_of_pow_eq_one (NeZero.ne m) hmK hg_pow_m hsq
  let gSpan : Submodule K (MonoidAlgebra K (DihedralGroup (d * m))) :=
    span K (Set.range fun j : ZMod m ↦
      MonoidAlgebra.single (r ((j.val * d : ℕ) : ZMod (d * m))) (1 : K))
  have haeval_g_mem_gSpan (P : K[X]) : Polynomial.aeval g P ∈ gSpan := by
    have hg_pow_mem (k : ℕ) : g ^ k ∈ gSpan := by
      have hk : g ^ k = MonoidAlgebra.single (r (((k % m) * d : ℕ) : ZMod (d * m))) 1 := by
        have hdiv := (Nat.div_add_mod k m).symm
        conv_lhs => rw [hdiv, add_comm, pow_add, pow_mul, hg_pow_m, one_pow, mul_one]
        dsimp only [g]
        rw [single_r_pow, nsmul_eq_mul, ← Nat.cast_mul]
      rw [hk]
      let j : ZMod m := (k % m : ℕ)
      have hj : j.val = k % m :=
        ZMod.val_natCast_of_lt (Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne m)))
      exact subset_span ⟨j, by simp [hj]⟩
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
    | monomial k a =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
      exact smul_mem _ _ (hg_pow_mem k)
  let μ := minpoly K zm
  have hμ_monic : μ.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral zm)
  have hμ_ne : μ ≠ 0 := hμ_monic.ne_zero
  have hμ_nodup : μ.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra! hgt
    have ha_mem : a ∈ μ.roots := Multiset.count_pos.mp (by omega)
    have hdvd1 : X - C a ∣ μ :=
      Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hμ_ne).mp ha_mem)
    obtain ⟨H, hμ_eq⟩ := hdvd1
    have hH_ne : H ≠ 0 := right_ne_zero_of_mul (hμ_eq ▸ hμ_ne)
    have ha_H : a ∈ H.roots := by
      have hroots : μ.roots = {a} + H.roots := by
        rw [hμ_eq, Polynomial.roots_mul (hμ_eq ▸ hμ_ne), Polynomial.roots_X_sub_C]
      have hcnt : μ.roots.count a = 1 + H.roots.count a := by
        rw [hroots, Multiset.count_add, Multiset.count_singleton_self]
      exact Multiset.count_pos.mp (by omega)
    have hdvd_H : X - C a ∣ H :=
      Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hH_ne).mp ha_H)
    obtain ⟨q, hq⟩ := hdvd_H
    have hH_deg : H.natDegree < μ.natDegree := by
      rw [hμ_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hH_ne,
        Polynomial.natDegree_X_sub_C]; omega
    have hH2_dvd : μ ∣ H ^ 2 := ⟨q, by rw [hμ_eq, sq, hq]; ring⟩
    obtain ⟨w0, hw0⟩ := hH2_dvd
    have hH_sq : Polynomial.aeval zm H * Polynomial.aeval zm H = 0 := by
      rw [← map_mul, ← sq, hw0, map_mul, minpoly.aeval, zero_mul]
    have hH0 := haeval_zm_sq_zero H hH_sq
    exact hH_deg.not_ge (Polynomial.natDegree_le_of_dvd (minpoly.dvd K zm hH0) hH_ne)
  let S : Finset K := ⟨μ.roots, hμ_nodup⟩
  have hμ_prod : μ = ∏ a ∈ S, (X - C a) := by
    have h := hzm_splits.eq_prod_roots
    rw [hμ_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  let lagrangePoly (lam : S) : K[X] :=
    ∏ b ∈ S.erase lam.1, (C ((lam.1 - b)⁻¹) * (X - C b))
  have hlag_eval_self (lam : S) : (lagrangePoly lam).eval lam.1 = 1 := by
    dsimp only [lagrangePoly]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun b hb ↦ ?_
    have hne : lam.1 - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
    simp [hne]
  have hlag_eval_ne (lam nu : S) (hne : lam ≠ nu) : (lagrangePoly lam).eval nu.1 = 0 := by
    dsimp only [lagrangePoly]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hne.symm, nu.2⟩) ?_
    simp
  have hlag_deg_lt (lam : S) : (lagrangePoly lam).natDegree < S.card := by
    have hle : (lagrangePoly lam).natDegree ≤ (S.erase lam.1).card := by
      have hdeg1 (b : K) : (C ((lam.1 - b)⁻¹) * (X - C b)).natDegree ≤ 1 := by compute_degree!
      dsimp only [lagrangePoly]
      exact le_trans (Polynomial.natDegree_prod_le _ _)
        (le_trans (Finset.sum_le_sum fun b _ ↦ hdeg1 b) (by simp))
    exact lt_of_le_of_lt hle (Finset.card_erase_lt_of_mem lam.2)
  have hlag_sum_poly : ∑ b ∈ S.attach, lagrangePoly b = 1 := by
    let Diff : K[X] := (∑ b ∈ S.attach, lagrangePoly b) - 1
    suffices hDiff0 : Diff = 0 from sub_eq_zero.mp hDiff0
    by_contra hDiff_ne
    have hS_pos : 0 < S.card := by
      have hd_pos : 0 < μ.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral zm)
      rw [hμ_prod, Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]
        at hd_pos
      simpa using hd_pos
    have hdeg_sum : (∑ b ∈ S.attach, lagrangePoly b).natDegree < S.card := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      exact ⟨hS_pos, fun b _ ↦ hlag_deg_lt b⟩
    have hdeg_Diff : Diff.natDegree < S.card := by
      dsimp only [Diff]
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdeg_sum ?_)
      simpa using hS_pos
    have hdvd_Diff : (∏ a ∈ S, (X - C a)) ∣ Diff := by
      suffices h : ∀ T : Finset K, T ⊆ S → (∏ a ∈ T, (X - C a)) ∣ Diff from h S Finset.Subset.rfl
      intro T hTS
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T haT ih =>
        rw [Finset.prod_insert haT]
        have haS : a ∈ S := hTS (Finset.mem_insert_self a T)
        have hT_sub : T ⊆ S := fun x hx ↦ hTS (Finset.mem_insert_of_mem hx)
        have ha_root : Diff.eval a = 0 := by
          change Polynomial.evalRingHom a Diff = 0
          dsimp only [Diff]
          rw [map_sub, map_one, map_sum, Finset.sum_eq_single ⟨a, haS⟩]
          · simpa using sub_eq_zero.mpr (hlag_eval_self ⟨a, haS⟩)
          · intro b _ hb_ne; exact hlag_eval_ne b ⟨a, haS⟩ hb_ne
          · intro hmem; exact False.elim (hmem (Finset.mem_attach _ _))
        have hcop_aT : IsCoprime (X - C a) (∏ b ∈ T, (X - C b)) :=
          IsCoprime.prod_right fun b hbT ↦
            Polynomial.isCoprime_X_sub_C_of_isUnit_sub <|
              IsUnit.mk0 (a - b) (sub_ne_zero.mpr fun hab ↦ haT (hab ▸ hbT))
        exact hcop_aT.mul_dvd (Polynomial.dvd_iff_isRoot.mpr ha_root) (ih hT_sub)
    have hle := Polynomial.natDegree_le_of_dvd hdvd_Diff hDiff_ne
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a] at hle
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hle
    omega
  let ε : S → MonoidAlgebra K (DihedralGroup (d * m)) :=
    fun lam ↦ Polynomial.aeval zm (lagrangePoly lam)
  have hzm_mul_ε (lam : S) : (zm - lam.1 • 1) * ε lam = 0 := by
    have hprod_eq : (X - C lam.1) * lagrangePoly lam =
        C (∏ b ∈ S.erase lam.1, (lam.1 - b)⁻¹) * μ := by
      dsimp only [lagrangePoly]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, hμ_prod,
        ← Finset.mul_prod_erase S (fun b ↦ X - C b) lam.2]
      ring
    have hev := congrArg (Polynomial.aeval zm) hprod_eq
    dsimp only [μ] at hev
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_mul,
      minpoly.aeval, mul_zero, Algebra.algebraMap_eq_smul_one] at hev
    exact hev
  have hε_orth : Pairwise fun lam₁ lam₂ : S ↦ ε lam₁ * ε lam₂ = 0 := by
    intro lam₁ lam₂ hne
    have h1 : zm * ε lam₁ = lam₁.1 • ε lam₁ :=
      sub_eq_zero.mp (by simpa [sub_mul] using hzm_mul_ε lam₁)
    have h2 : zm * ε lam₂ = lam₂.1 • ε lam₂ :=
      sub_eq_zero.mp (by simpa [sub_mul] using hzm_mul_ε lam₂)
    have hdiff : (lam₁.1 - lam₂.1) • (ε lam₁ * ε lam₂) = 0 := by
      rw [sub_smul, ← smul_mul_assoc, ← h1, ← mul_smul_comm, ← h2, hzm_comm (ε lam₁),
        mul_assoc, sub_self]
    exact smul_eq_zero_iff_right (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)) |>.mp hdiff
  have hε_sum : ∑ lam : S, ε lam = 1 := by
    have hev := congrArg (Polynomial.aeval zm) hlag_sum_poly
    simpa [ε] using hev
  have hε_idem (lam : S) : IsIdempotentElem (ε lam) := by
    change ε lam * ε lam = ε lam
    conv_rhs => rw [← mul_one (ε lam), ← hε_sum, Finset.mul_sum]
    rw [Finset.sum_eq_single lam]
    · intro b _ hb; exact hε_orth hb.symm
    · intro hmem; exact False.elim (hmem (Finset.mem_univ lam))
  have hε_ne (lam : S) : ε lam ≠ 0 := by
    intro h0
    have hlag_ne : lagrangePoly lam ≠ 0 := by
      dsimp only [lagrangePoly]
      refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ mul_ne_zero ?_ (Polynomial.X_sub_C_ne_zero b)
      simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm]
    have hdvd := minpoly.dvd K zm h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hlag_ne
    have hdeg_μ : (minpoly K zm).natDegree = S.card := by
      change μ.natDegree = S.card
      rw [hμ_prod, Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]
      simp
    have hlt := hlag_deg_lt lam
    omega
  refine ⟨S, ε, hε_idem, hε_orth, hε_sum, fun lam b ↦ haeval_zm_comm _ b,
    fun lam ↦ haeval_zm_inv _, hε_ne, fun lam ↦ ?_, hzm_mul_ε, fun lam ↦ ?_, fun lam δ hsq ↦ ?_⟩
  · dsimp only [ε]
    rw [hzm_eq_aeval_g, ← Polynomial.aeval_comp]
    exact haeval_g_mem_gSpan _
  · have h1 : g ^ 2 - lam.1 • g + 1 = g * (zm - lam.1 • 1) := by
      dsimp only [zm]
      rw [mul_sub, mul_add, sq, hg_inv, mul_smul_comm, mul_one]
      abel
    rw [h1, mul_assoc, hzm_mul_ε lam, mul_zero]
  · have hge0 : (g - δ • 1) * ε lam = 0 := by
      have hP : (g - δ • 1) * ε lam = Polynomial.aeval g
          ((X - C δ) * (lagrangePoly lam).comp (X + X ^ (m - 1))) := by
        dsimp only [ε]
        rw [hzm_eq_aeval_g, ← Polynomial.aeval_comp, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [hP] at hsq ⊢
      exact aeval_eq_zero_of_sq_eq_zero_of_pow_eq_one (NeZero.ne m) hmK hg_pow_m hsq
    exact sub_eq_zero.mp (by simpa [sub_mul, smul_mul_assoc] using hge0)

/-! ### 3. Degenerate Scalar-Rotation Corner Isomorphism and Corner Dimension Bound -/

private theorem isCellularWith_corner_of_scalar_rot {K : Type*} [Field K] (d m : ℕ) [NeZero d]
    [NeZero m] (hcop : Nat.Coprime d m)
    (hd_cell : IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d)))
    {e : MonoidAlgebra K (DihedralGroup (d * m))} (he : IsIdempotentElem e)
    (hc : ∀ b, e * b = b * e)
    (hι : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m)) e).unop = e)
    (he0 : e ≠ 0)
    (he_gSpan : e ∈ span K (Set.range fun j : ZMod m ↦
      MonoidAlgebra.single (r ((j.val * d : ℕ) : ZMod (d * m))) (1 : K)))
    (δ : K)
    (hgδ : MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) (1 : K) * e = δ • e) :
    IsCellularWith K
      (he.cornerAntiInvolution (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m))) hι)
        := by
  classical
  have : NeZero (d * m) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  let ι := PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m))
  let ιB := he.cornerAntiInvolution ι hι
  let compHom := centralCompressAlgHom K he hc
  let s₀ : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (sr (0 : ZMod (d * m))) 1
  let g : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1
  let embD (i : ZMod d) : ZMod (d * m) := ((i.val * m : ℕ) : ZMod (d * m))
  have hembD_zero : embD 0 = 0 := by simp [embD]
  have hembD_add (i j : ZMod d) : embD (i + j) = embD i + embD j := by
    dsimp only [embD]
    have hdiv := (Nat.div_add_mod (i.val + j.val) d).symm
    have hval : (i + j).val = (i.val + j.val) % d := ZMod.val_add i j
    have hm_eq : (i.val + j.val) * m =
        (i + j).val * m + ((i.val + j.val) / d) * (d * m) := by
      rw [hval]
      calc (i.val + j.val) * m
          = (d * ((i.val + j.val) / d) + (i.val + j.val) % d) * m := by rw [← hdiv]
        _ = ((i.val + j.val) % d) * m + ((i.val + j.val) / d) * (d * m) := by ring
    have hcast := congrArg (fun t : ℕ ↦ (t : ZMod (d * m))) hm_eq
    have h0 : ((((i.val + j.val) / d) * (d * m) : ℕ) : ZMod (d * m)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [add_mul, Nat.cast_add, Nat.cast_add, h0, add_zero] at hcast
    exact hcast.symm
  have hembD_sub (i j : ZMod d) : embD (i - j) = embD i - embD j := by
    apply add_right_cancel (b := embD j)
    rw [← hembD_add, sub_add_cancel, sub_add_cancel]
  let ψGrp : DihedralGroup d →* DihedralGroup (d * m) :=
    { toFun := fun x ↦ match x with
        | r i => r (embD i)
        | sr i => sr (embD i)
      map_one' := by change r (embD 0) = 1; rw [hembD_zero, r_zero]
      map_mul' := fun x y ↦ by
        rcases x with i | i <;> rcases y with j | j <;>
          simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, hembD_add, hembD_sub] }
  have hmap_single (x : DihedralGroup d) (c : K) :
      MonoidAlgebra.mapDomainAlgHom K K ψGrp (MonoidAlgebra.single x c) =
        MonoidAlgebra.single (ψGrp x) c :=
    MonoidAlgebra.mapDomain_single
  let φAlg : MonoidAlgebra K (DihedralGroup d) →ₐ[K] he.Corner :=
    compHom.comp (MonoidAlgebra.mapDomainAlgHom K K ψGrp)
  have hφ_inj : Function.Injective φAlg := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro u hu
    have hu_decomp : u = (∑ i : ZMod d, u.coeff (r i) • MonoidAlgebra.single (r i) 1) +
        MonoidAlgebra.single (sr (0 : ZMod d)) 1 *
          (∑ i : ZMod d, u.coeff (sr i) • MonoidAlgebra.single (r i) 1) := by
      refine MonoidAlgebra.ext <| Finsupp.ext fun x ↦ ?_
      have hsum_sr : MonoidAlgebra.single (sr (0 : ZMod d)) (1 : K) *
          (∑ i : ZMod d, u.coeff (sr i) • MonoidAlgebra.single (r i) 1) =
          ∑ i : ZMod d, u.coeff (sr i) • MonoidAlgebra.single (sr i) 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul_comm, MonoidAlgebra.single_mul_single, sr_mul_r, zero_add, one_mul]
      rw [hsum_sr]
      have hcoeff_add (v₁ v₂ : MonoidAlgebra K (DihedralGroup d)) :
          (v₁ + v₂).coeff x = v₁.coeff x + v₂.coeff x := rfl
      rw [hcoeff_add]
      have hcoeff_sum_d (f : ZMod d → MonoidAlgebra K (DihedralGroup d)) :
          (∑ i : ZMod d, f i).coeff x = ∑ i : ZMod d, (f i).coeff x := by
        trans (∑ i ∈ Finset.univ, (f i).coeff x)
        · induction (Finset.univ : Finset (ZMod d)) using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, MonoidAlgebra.coeff_add,
              Finsupp.add_apply, ih]
        · rfl
      rw [hcoeff_sum_d, hcoeff_sum_d]
      rcases x with k | k
      · have h2 : ∑ i : ZMod d,
            (u.coeff (sr i) • MonoidAlgebra.single (sr i) (1 : K)).coeff (r k) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [MonoidAlgebra.coeff_single]
        rw [h2, add_zero, Finset.sum_eq_single k]
        · simp [MonoidAlgebra.coeff_single]
        · intro i _ hik
          have hne : r i ≠ r k := fun h ↦ hik (r.inj h)
          rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hne.symm, smul_zero]
        · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
      · have h1 : ∑ i : ZMod d,
            (u.coeff (r i) • MonoidAlgebra.single (r i) (1 : K)).coeff (sr k) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [MonoidAlgebra.coeff_single]
        rw [h1, zero_add, Finset.sum_eq_single k]
        · simp [MonoidAlgebra.coeff_single]
        · intro i _ hik
          have hne : sr i ≠ sr k := fun h ↦ hik (sr.inj h)
          rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hne.symm, smul_zero]
        · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
    let ur : MonoidAlgebra K (DihedralGroup (d * m)) := ∑ i : ZMod d,
      u.coeff (r i) • MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1
    let usr : MonoidAlgebra K (DihedralGroup (d * m)) := ∑ i : ZMod d,
      u.coeff (sr i) • MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1
    have hmap_u : MonoidAlgebra.mapDomainAlgHom K K ψGrp u = ur + s₀ * usr := by
      conv_lhs => rw [hu_decomp]
      simp only [map_add, map_mul, map_sum, map_smul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hmap_single]; rfl
      · congr 1
        · rw [hmap_single]; change MonoidAlgebra.single (sr (embD 0)) 1 = s₀
          rw [hembD_zero]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hmap_single]; rfl
    have hval0 : (ur + s₀ * usr) * e = 0 := by
      have h0 := congrArg Subtype.val hu
      rw [IsIdempotentElem.Corner.val_zero] at h0
      dsimp only [φAlg, compHom] at h0
      rwa [AlgHom.comp_apply, val_centralCompressAlgHom K, hmap_u] at h0
    have hur_rSpan : ∀ x ∈ span K (Set.range fun k : ZMod (d * m) ↦
        MonoidAlgebra.single (r k) (1 : K)), ∀ k : ZMod (d * m), x.coeff (sr k) = 0 := by
      intro x hx
      refine span_induction (fun _ hx' k ↦ ?_) (fun _ ↦ by simp)
        (fun _ _ _ _ h1 h2 k ↦ by
          rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, h1 k, h2 k, add_zero])
        (fun _ _ _ h1 k ↦ by
          rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h1 k, smul_zero]) hx
      rcases hx' with ⟨j, rfl⟩
      simp [MonoidAlgebra.coeff_single]
    have hsr_rSpan : ∀ x ∈ span K (Set.range fun k : ZMod (d * m) ↦
        MonoidAlgebra.single (r k) (1 : K)),
        ∀ k : ZMod (d * m), (s₀ * x).coeff (r k) = 0 := by
      intro x hx
      refine span_induction (fun _ hx' k ↦ ?_) (fun _ ↦ by simp)
        (fun _ _ _ _ h1 h2 k ↦ by
          rw [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, h1 k, h2 k, add_zero])
        (fun _ _ _ h1 k ↦ by
          rw [mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h1 k, smul_zero]) hx
      rcases hx' with ⟨j, rfl⟩
      dsimp only [s₀]
      rw [single_sr0_mul_single_r]
      simp [MonoidAlgebra.coeff_single]
    have hrSpan_mul : ∀ x ∈ span K (Set.range fun k : ZMod (d * m) ↦
        MonoidAlgebra.single (r k) (1 : K)),
        ∀ y ∈ span K (Set.range fun k : ZMod (d * m) ↦ MonoidAlgebra.single (r k) (1 : K)),
        x * y ∈ span K (Set.range fun k : ZMod (d * m) ↦
          MonoidAlgebra.single (r k) (1 : K)) := by
      intro x hx y hy
      refine span_induction (fun _ hx' ↦ ?_) (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
        (fun _ _ _ h1 ↦ by rw [smul_mul_assoc]; exact smul_mem _ _ h1) hx
      rcases hx' with ⟨ja, rfl⟩
      refine span_induction (fun _ hy' ↦ ?_) (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
        (fun _ _ _ h1 ↦ by rw [mul_smul_comm]; exact smul_mem _ _ h1) hy
      rcases hy' with ⟨jb, rfl⟩
      rw [single_r_mul_single_r]
      exact subset_span ⟨ja + jb, rfl⟩
    have he_in_allR : e ∈ span K (Set.range fun k : ZMod (d * m) ↦
        MonoidAlgebra.single (r k) (1 : K)) :=
      span_mono (fun _ hx ↦ by rcases hx with ⟨j, rfl⟩; exact ⟨_, rfl⟩) he_gSpan
    have hur_in_allR : ur ∈ span K (Set.range fun k : ZMod (d * m) ↦
        MonoidAlgebra.single (r k) (1 : K)) :=
      sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨_, rfl⟩)
    have husr_in_allR : usr ∈ span K (Set.range fun k : ZMod (d * m) ↦
        MonoidAlgebra.single (r k) (1 : K)) :=
      sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨_, rfl⟩)
    have hure0 : ur * e = 0 := by
      refine MonoidAlgebra.ext <| Finsupp.ext fun x ↦ ?_
      rcases x with k | k
      · have h0 := congrArg (·.coeff (r k)) hval0
        rw [add_mul, mul_assoc, MonoidAlgebra.coeff_add, Finsupp.add_apply,
          hsr_rSpan _ (hrSpan_mul _ husr_in_allR _ he_in_allR) k, add_zero] at h0
        exact h0
      · exact hur_rSpan _ (hrSpan_mul _ hur_in_allR _ he_in_allR) k
    have husre0 : usr * e = 0 := by
      have hs₀_ure : s₀ * (usr * e) = 0 := by
        simpa [add_mul, mul_assoc, hure0] using hval0
      have hs₀_sq : s₀ * s₀ = 1 := by
        dsimp only [s₀]
        rw [MonoidAlgebra.single_mul_single, sr_mul_sr, sub_self, mul_one, r_zero,
          ← MonoidAlgebra.one_def]
      calc usr * e = (s₀ * s₀) * (usr * e) := by rw [hs₀_sq, one_mul]
        _ = s₀ * (s₀ * (usr * e)) := mul_assoc _ _ _
        _ = 0 := by rw [hs₀_ure, mul_zero]
    have hcr : ∀ i : ZMod d, u.coeff (r i) = 0 := by
      by_contra! hex
      exact mul_ne_zero_of_crt_rotations hcop (fun i ↦ u.coeff (r i)) he_gSpan hex he0 hure0
    have hcsr : ∀ i : ZMod d, u.coeff (sr i) = 0 := by
      by_contra! hex
      exact mul_ne_zero_of_crt_rotations hcop (fun i ↦ u.coeff (sr i)) he_gSpan hex he0 husre0
    rw [hu_decomp]
    simp [hcr, hcsr]
  have hg_pow_e (k : ℕ) : g ^ k * e = (δ ^ k) • e := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, hgδ, smul_smul, ← pow_succ]
  have hφ_surj : Function.Surjective φAlg := by
    rintro ⟨y, hy⟩
    have hy_val : (compHom y).1 = y := by
      dsimp only [compHom]; rw [val_centralCompressAlgHom K]
      rcases hy with ⟨z0, rfl⟩; rw [mul_assoc, he.eq]
    have hy_eq : (⟨y, hy⟩ : he.Corner) = compHom y := (Subtype.ext hy_val).symm
    suffices hall : ∀ y₀ : MonoidAlgebra K (DihedralGroup (d * m)), ∃ u, φAlg u = compHom y₀ by
      obtain ⟨u, hu⟩ := hall y
      exact ⟨u, hu.trans hy_eq.symm⟩
    intro y₀
    refine MonoidAlgebra.induction_linear y₀ ⟨0, by simp⟩
      (by
        rintro a₁ a₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        exact ⟨u₁ + u₂, by rw [map_add, map_add, hu₁, hu₂]⟩)
      fun x c ↦ ?_
    have hbij := (zmod_crt_bijective hcop).2
    rcases x with k | k
    · obtain ⟨⟨i, j⟩, hij⟩ := hbij k
      dsimp only at hij
      refine ⟨(c * δ ^ j.val) • MonoidAlgebra.single (r i) 1, Subtype.ext ?_⟩
      rw [map_smul, IsIdempotentElem.Corner.val_smul]
      change (c * δ ^ j.val) • (φAlg (MonoidAlgebra.single (r i) 1)).1 =
        (compHom (MonoidAlgebra.single (r k) c)).1
      dsimp only [compHom]; rw [val_centralCompressAlgHom K]
      have hφ_single : (φAlg (MonoidAlgebra.single (r i) 1)).1 =
          MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1 * e := by
        dsimp only [φAlg, compHom]
        rw [AlgHom.comp_apply, hmap_single, val_centralCompressAlgHom K]; rfl
      have hrk : MonoidAlgebra.single (r k) c =
          c • (MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1 * g ^ j.val) := by
        dsimp only [g]
        rw [single_r_pow, nsmul_eq_mul, ← Nat.cast_mul, single_r_mul_single_r, ← Nat.cast_add,
          hij, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hφ_single, hrk, smul_mul_assoc, mul_assoc, hg_pow_e, mul_smul_comm, smul_smul]
    · obtain ⟨⟨i, j⟩, hij⟩ := hbij k
      dsimp only at hij
      refine ⟨(c * δ ^ j.val) • MonoidAlgebra.single (sr i) 1, Subtype.ext ?_⟩
      rw [map_smul, IsIdempotentElem.Corner.val_smul]
      change (c * δ ^ j.val) • (φAlg (MonoidAlgebra.single (sr i) 1)).1 =
        (compHom (MonoidAlgebra.single (sr k) c)).1
      dsimp only [compHom]; rw [val_centralCompressAlgHom K]
      have hφ_single : (φAlg (MonoidAlgebra.single (sr i) 1)).1 =
          MonoidAlgebra.single (sr ((i.val * m : ℕ) : ZMod (d * m))) 1 * e := by
        dsimp only [φAlg, compHom]
        rw [AlgHom.comp_apply, hmap_single, val_centralCompressAlgHom K]; rfl
      have hsrk : MonoidAlgebra.single (sr k) c =
          c • (MonoidAlgebra.single (sr ((i.val * m : ℕ) : ZMod (d * m))) 1 * g ^ j.val) := by
        dsimp only [g]
        rw [single_r_pow, nsmul_eq_mul, ← Nat.cast_mul, MonoidAlgebra.single_mul_single, sr_mul_r,
          one_mul, ← Nat.cast_add, hij, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hφ_single, hsrk, smul_mul_assoc, mul_assoc, hg_pow_e, mul_smul_comm, smul_smul]
  let φEquiv : MonoidAlgebra K (DihedralGroup d) ≃ₐ[K] he.Corner :=
    AlgEquiv.ofBijective φAlg ⟨hφ_inj, hφ_surj⟩
  refine hd_cell.of_algEquiv φEquiv fun u ↦ ?_
  change (ιB (φAlg u)).unop = φAlg (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) u).unop
  dsimp only [φAlg, ιB, compHom]
  rw [AlgHom.comp_apply, AlgHom.comp_apply,
    unop_cornerAntiInvolution_centralCompressAlgHom K he hc ι hι]
  congr 1
  refine MonoidAlgebra.induction_linear u (by simp)
    (fun _ _ h1 h2 ↦ by
      rw [map_add, map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, map_add, h1, h2])
    fun x c ↦ ?_
  rw [hmap_single, PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
    PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
    hmap_single, map_inv]

private theorem finrank_corner_le_four_mul {K : Type*} [Field K] (d m : ℕ) [NeZero d] [NeZero m]
    (hcop : Nat.Coprime d m) {e : MonoidAlgebra K (DihedralGroup (d * m))}
    (he : IsIdempotentElem e) (hc : ∀ b, e * b = b * e) (lam : K)
    (hg2_e : (MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) (1 : K) ^ 2 -
      lam • MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1 + 1) * e = 0) :
    Module.finrank K he.Corner ≤ 4 * d := by
  classical
  have : NeZero (d * m) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  let compHom := centralCompressAlgHom K he hc
  let s₀ : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (sr (0 : ZMod (d * m))) 1
  let g : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1
  let genB : ZMod d × Bool × Bool → he.Corner := fun ⟨i, b1, b2⟩ ↦
    compHom (MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1 *
      (if b1 then g else 1) * (if b2 then s₀ else 1))
  have hspan_top : (⊤ : Submodule K he.Corner) ≤ span K (Set.range genB) := by
    intro b _
    have hb_val : (compHom b.1).1 = b.1 := by
      dsimp only [compHom]; rw [val_centralCompressAlgHom K]
      rcases b.2 with ⟨z0, hz0⟩; rw [← hz0, mul_assoc, he.eq]
    have hb_eq : b = compHom b.1 := (Subtype.ext hb_val).symm
    rw [hb_eq]
    have hg_pow_span : ∀ k : ℕ, ∃ a₀ a₁ : K, compHom (g ^ k) = a₀ • 1 + a₁ • compHom g := by
      intro k
      induction k with
      | zero => exact ⟨1, 0, by simp⟩
      | succ k ih =>
        obtain ⟨a₀, a₁, hk⟩ := ih
        have hg2_B : compHom g * compHom g = lam • compHom g - 1 := by
          have h0 : compHom (g ^ 2 - lam • g + 1) = 0 := Subtype.ext <| by
            dsimp only [compHom]
            rw [val_centralCompressAlgHom K, hg2_e, IsIdempotentElem.Corner.val_zero]
          rw [sq, map_add, map_sub, map_mul, map_smul, map_one] at h0
          have h1 : compHom g * compHom g - (lam • compHom g - 1) =
              compHom g * compHom g - lam • compHom g + 1 := by abel
          exact eq_of_sub_eq_zero (h1.trans h0)
        refine ⟨-a₁, a₀ + lam * a₁, ?_⟩
        rw [pow_succ, map_mul, hk, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hg2_B,
          smul_sub, smul_smul, mul_comm a₁ lam, add_smul, neg_smul]
        abel
    refine MonoidAlgebra.induction_linear b.1 (by simp)
      (fun _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
      fun x c ↦ ?_
    have hbij := (zmod_crt_bijective hcop).2
    rcases x with k | k
    · obtain ⟨⟨i, j⟩, hij⟩ := hbij k
      dsimp only at hij
      obtain ⟨a₀, a₁, hgj⟩ := hg_pow_span j.val
      have hrk : MonoidAlgebra.single (r k) c =
          c • (MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1 * g ^ j.val) := by
        dsimp only [g]
        rw [single_r_pow, nsmul_eq_mul, ← Nat.cast_mul, single_r_mul_single_r, ← Nat.cast_add,
          hij, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hrk, map_smul, map_mul, hgj, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
      have h0 : compHom (MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1) =
          genB (i, false, false) := by
        change compHom _ = compHom _; congr 1; simp
      have h1 : compHom (MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1) *
          compHom g = genB (i, true, false) := by
        rw [← map_mul]; change compHom _ = compHom _; congr 1; simp
      rw [h1, h0]
      exact smul_mem _ c (add_mem (smul_mem _ a₀ (subset_span ⟨(i, false, false), rfl⟩))
        (smul_mem _ a₁ (subset_span ⟨(i, true, false), rfl⟩)))
    · obtain ⟨⟨i, j⟩, hij⟩ := hbij k
      dsimp only at hij
      have hsrk : MonoidAlgebra.single (sr k) c =
          c • (MonoidAlgebra.single (r (((-i).val * m : ℕ) : ZMod (d * m))) 1 *
            g ^ ((-j).val) * s₀) := by
        have hij_neg : (((-i).val * m + (-j).val * d : ℕ) : ZMod (d * m)) = -k := by
          have h1 : (((-i).val * m + i.val * m : ℕ) : ZMod (d * m)) = 0 := by
            have hmod : d ∣ (-i).val + i.val := by
              rw [← ZMod.natCast_eq_zero_iff]; simp
            obtain ⟨q, hq⟩ := hmod
            have hqm : ((-i).val + i.val) * m = q * (d * m) := by rw [hq]; ring
            rw [← add_mul, hqm, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          have h2 : (((-j).val * d + j.val * d : ℕ) : ZMod (d * m)) = 0 := by
            have hmod : m ∣ (-j).val + j.val := by
              rw [← ZMod.natCast_eq_zero_iff]; simp
            obtain ⟨q, hq⟩ := hmod
            have hqd : ((-j).val + j.val) * d = q * (d * m) := by rw [hq]; ring
            rw [← add_mul, hqd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          apply add_right_cancel (b := k)
          rw [← hij, neg_add_cancel, ← Nat.cast_add]
          have hsum : (-i).val * m + (-j).val * d + (i.val * m + j.val * d) =
              ((-i).val * m + i.val * m) + ((-j).val * d + j.val * d) := by ring
          rw [hsum, Nat.cast_add, h1, h2, add_zero]
        dsimp only [g, s₀]
        rw [single_r_pow, nsmul_eq_mul, ← Nat.cast_mul, single_r_mul_single_r,
          single_r_mul_single_sr0, ← Nat.cast_add, hij_neg, neg_neg, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]
      obtain ⟨a₀, a₁, hgj⟩ := hg_pow_span (-j).val
      rw [hsrk, map_smul, map_mul, map_mul, hgj, mul_add, add_mul, mul_smul_comm, mul_one,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
      have h0 : compHom (MonoidAlgebra.single (r (((-i).val * m : ℕ) : ZMod (d * m))) 1) *
          compHom s₀ = genB (-i, false, true) := by
        rw [← map_mul]; change compHom _ = compHom _; congr 1; simp
      have h1 : compHom (MonoidAlgebra.single (r (((-i).val * m : ℕ) : ZMod (d * m))) 1) *
          compHom g * compHom s₀ = genB (-i, true, true) := by
        rw [← map_mul, ← map_mul]; rfl
      rw [h1, h0]
      exact smul_mem _ c (add_mem (smul_mem _ a₀ (subset_span ⟨(-i, false, true), rfl⟩))
        (smul_mem _ a₁ (subset_span ⟨(-i, true, true), rfl⟩)))
  calc Module.finrank K he.Corner = Module.finrank K (⊤ : Submodule K he.Corner) :=
        (LinearEquiv.finrank_eq Submodule.topEquiv).symm
    _ ≤ Module.finrank K (span K (Set.range genB)) := Submodule.finrank_mono hspan_top
    _ ≤ Fintype.card (ZMod d × Bool × Bool) := finrank_range_le_card genB
    _ = 4 * d := by simp [ZMod.card]; ring

/-! ### 4. Non-Degenerate Quadratic Corner Cellularity in Characteristic `2` and `≠ 2` -/

private theorem isCellularWith_corner_of_charTwo_primePow {K : Type*} [Field K] [CharP K 2]
    (d m a : ℕ) [NeZero d] [NeZero m] (hd_eq : d = 2 ^ a) (hcop : Nat.Coprime d m)
    {e : MonoidAlgebra K (DihedralGroup (d * m))} (he : IsIdempotentElem e)
    (hc : ∀ b, e * b = b * e)
    (hι : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m)) e).unop = e)
    (he0 : e ≠ 0)
    (he_gSpan : e ∈ span K (Set.range fun j : ZMod m ↦
      MonoidAlgebra.single (r ((j.val * d : ℕ) : ZMod (d * m))) (1 : K)))
    (hfinrank : Module.finrank K he.Corner ≤ 4 * d)
    {lam : K} (hlam0 : lam ≠ 0)
    (hzm_e : ((MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1 +
      MonoidAlgebra.single (r (-((d : ℕ) : ZMod (d * m)))) 1) - lam • 1) * e = 0) :
    IsCellularWith K
      (he.cornerAntiInvolution (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m))) hι)
        := by
  classical
  have : NeZero (d * m) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hadd_B (x : he.Corner) : x + x = 0 := by rw [← two_smul K x, h2, zero_smul]
  have hneg_B (x : he.Corner) : -x = x := (eq_neg_of_add_eq_zero_left (hadd_B x)).symm
  have hadd_A (x : MonoidAlgebra K (DihedralGroup (d * m))) : x + x = 0 := by
    rw [← two_smul K x, h2, zero_smul]
  have hneg_A (x : MonoidAlgebra K (DihedralGroup (d * m))) : -x = x :=
    (eq_neg_of_add_eq_zero_left (hadd_A x)).symm
  let ι := PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m))
  let ιB := he.cornerAntiInvolution ι hι
  let compHom := centralCompressAlgHom K he hc
  let r₁ : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (1 : ZMod (d * m))) 1
  let s₀ : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (sr (0 : ZMod (d * m))) 1
  let rP : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r ((m : ℕ) : ZMod (d * m))) 1
  let rPInv : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (-((m : ℕ) : ZMod (d * m)))) 1
  let g : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1
  let gInv : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (-((d : ℕ) : ZMod (d * m)))) 1
  let gB := compHom g
  let gInvB := compHom gInv
  let sB := compHom s₀
  have hgB_inv : gB * gInvB = 1 := by
    dsimp only [gB, gInvB, g, gInv]
    rw [← map_mul, single_r_mul_single_r, add_neg_cancel, r_zero, ← MonoidAlgebra.one_def, map_one]
  have hgB_add : gB + gInvB = lam • 1 := by
    dsimp only [gB, gInvB]
    rw [← map_add]
    apply Subtype.ext
    have h0 := hzm_e
    rw [sub_mul, smul_mul_assoc, one_mul] at h0
    dsimp only [compHom, g, gInv]
    rw [val_centralCompressAlgHom K, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one, sub_eq_zero.mp h0]
  have hsB_sq : sB * sB = 1 := by
    dsimp only [sB, s₀]
    rw [← map_mul, MonoidAlgebra.single_mul_single, sr_mul_sr, sub_self, mul_one, r_zero,
      ← MonoidAlgebra.one_def, map_one]
  have hsB_gB : sB * gB = gInvB * sB := by
    dsimp only [sB, gB, gInvB, s₀, g, gInv]
    rw [← map_mul, ← map_mul, single_sr0_mul_single_r, single_r_mul_single_sr0, neg_neg]
  have hsB_gInvB : sB * gInvB = gB * sB := by
    calc sB * gInvB = sB * gInvB * (sB * sB) := by rw [hsB_sq, mul_one]
      _ = (sB * (gInvB * sB)) * sB := by simp only [mul_assoc]
      _ = (sB * (sB * gB)) * sB := by rw [hsB_gB]
      _ = ((sB * sB) * gB) * sB := by simp only [mul_assoc]
      _ = gB * sB := by rw [hsB_sq, one_mul]
  have hιB_sB : (ιB sB).unop = sB := by
    dsimp only [ιB, sB, compHom, s₀]
    rw [unop_cornerAntiInvolution_centralCompressAlgHom K he hc ι hι,
      PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_sr]
  have hιB_gB : (ιB gB).unop = gInvB := by
    dsimp only [ιB, gB, gInvB, compHom, g, gInv]
    rw [unop_cornerAntiInvolution_centralCompressAlgHom K he hc ι hι,
      PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r]
  have : Nontrivial he.Corner :=
    ⟨1, 0, fun h ↦ he0 (by
      have h1 := congrArg Subtype.val h
      rwa [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero] at h1)⟩
  rcases eq_or_ne d 1 with rfl | hd1
  · exact isCellularWith_of_charTwo_quadratic_tower (wB := 0) 1 ιB hfinrank hlam0 hgB_inv
      hgB_add hsB_sq hsB_gB hsB_gInvB hιB_sB hιB_gB (fun _ ↦ by simp) (by simp) (by simp)
      (by simp)
  · let wRaw : MonoidAlgebra K (DihedralGroup (d * m)) :=
      (1 + rP) * g + (1 + rPInv) * gInv
    let wB : he.Corner := compHom wRaw
    have hwRaw_comm (b : MonoidAlgebra K (DihedralGroup (d * m))) : wRaw * b = b * wRaw := by
      have htop : Algebra.adjoin K
          ({s₀, r₁} : Set (MonoidAlgebra K (DihedralGroup (d * m)))) = ⊤ :=
        adjoin_sr_r_eq_top K (d * m)
      have hb_top : b ∈ (⊤ : Subalgebra K (MonoidAlgebra K (DihedralGroup (d * m)))) := trivial
      rw [← htop] at hb_top
      refine Algebra.adjoin_induction (fun x hx ↦ ?_)
        (fun k ↦ by
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
        (fun a₁ a₂ _ _ h1 h2 ↦ by rw [mul_add wRaw, add_mul _ _ wRaw, h1, h2])
        (fun a₁ a₂ _ _ h1 h2 ↦ by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]) hb_top
      rcases hx with rfl | rfl
      · have hs₀_r (x : ZMod (d * m)) :
            s₀ * MonoidAlgebra.single (r x) 1 = MonoidAlgebra.single (r (-x)) 1 * s₀ := by
          dsimp only [s₀]
          rw [single_sr0_mul_single_r, single_r_mul_single_sr0, neg_neg]
        have h1 : s₀ * ((1 + rP) * g) = ((1 + rPInv) * gInv) * s₀ := by
          calc s₀ * ((1 + rP) * g)
              = (s₀ + rPInv * s₀) * g := by
                dsimp only [rP, rPInv]; rw [← mul_assoc, mul_add, mul_one, hs₀_r]
            _ = (1 + rPInv) * (s₀ * g) := by rw [add_mul, add_mul, one_mul, mul_assoc]
            _ = ((1 + rPInv) * gInv) * s₀ := by dsimp only [g, gInv]; rw [hs₀_r, ← mul_assoc]
        have h2' : s₀ * ((1 + rPInv) * gInv) = ((1 + rP) * g) * s₀ := by
          calc s₀ * ((1 + rPInv) * gInv)
              = (s₀ + rP * s₀) * gInv := by
                dsimp only [rP, rPInv]; rw [← mul_assoc, mul_add, mul_one, hs₀_r, neg_neg]
            _ = (1 + rP) * (s₀ * gInv) := by rw [add_mul, add_mul, one_mul, mul_assoc]
            _ = ((1 + rP) * g) * s₀ := by
                dsimp only [g, gInv]; rw [hs₀_r, neg_neg, ← mul_assoc]
        symm
        dsimp only [wRaw]
        rw [mul_add, h1, h2', add_comm, ← add_mul]
      · have hc_r1 (x : ZMod (d * m)) :
            Commute (MonoidAlgebra.single (r x) (1 : K)) r₁ := commute_single_r x 1
        exact (((Commute.one_left r₁).add_left (hc_r1 _)).mul_left (hc_r1 _) |>.add_left
          (((Commute.one_left r₁).add_left (hc_r1 _)).mul_left (hc_r1 _))).eq
    have hwB_comm (b : he.Corner) : wB * b = b * wB := by
      have hb_val : (compHom b.1).1 = b.1 := by
        dsimp only [compHom]; rw [val_centralCompressAlgHom K]
        rcases b.2 with ⟨z0, hz0⟩; rw [← hz0, mul_assoc, he.eq]
      have hb_eq : b = compHom b.1 := (Subtype.ext hb_val).symm
      rw [hb_eq, ← map_mul, ← map_mul, hwRaw_comm b.1]
    have hwB_inv : (ιB wB).unop = wB := by
      dsimp only [wB, ιB, compHom]
      rw [unop_cornerAntiInvolution_centralCompressAlgHom K he hc ι hι]
      congr 1
      dsimp only [wRaw, rP, rPInv, g, gInv, ι]
      rw [map_add, MulOpposite.unop_add, map_mul, MulOpposite.unop_mul,
        map_mul, MulOpposite.unop_mul, map_add, MulOpposite.unop_add,
        map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one,
        PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
          PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
        PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
          PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
        inv_r, inv_r, inv_r, inv_r, neg_neg, neg_neg,
        mul_add, mul_add, add_mul, add_mul, mul_one, mul_one, one_mul, one_mul,
        single_r_mul_single_r, single_r_mul_single_r, single_r_mul_single_r,
        single_r_mul_single_r,
        add_comm (-(d : ZMod (d * m))) (-(m : ZMod (d * m))),
        add_comm (d : ZMod (d * m)) (m : ZMod (d * m))]
      abel
    have hrP_pow_d : rP ^ d = 1 := by
      dsimp only [rP]
      rw [single_r_pow, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self, r_zero,
        MonoidAlgebra.one_def]
    have hrPInv_pow_d : rPInv ^ d = 1 := by
      dsimp only [rPInv]
      rw [single_r_pow, nsmul_eq_mul, mul_neg, ← Nat.cast_mul, ZMod.natCast_self, neg_zero,
        r_zero, MonoidAlgebra.one_def]
    have hxP_pow_d : (1 + rP) ^ d = 0 := by
      have hXpow : (1 - X : K[X]) ^ d = 1 - X ^ d := by
        have : CharP K[X] 2 := Polynomial.charP
        rw [hd_eq]
        simpa using (sub_pow_char_pow (R := K[X]) (p := 2) (n := a) (x := 1) (y := X))
      have hev := congrArg (Polynomial.aeval rP) hXpow
      simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, hrP_pow_d, sub_self] at hev
      rwa [show 1 + rP = 1 - rP by rw [sub_eq_add_neg, hneg_A]]
    have hxPInv_pow_d : (1 + rPInv) ^ d = 0 := by
      have hXpow : (1 - X : K[X]) ^ d = 1 - X ^ d := by
        have : CharP K[X] 2 := Polynomial.charP
        rw [hd_eq]
        simpa using (sub_pow_char_pow (R := K[X]) (p := 2) (n := a) (x := 1) (y := X))
      have hev := congrArg (Polynomial.aeval rPInv) hXpow
      simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, hrPInv_pow_d, sub_self] at hev
      rwa [show 1 + rPInv = 1 - rPInv by rw [sub_eq_add_neg, hneg_A]]
    have hwB_pow_d : wB ^ d = 0 := by
      have hc1 : Commute (1 + rP) g := (Commute.one_left g).add_left (commute_single_r _ _)
      have hc2 : Commute (1 + rPInv) gInv :=
        (Commute.one_left gInv).add_left (commute_single_r _ _)
      have hc12 : Commute ((1 + rP) * g) ((1 + rPInv) * gInv) := by
        have hc_a : Commute (1 + rP) ((1 + rPInv) * gInv) :=
          ((Commute.one_left _).add_left
            ((Commute.one_right _).add_right (commute_single_r _ _))).mul_right
            ((Commute.one_left _).add_left (commute_single_r _ _))
        have hc_b : Commute g ((1 + rPInv) * gInv) :=
          ((Commute.one_right g).add_right (commute_single_r _ _)).mul_right
            (commute_single_r _ _)
        exact hc_a.mul_left hc_b
      have : CharP (MonoidAlgebra K (DihedralGroup (d * m))) 2 :=
        charP_of_injective_algebraMap
          (Algebra.ofId K (MonoidAlgebra K (DihedralGroup (d * m)))).injective 2
      have hwRaw_d : wRaw ^ d = 0 := by
        have hpow_w : wRaw ^ d = wRaw ^ (2 ^ a) := congrArg (wRaw ^ ·) hd_eq
        have hp1 : (1 + rP) ^ (2 ^ a) = 0 := (congrArg ((1 + rP) ^ ·) hd_eq).symm.trans hxP_pow_d
        have hp2 : (1 + rPInv) ^ (2 ^ a) = 0 :=
          (congrArg ((1 + rPInv) ^ ·) hd_eq).symm.trans hxPInv_pow_d
        rw [hpow_w]
        change (((1 + rP) * g) + ((1 + rPInv) * gInv)) ^ (2 ^ a) = 0
        rw [add_pow_char_pow_of_commute (p := 2) (n := a) hc12, hc1.mul_pow, hc2.mul_pow,
          hp1, hp2, zero_mul, zero_mul, add_zero]
      dsimp only [wB]
      rw [← map_pow, hwRaw_d, map_zero]
    have hwB_pow_d1 : wB ^ (d - 1) ≠ 0 := by
      let rPB := compHom rP
      let rPInvB := compHom rPInv
      let xPB := 1 + rPB
      have hcomm_rot (x₁ x₂ : ZMod (d * m)) :
          Commute (compHom (MonoidAlgebra.single (r x₁) 1))
            (compHom (MonoidAlgebra.single (r x₂) 1)) :=
        (commute_single_r x₁ x₂).map compHom
      have hrPInvB_rPB : rPInvB * rPB = 1 := by
        dsimp only [rPB, rPInvB, rP, rPInv]
        rw [← map_mul, single_r_mul_single_r, neg_add_cancel, r_zero, ← MonoidAlgebra.one_def,
          map_one]
      have hxPInvB_eq : 1 + rPInvB = rPInvB * xPB := by
        dsimp only [xPB]; rw [mul_add, mul_one, hrPInvB_rPB, add_comm]
      have hc_rx : Commute rPInvB xPB :=
        (Commute.one_right rPInvB).add_right (hcomm_rot _ _)
      have hc_gx : Commute gInvB xPB :=
        (Commute.one_right gInvB).add_right (hcomm_rot _ _)
      have hwB_fact : wB = xPB * (gB + rPInvB * gInvB) := by
        dsimp only [wB, wRaw]
        simp only [map_add, map_mul, map_one]
        change xPB * gB + (1 + rPInvB) * gInvB = xPB * (gB + rPInvB * gInvB)
        rw [hxPInvB_eq, mul_assoc, ← mul_assoc rPInvB xPB gInvB, hc_rx.eq, mul_assoc, ← mul_add]
      have hv_eq : gB + rPInvB * gInvB = lam • 1 + rPInvB * gInvB * xPB := by
        have h1 : (1 : he.Corner) + rPInvB * xPB = rPInvB := by
          rw [← hxPInvB_eq, ← add_assoc, hadd_B 1, zero_add]
        calc gB + rPInvB * gInvB
            = gB + (1 + rPInvB * xPB) * gInvB := by rw [h1]
          _ = (gB + gInvB) + rPInvB * (xPB * gInvB) := by
              rw [add_mul, one_mul, mul_assoc, add_assoc]
          _ = lam • 1 + rPInvB * gInvB * xPB := by
              rw [hgB_add, hc_gx.symm.eq, mul_assoc]
      let nB : he.Corner := lam⁻¹ • (rPInvB * gInvB * xPB)
      have hnB_pow_d : nB ^ d = 0 := by
        have hxPB_d : xPB ^ d = 0 := by
          dsimp only [xPB, rPB]
          rw [← map_one (f := compHom), ← map_add, ← map_pow, hxP_pow_d, map_zero]
        dsimp only [nB]
        rw [smul_pow, (hc_rx.mul_left hc_gx).mul_pow, hxPB_d, mul_zero, smul_zero]
      have hv_unit : IsUnit (gB + rPInvB * gInvB) := by
        have h1 : gB + rPInvB * gInvB = algebraMap K he.Corner lam * (1 + nB) := by
          rw [← Algebra.smul_def, smul_add, hv_eq]
          dsimp only [nB]
          rw [smul_smul, mul_inv_cancel₀ hlam0, one_smul]
        rw [h1]
        refine ((IsUnit.mk0 lam hlam0).map (algebraMap K he.Corner)).mul ?_
        have hgeom : (1 + nB) * (∑ j ∈ Finset.range d, nB ^ j) = 1 := by
          have h2' := mul_neg_geom_sum nB d
          rw [hnB_pow_d, sub_zero, sub_eq_add_neg, hneg_B] at h2'
          exact h2'
        have hgeom' : (∑ j ∈ Finset.range d, nB ^ j) * (1 + nB) = 1 := by
          have h2' := geom_sum_mul_neg nB d
          rw [hnB_pow_d, sub_zero, sub_eq_add_neg, hneg_B] at h2'
          exact h2'
        exact ⟨⟨1 + nB, ∑ j ∈ Finset.range d, nB ^ j, hgeom, hgeom'⟩, rfl⟩
      have hcomm_xv : Commute xPB (gB + rPInvB * gInvB) := by
        dsimp only [xPB]
        exact (Commute.one_left _).add_left
          ((hcomm_rot _ _).add_right ((hcomm_rot _ _).mul_right (hcomm_rot _ _)))
      rw [hwB_fact, hcomm_xv.mul_pow]
      intro h0
      have hxPB_d1_zero : xPB ^ (d - 1) = 0 :=
        (hv_unit.pow (d - 1)).mul_left_eq_zero.mp h0
      have hval := congrArg Subtype.val hxPB_d1_zero
      dsimp only [xPB, rPB, compHom] at hval
      rw [← map_one (f := centralCompressAlgHom K he hc), ← map_add, ← map_pow,
        val_centralCompressAlgHom K, IsIdempotentElem.Corner.val_zero] at hval
      have hxP_sum : (1 + rP) ^ (d - 1) =
          ∑ i : ZMod d,
            (1 : K) • MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1 := by
        have hXpow : (1 - X : K[X]) ^ d = 1 - X ^ d := by
          have : CharP K[X] 2 := Polynomial.charP
          rw [hd_eq]
          simpa using (sub_pow_char_pow (R := K[X]) (p := 2) (n := a) (x := 1) (y := X))
        have hpoly : (1 - X : K[X]) ^ (d - 1) = ∑ j ∈ Finset.range d, X ^ j := by
          have hne : (1 - X : K[X]) ≠ 0 := fun h ↦ by
            have := congrArg (·.eval 0) h; simp at this
          refine mul_left_cancel₀ hne ?_
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)),
            hXpow, ← geom_sum_mul_neg X d, mul_comm]
        have hev := congrArg (Polynomial.aeval rP) hpoly
        simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, map_sum] at hev
        rw [show 1 + rP = 1 - rP by rw [sub_eq_add_neg, hneg_A], hev,
          ← Fin.sum_univ_eq_sum_range]
        let eFin : Fin d ≃ ZMod d :=
          { toFun := fun j ↦ (j.1 : ZMod d)
            invFun := fun k ↦ ⟨k.val, ZMod.val_lt k⟩
            left_inv := fun j ↦ by ext; exact ZMod.val_natCast_of_lt j.2
            right_inv := fun k ↦ ZMod.natCast_zmod_val k }
        refine Fintype.sum_equiv eFin _ _ fun j ↦ ?_
        have hj : (eFin j).val = j.1 := ZMod.val_natCast_of_lt j.2
        dsimp only [rP]
        rw [one_smul, single_r_pow, nsmul_eq_mul, ← Nat.cast_mul, hj]
      rw [hxP_sum] at hval
      exact mul_ne_zero_of_crt_rotations hcop (fun _ ↦ 1) he_gSpan ⟨0, one_ne_zero⟩ he0 hval
    exact isCellularWith_of_charTwo_quadratic_tower d ιB hfinrank hlam0 hgB_inv
      hgB_add hsB_sq hsB_gB hsB_gInvB hιB_sB hιB_gB hwB_comm hwB_inv hwB_pow_d hwB_pow_d1

private theorem isCellularWith_corner_of_charNeTwo {K : Type*} [Field K] (d m : ℕ) [NeZero d]
    [NeZero m] (hcop : Nat.Coprime d m) (h2 : (2 : K) ≠ 0)
    (hd_case : d = 1 ∨ ∃ p a : ℕ, p.Prime ∧ d = p ^ a ∧ 1 ≤ a ∧ CharP K p)
    {e : MonoidAlgebra K (DihedralGroup (d * m))} (he : IsIdempotentElem e)
    (hc : ∀ b, e * b = b * e)
    (hι : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m)) e).unop = e)
    (he0 : e ≠ 0)
    (he_gSpan : e ∈ span K (Set.range fun j : ZMod m ↦
      MonoidAlgebra.single (r ((j.val * d : ℕ) : ZMod (d * m))) (1 : K)))
    (hfinrank : Module.finrank K he.Corner ≤ 4 * d)
    {lam : K} (hΔ0 : lam ^ 2 - 4 ≠ 0)
    (hzm_e : ((MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1 +
      MonoidAlgebra.single (r (-((d : ℕ) : ZMod (d * m)))) 1) - lam • 1) * e = 0) :
    IsCellularWith K
      (he.cornerAntiInvolution (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m))) hι)
        := by
  classical
  have : NeZero (d * m) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  let ι := PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m))
  let ιB := he.cornerAntiInvolution ι hι
  let compHom := centralCompressAlgHom K he hc
  let r₁ : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (1 : ZMod (d * m))) 1
  let s₀ : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (sr (0 : ZMod (d * m))) 1
  let rP : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r ((m : ℕ) : ZMod (d * m))) 1
  let rPInv : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (-((m : ℕ) : ZMod (d * m)))) 1
  let g : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1
  let gInv : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r (-((d : ℕ) : ZMod (d * m)))) 1
  let gB := compHom g
  let gInvB := compHom gInv
  let sB := compHom s₀
  have hgB_inv : gB * gInvB = 1 := by
    dsimp only [gB, gInvB, g, gInv]
    rw [← map_mul, single_r_mul_single_r, add_neg_cancel, r_zero, ← MonoidAlgebra.one_def, map_one]
  have hgInvB_gB : gInvB * gB = 1 := by
    dsimp only [gB, gInvB, g, gInv]
    rw [← map_mul, single_r_mul_single_r, neg_add_cancel, r_zero, ← MonoidAlgebra.one_def, map_one]
  have hgB_add : gB + gInvB = lam • 1 := by
    dsimp only [gB, gInvB]
    rw [← map_add]
    apply Subtype.ext
    have h0 := hzm_e
    rw [sub_mul, smul_mul_assoc, one_mul] at h0
    dsimp only [compHom, g, gInv]
    rw [val_centralCompressAlgHom K, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one, sub_eq_zero.mp h0]
  have hsB_sq : sB * sB = 1 := by
    dsimp only [sB, s₀]
    rw [← map_mul, MonoidAlgebra.single_mul_single, sr_mul_sr, sub_self, mul_one, r_zero,
      ← MonoidAlgebra.one_def, map_one]
  have hsB_gB : sB * gB = gInvB * sB := by
    dsimp only [sB, gB, gInvB, s₀, g, gInv]
    rw [← map_mul, ← map_mul, single_sr0_mul_single_r, single_r_mul_single_sr0, neg_neg]
  have hsB_gInvB : sB * gInvB = gB * sB := by
    calc sB * gInvB = sB * gInvB * (sB * sB) := by rw [hsB_sq, mul_one]
      _ = (sB * (gInvB * sB)) * sB := by simp only [mul_assoc]
      _ = (sB * (sB * gB)) * sB := by rw [hsB_gB]
      _ = ((sB * sB) * gB) * sB := by simp only [mul_assoc]
      _ = gB * sB := by rw [hsB_sq, one_mul]
  have hιB_sB : (ιB sB).unop = sB := by
    dsimp only [ιB, sB, compHom, s₀]
    rw [unop_cornerAntiInvolution_centralCompressAlgHom K he hc ι hι,
      PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_sr]
  have hιB_gB : (ιB gB).unop = gInvB := by
    dsimp only [ιB, gB, gInvB, compHom, g, gInv]
    rw [unop_cornerAntiInvolution_centralCompressAlgHom K he hc ι hι,
      PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r]
  have hιB_gInvB : (ιB gInvB).unop = gB := by
    dsimp only [ιB, gB, gInvB, compHom, g, gInv]
    rw [unop_cornerAntiInvolution_centralCompressAlgHom K he hc ι hι,
      PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r, neg_neg]
  have : Nontrivial he.Corner :=
    ⟨1, 0, fun h ↦ he0 (by
      have h1 := congrArg Subtype.val h
      rwa [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero] at h1)⟩
  rcases hd_case with hd_eq | ⟨p, a, hp_prime, hd_eq, ha1, hcharP⟩
  · have hfin1 : Module.finrank K he.Corner ≤ 4 * 1 := hd_eq ▸ hfinrank
    exact isCellularWith_of_charNeTwo_quadratic_tower (wB := 0) 1 ιB hfin1 h2 hΔ0 hgB_inv
      hgInvB_gB hgB_add hsB_sq hsB_gB hsB_gInvB hιB_sB hιB_gB hιB_gInvB
      (fun _ ↦ by simp) (by simp) (by simp) (by simp)
  · have : Fact p.Prime := ⟨hp_prime⟩
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact h2 (by simpa using CharP.cast_eq_zero K 2)
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
    have hd_odd : Odd d := hd_eq ▸ hp_odd.pow
    let Δ : K := lam ^ 2 - 4
    let yg : he.Corner := gB - gInvB
    have hyg_sq : yg * yg = Δ • 1 := by
      have hsum_sq : (gB + gInvB) * (gB + gInvB) = (lam ^ 2) • 1 := by
        rw [hgB_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, sq]
      have hdiff : (gB + gInvB) * (gB + gInvB) - yg * yg = (4 : K) • 1 := by
        dsimp only [yg]
        rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, hgB_inv, hgInvB_gB]
        calc gB * gB + 1 + (1 + gInvB * gInvB) - (gB * gB - 1 - (1 - gInvB * gInvB))
            = (1 : he.Corner) + 1 + 1 + 1 := by abel
          _ = (4 : K) • 1 := by
            rw [show (4 : K) = 1 + 1 + 1 + 1 by norm_num]; simp [add_smul]
      dsimp only [Δ]
      rw [sub_smul, ← hsum_sq, ← hdiff, sub_sub_cancel]
    let wRaw : MonoidAlgebra K (DihedralGroup (d * m)) := (rP - rPInv) * (g - gInv)
    let wB : he.Corner := compHom wRaw
    have hwRaw_comm (b : MonoidAlgebra K (DihedralGroup (d * m))) : wRaw * b = b * wRaw := by
      have htop : Algebra.adjoin K
          ({s₀, r₁} : Set (MonoidAlgebra K (DihedralGroup (d * m)))) = ⊤ :=
        adjoin_sr_r_eq_top K (d * m)
      have hb_top : b ∈ (⊤ : Subalgebra K (MonoidAlgebra K (DihedralGroup (d * m)))) := trivial
      rw [← htop] at hb_top
      refine Algebra.adjoin_induction (fun x hx ↦ ?_)
        (fun k ↦ by
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
        (fun a₁ a₂ _ _ h1 h2 ↦ by rw [mul_add wRaw, add_mul _ _ wRaw, h1, h2])
        (fun a₁ a₂ _ _ h1 h2 ↦ by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]) hb_top
      rcases hx with rfl | rfl
      · have hs₀_r (x : ZMod (d * m)) :
            s₀ * MonoidAlgebra.single (r x) 1 = MonoidAlgebra.single (r (-x)) 1 * s₀ := by
          dsimp only [s₀]
          rw [single_sr0_mul_single_r, single_r_mul_single_sr0, neg_neg]
        have h1 : s₀ * (rP - rPInv) = -(rP - rPInv) * s₀ := by
          dsimp only [rP, rPInv]
          rw [mul_sub, hs₀_r, hs₀_r, neg_neg, ← sub_mul, neg_sub]
        have h2' : s₀ * (g - gInv) = -(g - gInv) * s₀ := by
          dsimp only [g, gInv]
          rw [mul_sub, hs₀_r, hs₀_r, neg_neg, ← sub_mul, neg_sub]
        symm
        dsimp only [wRaw]
        rw [← mul_assoc, h1, mul_assoc, h2', ← mul_assoc, neg_mul_neg]
      · have hc_r1 (x : ZMod (d * m)) :
            Commute (MonoidAlgebra.single (r x) (1 : K)) r₁ := commute_single_r x 1
        exact (((hc_r1 _).sub_left (hc_r1 _)).mul_left ((hc_r1 _).sub_left (hc_r1 _))).eq
    have hwB_comm (b : he.Corner) : wB * b = b * wB := by
      have hb_val : (compHom b.1).1 = b.1 := by
        dsimp only [compHom]; rw [val_centralCompressAlgHom K]
        rcases b.2 with ⟨z0, hz0⟩; rw [← hz0, mul_assoc, he.eq]
      have hb_eq : b = compHom b.1 := (Subtype.ext hb_val).symm
      rw [hb_eq, ← map_mul, ← map_mul, hwRaw_comm b.1]
    have hwB_inv : (ιB wB).unop = wB := by
      dsimp only [wB, ιB, compHom]
      rw [unop_cornerAntiInvolution_centralCompressAlgHom K he hc ι hι]
      congr 1
      dsimp only [wRaw, rP, rPInv, g, gInv, ι]
      rw [map_mul, MulOpposite.unop_mul, map_sub, MulOpposite.unop_sub,
        map_sub, MulOpposite.unop_sub,
        PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
          PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
        PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
          PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
        inv_r, inv_r, inv_r, inv_r, neg_neg, neg_neg,
        sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub,
        single_r_mul_single_r, single_r_mul_single_r, single_r_mul_single_r,
        single_r_mul_single_r, single_r_mul_single_r, single_r_mul_single_r,
        single_r_mul_single_r, single_r_mul_single_r,
        add_comm (-(d : ZMod (d * m))) (-(m : ZMod (d * m))),
        add_comm (-(d : ZMod (d * m))) (m : ZMod (d * m)),
        add_comm (d : ZMod (d * m)) (-(m : ZMod (d * m))),
        add_comm (d : ZMod (d * m)) (m : ZMod (d * m))]
      abel
    let rP₂ : MonoidAlgebra K (DihedralGroup (d * m)) :=
      MonoidAlgebra.single (r ((2 * m : ℕ) : ZMod (d * m))) 1
    have hrP₂_pow_d : rP₂ ^ d = 1 := by
      dsimp only [rP₂]
      rw [single_r_pow, nsmul_eq_mul, ← Nat.cast_mul,
        show d * (2 * m) = 2 * (d * m) by ring,
        Nat.cast_mul, ZMod.natCast_self, mul_zero, r_zero, MonoidAlgebra.one_def]
    have hyP_eq : rP - rPInv = rPInv * (rP₂ - 1) := by
      dsimp only [rP, rPInv, rP₂]
      rw [mul_sub, mul_one, single_r_mul_single_r]
      congr 2; congr 1
      push_cast; ring
    have hc_rPInv_rP2 : Commute rPInv (rP₂ - 1) :=
      (commute_single_r _ _).sub_right (Commute.one_right _)
    have hXpow : (1 - X : K[X]) ^ d = 1 - X ^ d := by
      have : CharP K[X] p := Polynomial.charP
      rw [hd_eq]
      simpa using (sub_pow_char_pow (R := K[X]) (p := p) (n := a) (x := 1) (y := X))
    have hyP_pow_d : (rP - rPInv) ^ d = 0 := by
      have hev := congrArg (Polynomial.aeval rP₂) hXpow
      simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, hrP₂_pow_d, sub_self] at hev
      have hw0 : (rP₂ - 1) ^ d = 0 := by
        rw [show rP₂ - 1 = -(1 - rP₂) by abel, neg_pow, hev, mul_zero]
      rw [hyP_eq, hc_rPInv_rP2.mul_pow, hw0, mul_zero]
    have hwB_pow_d : wB ^ d = 0 := by
      have hc_yg : Commute (rP - rPInv) (g - gInv) :=
        ((commute_single_r _ _).sub_left (commute_single_r _ _)).sub_right
          ((commute_single_r _ _).sub_left (commute_single_r _ _))
      dsimp only [wB, wRaw]
      rw [← map_pow, hc_yg.mul_pow, hyP_pow_d, zero_mul, map_zero]
    have hwB_pow_d1 : wB ^ (d - 1) ≠ 0 := by
      have hyg_unit : IsUnit yg :=
        ⟨⟨yg, Δ⁻¹ • yg, by rw [mul_smul_comm, hyg_sq, smul_smul, inv_mul_cancel₀ hΔ0, one_smul],
          by rw [smul_mul_assoc, hyg_sq, smul_smul, inv_mul_cancel₀ hΔ0, one_smul]⟩, rfl⟩
      have hrPInvB_unit : IsUnit (compHom rPInv) :=
        ⟨⟨compHom rPInv, compHom rP, by
          dsimp only [rPInv, rP]
          rw [← map_mul, single_r_mul_single_r, neg_add_cancel, r_zero, ← MonoidAlgebra.one_def,
            map_one],
          by
          dsimp only [rPInv, rP]
          rw [← map_mul, single_r_mul_single_r, add_neg_cancel, r_zero, ← MonoidAlgebra.one_def,
            map_one]⟩, rfl⟩
      have hc_yg_A : Commute (rP - rPInv) (g - gInv) :=
        ((commute_single_r _ _).sub_left (commute_single_r _ _)).sub_right
          ((commute_single_r _ _).sub_left (commute_single_r _ _))
      have hy_eq_map : yg = compHom (g - gInv) := (map_sub compHom g gInv).symm
      have hc_B : Commute (compHom (rP - rPInv)) yg := by
        rw [hy_eq_map]; exact hc_yg_A.map compHom
      have hwB_eq : wB = compHom (rP - rPInv) * yg := by
        dsimp only [wB, wRaw]; rw [map_mul, hy_eq_map]
      rw [hwB_eq, hc_B.mul_pow]
      intro h0
      have hyPB_0 : compHom (rP - rPInv) ^ (d - 1) = 0 :=
        (hyg_unit.pow _).mul_left_eq_zero.mp h0
      have hc_B2 : Commute (compHom rPInv) (compHom (rP₂ - 1)) :=
        hc_rPInv_rP2.map compHom
      rw [hyP_eq, map_mul, hc_B2.mul_pow] at hyPB_0
      have hrP2B_0 : compHom (rP₂ - 1) ^ (d - 1) = 0 :=
        (hrPInvB_unit.pow _).mul_right_eq_zero.mp hyPB_0
      have h1mrP2_0 : compHom ((1 - rP₂) ^ (d - 1)) = 0 := by
        have heven : Even (d - 1) := by
          rcases hd_odd with ⟨q, hq⟩
          refine ⟨q, by omega⟩
        rcases heven with ⟨q, hq⟩
        have hneg_pow : (rP₂ - 1) ^ (d - 1) = (1 - rP₂) ^ (d - 1) := by
          rw [show rP₂ - 1 = -(1 - rP₂) by abel, hq, ← two_mul, pow_mul, neg_sq, ← pow_mul]
        rw [← hneg_pow, map_pow]
        exact hrP2B_0
      have hval := congrArg Subtype.val h1mrP2_0
      dsimp only [compHom] at hval
      rw [val_centralCompressAlgHom K, IsIdempotentElem.Corner.val_zero] at hval
      have h1mrP2_sum : (1 - rP₂) ^ (d - 1) =
          ∑ i : ZMod d,
            (1 : K) • MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) 1 := by
        have hpoly : (1 - X : K[X]) ^ (d - 1) = ∑ j ∈ Finset.range d, X ^ j := by
          have hne : (1 - X : K[X]) ≠ 0 := fun h ↦ by
            have := congrArg (·.eval 0) h; simp at this
          refine mul_left_cancel₀ hne ?_
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)),
            hXpow, ← geom_sum_mul_neg X d, mul_comm]
        have hev := congrArg (Polynomial.aeval rP₂) hpoly
        simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, map_sum] at hev
        rw [hev, ← Fin.sum_univ_eq_sum_range]
        have hcop2 : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hd_odd
        have hu2 : (2 : ZMod d) = (ZMod.unitOfCoprime 2 hcop2 : ZMod d) := by simp
        let e2 : Fin d ≃ ZMod d :=
          { toFun := fun j ↦ ((2 * j.1 : ℕ) : ZMod d)
            invFun := fun k ↦
              ⟨((ZMod.unitOfCoprime 2 hcop2)⁻¹ * k).val, ZMod.val_lt _⟩
            left_inv := fun j ↦ by
              ext
              dsimp only
              have hz : (((ZMod.unitOfCoprime 2 hcop2)⁻¹ : (ZMod d)ˣ) *
                  ((2 * j.1 : ℕ) : ZMod d)) = (j.1 : ZMod d) := by
                rw [Nat.cast_mul, Nat.cast_two, ← mul_assoc, mul_comm _ (2 : ZMod d), hu2,
                  Units.mul_inv, one_mul]
              exact (congrArg ZMod.val hz).trans (ZMod.val_natCast_of_lt j.2)
            right_inv := fun k ↦ by
              dsimp only
              rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val, ← mul_assoc, hu2,
                Units.mul_inv, one_mul] }
        refine Fintype.sum_equiv e2 _ _ fun j ↦ ?_
        have he2_j : e2 j = ((2 * j.1 : ℕ) : ZMod d) := rfl
        dsimp only [rP₂]
        rw [one_smul, single_r_pow, nsmul_eq_mul, ← Nat.cast_mul, he2_j]
        congr 1; congr 1
        have hle : ((2 * j.1 : ℕ) : ZMod d).val ≤ 2 * j.1 := by
          rw [ZMod.val_natCast d]
          exact Nat.mod_le (2 * j.1) d
        have hmod : d ∣ 2 * j.1 - ((2 * j.1 : ℕ) : ZMod d).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, ZMod.natCast_zmod_val, sub_self]
        obtain ⟨q, hq⟩ := hmod
        have heq_nat : j.1 * (2 * m) =
            ((2 * j.1 : ℕ) : ZMod d).val * m + q * (d * m) := by
          have h2j : 2 * j.1 = ((2 * j.1 : ℕ) : ZMod d).val + d * q := by omega
          calc j.1 * (2 * m) = (2 * j.1) * m := by ring
            _ = (((2 * j.1 : ℕ) : ZMod d).val + d * q) * m := congrArg (· * m) h2j
            _ = ((2 * j.1 : ℕ) : ZMod d).val * m + q * (d * m) := by ring
        have hq0 : ((q * (d * m) : ℕ) : ZMod (d * m)) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rw [heq_nat, Nat.cast_add, hq0, add_zero]
      rw [h1mrP2_sum] at hval
      exact mul_ne_zero_of_crt_rotations hcop (fun _ ↦ 1) he_gSpan ⟨0, one_ne_zero⟩ he0 hval
    exact isCellularWith_of_charNeTwo_quadratic_tower d ιB hfinrank h2 hΔ0
      hgB_inv hgInvB_gB hgB_add hsB_sq hsB_gB hsB_gInvB hιB_sB hιB_gB hιB_gInvB
      hwB_comm hwB_inv hwB_pow_d hwB_pow_d1

/-! ### 5. Coprime Gluing and Main Converse Splitting Theorem -/

private theorem isCellularWith_of_coprime_decomp {K : Type*} [Field K] (d m : ℕ) [NeZero d]
    [NeZero m] (hcop : Nat.Coprime d m) (hmK : (m : K) ≠ 0)
    (hd_cell : IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d)))
    (hd_case : d = 1 ∨ ∃ p a : ℕ, p.Prime ∧ d = p ^ a ∧ 1 ≤ a ∧ CharP K p)
    (hsp : (minpoly K (dihedralTrace K (d * m))).Splits) :
    IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (d * m))) := by
  classical
  obtain ⟨S, ε, hε_idem, hε_orth, hε_sum, hε_comm, hε_inv, hε_ne, hε_gSpan, hzm_e, hg2_e,
    hg_sq_zero⟩ := exists_lagrange_idempotents_of_splits d m hmK hsp
  refine IsCellularWith.of_orthogonal_central_idempotents ε hε_idem hε_orth hε_sum hε_comm hε_inv
    fun lam ↦ ?_
  let g : MonoidAlgebra K (DihedralGroup (d * m)) :=
    MonoidAlgebra.single (r ((d : ℕ) : ZMod (d * m))) 1
  have hfinrank := finrank_corner_le_four_mul d m hcop (hε_idem lam) (hε_comm lam) lam.1
    (hg2_e lam)
  have hsq_sub (δ : K) :
      ((g - δ • 1) * ε lam) * ((g - δ • 1) * ε lam) =
        (g ^ 2 - (2 * δ) • g + (δ ^ 2) • 1) * ε lam := by
    have hcomm_ge : (g - δ • 1) * ε lam = ε lam * (g - δ • 1) := (hε_comm lam _).symm
    have h1 : (g - δ • 1) * (g - δ • 1) = g ^ 2 - (2 * δ) • g + (δ ^ 2) • 1 := by
      rw [sq, sq, sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        mul_smul_comm, smul_mul_assoc, one_mul, smul_smul, two_mul, add_smul]
      abel
    calc ((g - δ • 1) * ε lam) * ((g - δ • 1) * ε lam)
        = (g - δ • 1) * ((ε lam * (g - δ • 1)) * ε lam) := by simp only [mul_assoc]
      _ = (g - δ • 1) * (((g - δ • 1) * ε lam) * ε lam) := by rw [← hcomm_ge]
      _ = ((g - δ • 1) * (g - δ • 1)) * (ε lam * ε lam) := by simp only [mul_assoc]
      _ = (g ^ 2 - (2 * δ) • g + (δ ^ 2) • 1) * ε lam := by rw [(hε_idem lam).eq, h1]
  by_cases h2 : (2 : K) = 0
  · have hchar2 : CharP K 2 := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp_prime | hp0
      · have h0 : ((2 : ℕ) : K) = 0 := by simpa using h2
        have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp h0
        have heq : ringChar K = 2 :=
          ((Nat.Prime.dvd_iff_eq Nat.prime_two hp_prime.ne_one).mp hdvd).symm
        exact heq ▸ ringChar.charP K
      · have : CharZero K := @CharP.charP_to_charZero K _ (hp0 ▸ ringChar.charP K)
        exact False.elim (two_ne_zero h2)
    by_cases hlam0 : lam.1 = 0
    · refine isCellularWith_corner_of_scalar_rot d m hcop hd_cell (hε_idem lam) (hε_comm lam)
        (hε_inv lam) (hε_ne lam) (hε_gSpan lam) 1 (hg_sq_zero lam 1 ?_)
      rw [hsq_sub 1, h2, zero_mul, one_pow, one_smul, ← hlam0]
      exact hg2_e lam
    · have hd_pow2 : ∃ a : ℕ, d = 2 ^ a := by
        rcases hd_case with hd_eq | ⟨p, a, _, hd_eq, _, hcharP⟩
        · exact ⟨0, by simp [hd_eq]⟩
        · exact ⟨a, (CharP.eq K hcharP hchar2) ▸ hd_eq⟩
      obtain ⟨a, hd_eq⟩ := hd_pow2
      exact isCellularWith_corner_of_charTwo_primePow d m a hd_eq hcop (hε_idem lam)
        (hε_comm lam) (hε_inv lam) (hε_ne lam) (hε_gSpan lam) hfinrank hlam0 (hzm_e lam)
  · by_cases hΔ0 : lam.1 ^ 2 - 4 = 0
    · have hfac : (lam.1 - 2) * (lam.1 + 2) = 0 := by
        calc (lam.1 - 2) * (lam.1 + 2) = lam.1 ^ 2 - 4 := by ring
          _ = 0 := hΔ0
      rcases mul_eq_zero.mp hfac with hlam2 | hlam_neg2
      · have hlam : lam.1 = 2 := sub_eq_zero.mp hlam2
        refine isCellularWith_corner_of_scalar_rot d m hcop hd_cell (hε_idem lam) (hε_comm lam)
          (hε_inv lam) (hε_ne lam) (hε_gSpan lam) 1 (hg_sq_zero lam 1 ?_)
        rw [hsq_sub 1, mul_one, one_pow, one_smul, ← hlam]
        exact hg2_e lam
      · have hlam : lam.1 = -2 := eq_neg_of_add_eq_zero_left hlam_neg2
        refine isCellularWith_corner_of_scalar_rot d m hcop hd_cell (hε_idem lam) (hε_comm lam)
          (hε_inv lam) (hε_ne lam) (hε_gSpan lam) (-1) (hg_sq_zero lam (-1) ?_)
        rw [hsq_sub (-1), mul_neg_one, neg_one_sq, one_smul, ← hlam]
        exact hg2_e lam
    · exact isCellularWith_corner_of_charNeTwo d m hcop h2 hd_case (hε_idem lam) (hε_comm lam)
        (hε_inv lam) (hε_ne lam) (hε_gSpan lam) hfinrank hΔ0 (hzm_e lam)

/-- **Converse splitting theorem for dihedral group algebras**: over any field `K` and any `n ≥ 1`,
if the minimal polynomial of `dihedralTrace K n = single (r 1) 1 + single (r (-1)) 1` splits into
linear factors over `K`, then `MonoidAlgebra K (DihedralGroup n)` is cellular with respect to
group inversion `PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)`. -/
theorem isCellularWith_of_minpoly_splits {K : Type*} [Field K] (n : ℕ) [NeZero n]
    (hsp : (minpoly K (dihedralTrace K n)).Splits) :
    IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)) := by
  let p := ringChar K
  have hchar : CharP K p := ringChar.charP K
  rcases CharP.char_is_prime_or_zero K p with hp | hp0
  · let a := n.factorization p
    let d := p ^ a
    let m := n / d
    have hd_dvd : d ∣ n := Nat.ordProj_dvd n p
    have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd
    have : NeZero d := ⟨pow_ne_zero a hp.ne_zero⟩
    have hm_ne : m ≠ 0 := fun hm0 ↦ NeZero.ne n (by rw [← hdm, hm0, mul_zero])
    have : NeZero m := ⟨hm_ne⟩
    have hnot_dvd : ¬ (p ∣ m) := Nat.not_dvd_ordCompl hp (NeZero.ne n)
    have hcop : Nat.Coprime d m := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left a
    have hmK : (m : K) ≠ 0 := fun hm0 ↦ hnot_dvd ((CharP.cast_eq_zero_iff K p m).mp hm0)
    have : Fact p.Prime := ⟨hp⟩
    have hd_cell : IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d)) :=
      isCellularWith_of_primePower p a
    have hd_case : d = 1 ∨ ∃ p' a' : ℕ, p'.Prime ∧ d = p' ^ a' ∧ 1 ≤ a' ∧ CharP K p' := by
      rcases eq_or_ne a 0 with ha0 | ha0
      · left; dsimp only [d]; rw [ha0, pow_zero]
      · right; exact ⟨p, a, hp, rfl, Nat.one_le_iff_ne_zero.mpr ha0, hchar⟩
    have hsp' : (minpoly K (dihedralTrace K (d * m))).Splits := by rwa [hdm]
    have hres := isCellularWith_of_coprime_decomp d m hcop hmK hd_cell hd_case hsp'
    exact hdm ▸ hres
  · have : CharZero K := @CharP.charP_to_charZero K _ (hp0 ▸ hchar)
    have hmK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hd_cell : IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup 1)) :=
      isCellularWith_of_isPrimitiveRoot 1 (by simp) IsPrimitiveRoot.one
    have h1n : 1 * n = n := one_mul n
    have hsp' : (minpoly K (dihedralTrace K (1 * n))).Splits := by rwa [h1n]
    have hres := isCellularWith_of_coprime_decomp 1 n (Nat.coprime_one_left n) hmK hd_cell
      (Or.inl rfl) hsp'
    exact h1n ▸ hres

end DihedralGroup
