module

public import PaperLib.NumberTheory.LSeries.SubringZeta.FiberConstruct

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Liu's Ideal-Quotient Fiber Bijection, Fiber Cardinality, and Surjectivity

This module completes Liu's ideal-quotient fiber bijection on $\mathbb{Z}^{n+2} =
(\mathrm{Fin}\ (n + 2) \to \mathbb{Z})$: for any prime $p$ and any unital subring
$S \le \mathbb{Z}^{n+2}$ of index $p^e$, the assignment $c \mapsto L_c$ (`liuFiberSubring`) from
`FiberConstruct` is injective and surjective onto the fiber of
$L \mapsto \frac{1}{p}\mathfrak{m}_{\tau_p(L)}$ over $S$. Consequently, every fiber has exact
cardinality $p^n$ and `liuQuotientSubring` is surjective onto all index-$p^e$ subrings.

## Main declarations

* `NumberTheory.liuFiberSubring_injective`, `NumberTheory.liuFiberSubring_surjective`,
  `NumberTheory.liuFiberSubring_bijective`.
* `NumberTheory.liuQuotientSubringFiberEquiv`,
  `NumberTheory.liuQuotientSubringFiberEquiv_apply`.
* `NumberTheory.liu_idealQuotient_card_fiber`: exact fiber cardinality $p^n$.
* `NumberTheory.liu_idealQuotient_surjective`: surjectivity of `liuQuotientSubring`.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory

section QuotientFiber

open Subring

/-- The map `c ↦ liuFiberSubring hp hS c` is injective on `Fin n → ZMod p`. -/
theorem liuFiberSubring_injective {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    Function.Injective (liuFiberSubring hp hS : (Fin n → ZMod p) → Subring (Fin (n + 2) → ℤ)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  let B := fiberBasisMatrix hp hS
  have hinjB := fiberBasisMatrix_mulVecLin_injective hp hS
  let y := fiberOneCoords hp hS
  intro c₁ c₂ hL_eq
  ext j
  let v : Fin (n + 2) → ℤ :=
    Pi.single j.succ.castSucc (1 : ℤ) - ((c₁ j).val : ℤ) • Pi.single 0 (1 : ℤ)
  have hφ_v : ∀ c : Fin n → ZMod p, fiberChar y c v = c j - c₁ j := fun c ↦ by
    rw [fiberChar_apply]
    have hj0 : (Pi.single j.succ.castSucc (1 : ℤ) : Fin (n + 2) → ℤ) 0 = 0 := by
      rw [Pi.single_eq_of_ne]; simp [Fin.ext_iff]
    have hjlast :
        (Pi.single j.succ.castSucc (1 : ℤ) : Fin (n + 2) → ℤ) (Fin.last (n + 1)) = 0 := by
      rw [Pi.single_eq_of_ne]; exact (Fin.castSucc_lt_last j.succ).ne.symm
    have he0last : (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) (Fin.last (n + 1)) = 0 := by
      rw [Pi.single_eq_of_ne]; simp [Fin.ext_iff]
    have he0mid : ∀ k : Fin n, (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) k.succ.castSucc = 0 :=
      fun k ↦ by rw [Pi.single_eq_of_ne]; simp [Fin.ext_iff]
    have hjmid : ∑ k : Fin n, c k *
        ((Pi.single j.succ.castSucc (1 : ℤ) : Fin (n + 2) → ℤ) k.succ.castSucc : ZMod p) =
        c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        have hne : k.succ.castSucc ≠ j.succ.castSucc :=
          fun h' ↦ hk (Fin.ext (by simpa using congrArg Fin.val h'))
        rw [Pi.single_eq_of_ne hne, Int.cast_zero, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    have he0sum : ∑ k : Fin n, c k * ((c₁ j).val : ZMod p) *
        ((Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) k.succ.castSucc : ZMod p) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [he0mid k, Int.cast_zero, mul_zero]
    have hv0 : ((v 0 : ℤ) : ZMod p) = -c₁ j := by
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj0, Pi.single_eq_same, mul_one,
        zero_sub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hvlast : ((v (Fin.last (n + 1)) : ℤ) : ZMod p) = 0 := by
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hjlast, he0last, mul_zero,
        sub_self, Int.cast_zero]
    have hvmid : (∑ k : Fin n, c k * (v k.succ.castSucc : ZMod p)) = c j := by
      calc ∑ k : Fin n, c k * (v k.succ.castSucc : ZMod p)
          = ∑ k : Fin n, (c k * ((Pi.single j.succ.castSucc (1 : ℤ) :
              Fin (n + 2) → ℤ) k.succ.castSucc : ZMod p) -
              c k * ((c₁ j).val : ZMod p) *
                ((Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) k.succ.castSucc : ZMod p)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
              Int.cast_natCast]
            ring
        _ = ∑ k : Fin n, c k * ((Pi.single j.succ.castSucc (1 : ℤ) :
              Fin (n + 2) → ℤ) k.succ.castSucc : ZMod p) -
            ∑ k : Fin n, c k * ((c₁ j).val : ZMod p) *
              ((Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) k.succ.castSucc : ZMod p) := by
            rw [Finset.sum_sub_distrib]
        _ = c j := by rw [hjmid, he0sum, sub_zero]
    rw [hv0, hvlast, hvmid, mul_zero, sub_zero]
    ring
  have hv₁ : fiberChar y c₁ v = 0 := by rw [hφ_v c₁, sub_self]
  have hmem₁ : (p : ℤ) • (B *ᵥ v) ∈ fiberKernelSubgroup hp hS c₁ :=
    (mem_fiberKernelSubgroup hp hS).mpr ⟨v, hv₁, rfl⟩
  have hmem₂ : (p : ℤ) • (B *ᵥ v) ∈ fiberKernelSubgroup hp hS c₂ :=
    (mem_fiberKernelSubgroup_iff_mem_liuFiberSubring_and_pSMul hp hS c₂ _).mpr
      ⟨hL_eq ▸ ((mem_fiberKernelSubgroup_iff_mem_liuFiberSubring_and_pSMul hp hS c₁ _).mp hmem₁).1,
        fiberKernelSubgroup_le_pSMul hp hS c₁ hmem₁⟩
  obtain ⟨v₂, hv₂, hv_eq⟩ := (mem_fiberKernelSubgroup hp hS).mp hmem₂
  have hv_eq' : v₂ = v := hinjB (funext fun i ↦ mul_left_cancel₀ hpZ (by
    have hi := congrFun hv_eq i
    simpa [Pi.smul_apply, smul_eq_mul] using hi.symm))
  rw [hv_eq', hφ_v c₂] at hv₂
  exact (sub_eq_zero.mp hv₂).symm

/-- Every subring `L` in the fiber of `liuQuotientSubring` over `S` equals
`liuFiberSubring hp hS c` for some `c : Fin n → ZMod p`. -/
theorem liuFiberSubring_surjective {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    Function.Surjective (fun c : Fin n → ZMod p ↦
      (⟨liuFiberSubring hp hS c, liuFiberSubring_mem_fiber hp hS c⟩ :
        {L : Subring (Fin (n + 2) → ℤ) //
          L.toAddSubgroup.index = p ^ (e + (n + 2)) ∧ L.IsIrreducible p ∧
          (L.map (projTailRingHom (n + 1))).IsFullAt p ∧
          (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L ∧
          invPMultipleSubgroup p (tauSubring p L) = S.toAddSubgroup})) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  let B := fiberBasisMatrix hp hS
  have hB_HNF := fiberBasisMatrix_isColHermiteNormalForm hp hS
  have hB_lat := intLatticeSubgroup_fiberBasisMatrix hp hS
  let y := fiberOneCoords hp hS
  let pS : AddSubgroup (Fin (n + 2) → ℤ) := S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))
  rintro ⟨L, hidx, hIrr, hfull, hnot, hinv⟩
  have htau_props := tauSubring_props hp hidx hIrr hnot
  have hm_tau_eq : (tauSubring p L).pMultipleSubgroup p = pS := by
    ext x
    rw [mem_pMultipleSubgroup]
    constructor
    · rintro ⟨hx, hdvd⟩
      have hx_eq : (p : ℤ) • (fun i ↦ x i / (p : ℤ)) = x :=
        funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
      refine ⟨fun i ↦ x i / (p : ℤ), ?_, hx_eq⟩
      change (fun i ↦ x i / (p : ℤ)) ∈ S.toAddSubgroup
      rw [← hinv, mem_invPMultipleSubgroup, hx_eq]
      exact hx
    · rintro ⟨s, hs, rfl⟩
      have hs' : s ∈ invPMultipleSubgroup p (tauSubring p L) := by rw [hinv]; exact hs
      exact ⟨mem_invPMultipleSubgroup.mp hs', fun i ↦ dvd_mul_right _ _⟩
  have hmL_le : L.pMultipleSubgroup p ≤ pS := by
    rw [← hm_tau_eq]
    intro x hx
    rw [mem_pMultipleSubgroup] at hx ⊢
    exact ⟨le_tauSubring p L hx.1, hx.2⟩
  have hmL_idx : (L.pMultipleSubgroup p).relIndex L.toAddSubgroup = p := by
    let ψ₀ : L.toAddSubgroup →+ ZMod p :=
      { toFun := fun x ↦ (x.1 0 : ZMod p)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
    have hψ₀_surj : Function.Surjective ψ₀ := fun a ↦ by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      exact ⟨⟨k • 1, L.zsmul_mem L.one_mem k⟩, by simp [ψ₀]⟩
    have hψ₀_ker : ψ₀.ker = (L.pMultipleSubgroup p).addSubgroupOf L.toAddSubgroup := by
      ext ⟨x, hx⟩
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_pMultipleSubgroup]
      refine ⟨fun h0 ↦ ⟨hx, fun i ↦ ?_⟩, fun ⟨_, hdvd⟩ ↦ ?_⟩
      · have hirr := hIrr x hx i 0
        have hx0 : ((x 0 : ℤ) : ZMod p) = 0 := h0
        rw [hx0] at hirr
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hirr
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd 0)
    change Nat.card (L.toAddSubgroup ⧸ (L.pMultipleSubgroup p).addSubgroupOf L.toAddSubgroup) = p
    rw [← hψ₀_ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ₀ hψ₀_surj).toEquiv,
      Nat.card_zmod]
  have hmL_rel_pS : (L.pMultipleSubgroup p).relIndex pS = p := by
    have ht1 := AddSubgroup.relIndex_mul_relIndex (L.pMultipleSubgroup p) L.toAddSubgroup
      (tauSubring p L).toAddSubgroup (pMultipleSubgroup_le p L) (le_tauSubring p L)
    have ht2 := AddSubgroup.relIndex_mul_relIndex (L.pMultipleSubgroup p) pS
      (tauSubring p L).toAddSubgroup hmL_le (hm_tau_eq ▸ pMultipleSubgroup_le p (tauSubring p L))
    have htau4 := htau_props.2.2.2.1
    rw [hm_tau_eq] at htau4
    rw [hmL_idx, htau_props.1] at ht1
    rw [htau4, ← ht1] at ht2
    exact Nat.mul_right_cancel hp.pos ht2
  have hp_pS_le_L : pS.map (zsmulAddGroupHom (p : ℤ)) ≤ L.pMultipleSubgroup p := by
    rintro _ ⟨x, hx, rfl⟩
    have hord : (p : ℕ) • (QuotientAddGroup.mk ⟨x, hx⟩ :
        pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS) = 0 := by
      have hne0 : Nat.card (pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS) ≠ 0 := by
        change (L.pMultipleSubgroup p).relIndex pS ≠ 0
        rw [hmL_rel_pS]; exact hp.ne_zero
      have _ : Finite (pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS) :=
        Nat.finite_of_card_ne_zero hne0
      let _ : Fintype (pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS) := Fintype.ofFinite _
      have hcardQ : Fintype.card (pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS) = p := by
        rw [← Nat.card_eq_fintype_card]; exact hmL_rel_pS
      simpa [hcardQ] using (card_nsmul_eq_zero :
        Fintype.card (pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS) •
          (QuotientAddGroup.mk ⟨x, hx⟩ : pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS) = 0)
    have hord' : (QuotientAddGroup.mk ((p : ℕ) • (⟨x, hx⟩ : pS)) :
        pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS) = 0 :=
      (map_nsmul (QuotientAddGroup.mk' ((L.pMultipleSubgroup p).addSubgroupOf pS))
        p ⟨x, hx⟩).trans hord
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hord'
    exact_mod_cast hord'
  have hB0_not : (p : ℤ) • B.col 0 ∉ L := by
    intro hmem
    have hLfin : L.toAddSubgroup.FiniteIndex :=
      AddSubgroup.finiteIndex_iff.mpr (hidx.symm ▸ (pow_pos hp.pos _).ne')
    let A := L.toAddSubgroup.hermiteNormalForm hLfin
    have hA_irr : A.IsIrreducibleSubringMatrix p :=
      (L.isIrreducible_iff_hermiteNormalForm hp hLfin).mp hIrr
    have hA_lat : Matrix.intLatticeSubgroup A = L.toAddSubgroup :=
      L.toAddSubgroup.intLatticeSubgroup_hermiteNormalForm hLfin
    let d : ℤ := A 0 0 / (p : ℤ)
    have hpd : (p : ℤ) * d = A 0 0 := Int.mul_ediv_cancel' (hA_irr.diag_dvd (by simp))
    have hd_not : d • Pi.single 0 (1 : ℤ) ∉ L := by
      intro hd_L
      have hzero : ∀ r : Fin (n + 2), 0 < r →
          (d • (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ)) r = 0 :=
        fun r hr ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hr.ne', smul_zero]
      have hdvd :=
        (hA_irr.isColHermiteNormalForm.isUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero
          (fun i ↦ (hA_irr.isColHermiteNormalForm.diag_pos i).ne') hzero).mp
          (hA_lat.symm ▸ hd_L)
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← hpd] at hdvd
      have hpos : 0 < d := by
        have := hA_irr.isColHermiteNormalForm.diag_pos 0
        nlinarith
      have hp_le : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one
        ((mul_dvd_mul_iff_right hpos.ne').mp (by simpa [one_mul] using hdvd))
      exact hp.one_lt.not_ge (by exact_mod_cast hp_le)
    have hd_tau : d • Pi.single 0 (1 : ℤ) ∈ tauSubring p L := by
      refine ⟨0, L.zero_mem, d, ?_, by simp⟩
      have hcolA : A.col 0 = A 0 0 • Pi.single 0 (1 : ℤ) := by
        ext r; induction r using Fin.cases with
        | zero => simp
        | succ r' =>
          simp [Matrix.col_apply, hA_irr.isColHermiteNormalForm.eq_zero_of_lt (Fin.succ_pos r')]
      rw [hpd, ← hcolA, ← Subring.mem_toAddSubgroup, ← hA_lat]
      exact Matrix.col_mem_intLatticeSubgroup A 0
    have hd_pS : d • Pi.single 0 (1 : ℤ) ∈ pS := by
      rw [← hm_tau_eq, mem_pMultipleSubgroup]
      have hp2 : (p : ℤ) ^ 2 ∣ A 0 0 := by
        have hdet : A.det = (p : ℤ) ^ (e + (n + 2)) := by
          rw [AddSubgroup.det_hermiteNormalForm_eq_index, hidx, Nat.cast_pow]
        have hA00_dvd : (A 0 0).natAbs ∣ p ^ (e + (n + 2)) := by
          have h1 : A 0 0 ∣ A.det := by
            rw [hA_irr.isColHermiteNormalForm.det_eq_prod]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)
          rw [hdet, ← Nat.cast_pow] at h1
          rw [← Int.natCast_dvd_natCast,
            Int.natAbs_of_nonneg (hA_irr.isColHermiteNormalForm.diag_pos 0).le]
          exact h1
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hA00_dvd
        have hk0 : k ≠ 0 := fun h0 ↦ by
          have := hA_irr.one_lt_diag (i := 0) (by simp)
          rw [h0, pow_zero] at hk
          have h1 : A 0 0 = 1 := by
            rw [← Int.natAbs_of_nonneg (hA_irr.isColHermiteNormalForm.diag_pos 0).le, hk]; rfl
          omega
        have hk1 : k ≠ 1 := fun h1 ↦ by
          rw [h1, pow_one] at hk
          apply hnot
          have hcolA : (p : ℤ) • Pi.single 0 (1 : ℤ) = A.col 0 := by
            ext r; induction r using Fin.cases with
            | zero =>
              simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Matrix.col_apply]
              exact (by rw [← Int.natAbs_of_nonneg (hA_irr.isColHermiteNormalForm.diag_pos 0).le,
                hk] : A 0 0 = p).symm
            | succ r' =>
              simp [hA_irr.isColHermiteNormalForm.eq_zero_of_lt (Fin.succ_pos r')]
          rw [← Subring.mem_toAddSubgroup, ← hA_lat, hcolA]
          exact Matrix.col_mem_intLatticeSubgroup A 0
        have hA00_eq : A 0 0 = (p : ℤ) ^ k := by
          rw [← Int.natAbs_of_nonneg (hA_irr.isColHermiteNormalForm.diag_pos 0).le, hk,
            Nat.cast_pow]
        exact hA00_eq ▸ pow_dvd_pow (p : ℤ) (by omega : 2 ≤ k)
      rw [← hpd, sq] at hp2
      have hpd_dvd : (p : ℤ) ∣ d := (mul_dvd_mul_iff_left hpZ).mp hp2
      refine ⟨hd_tau, fun i ↦ ?_⟩
      induction i using Fin.cases <;> simp [hpd_dvd]
    obtain ⟨s, hs, hs_eq⟩ := hd_pS
    have hzero_s : ∀ r : Fin (n + 2), 0 < r → s r = 0 := fun r hr ↦ mul_left_cancel₀ hpZ (by
      have hr' := congrFun hs_eq r
      simp only [zsmulAddGroupHom_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hr.ne', mul_zero] at hr'
      exact hr'.trans (mul_zero _).symm)
    have hs_A : B 0 0 ∣ s 0 :=
      (hB_HNF.isUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero
        (fun i ↦ (hB_HNF.diag_pos i).ne') hzero_s).mp
        (hB_lat.symm ▸ (hs : s ∈ S.toAddSubgroup))
    obtain ⟨k, hk⟩ := hs_A
    have hd_col : d • Pi.single 0 (1 : ℤ) = k • ((p : ℤ) • B.col 0) := by
      ext r; induction r using Fin.cases with
      | zero =>
        have h0 := congrFun hs_eq 0
        simp only [zsmulAddGroupHom_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          mul_one, hk, Matrix.col_apply] at h0 ⊢
        linarith
      | succ r' =>
        simp [B, hB_HNF.eq_zero_of_lt (Fin.succ_pos r')]
    exact hd_not (hd_col ▸ L.zsmul_mem hmem k)
  have hB0_pS : (p : ℤ) • B.col 0 ∈ pS :=
    ⟨B.col 0, hB_lat ▸ Matrix.col_mem_intLatticeSubgroup B 0, rfl⟩
  let Q := pS ⧸ (L.pMultipleSubgroup p).addSubgroupOf pS
  let qB0 : Q := QuotientAddGroup.mk ⟨(p : ℤ) • B.col 0, hB0_pS⟩
  have hkill : (p : ℤ) • qB0 = 0 := by
    have hk1 : (QuotientAddGroup.mk ((p : ℤ) • (⟨(p : ℤ) • B.col 0, hB0_pS⟩ : pS)) : Q) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact hp_pS_le_L ⟨(p : ℤ) • B.col 0, hB0_pS, rfl⟩
    exact (map_zsmul (QuotientAddGroup.mk' ((L.pMultipleSubgroup p).addSubgroupOf pS))
      (p : ℤ) ⟨(p : ℤ) • B.col 0, hB0_pS⟩).symm.trans hk1
  let g_hom : ZMod p →+ Q :=
    { toFun := fun a ↦ (a.val : ℤ) • qB0
      map_zero' := by simp
      map_add' := fun a b ↦ by
        have hsub : ((a + b).val : ℤ) - ((a.val : ℤ) + (b.val : ℤ)) =
            -(((a.val : ℤ) + (b.val : ℤ)) / (p : ℤ)) * (p : ℤ) := by
          have hm : ((a + b).val : ℤ) = ((a.val : ℤ) + (b.val : ℤ)) % (p : ℤ) := by
            rw [ZMod.val_add]; push_cast; rfl
          have hdiv := Int.emod_add_mul_ediv ((a.val : ℤ) + (b.val : ℤ)) (p : ℤ)
          linarith
        have hsub_z : (((a + b).val : ℤ) - ((a.val : ℤ) + (b.val : ℤ))) • qB0 = 0 := by
          rw [hsub, mul_smul, hkill, smul_zero]
        rw [sub_smul, add_smul, sub_eq_zero] at hsub_z
        exact hsub_z }
  have hg_inj : Function.Injective g_hom := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h ↦ ha0 (by
      have := ZMod.natCast_zmod_val a; rw [h, Nat.cast_zero] at this; exact this.symm))
    have hcop : IsCoprime (a.val : ℤ) (p : ℤ) := by
      exact_mod_cast
        (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt ha_pos (ZMod.val_lt a))).symm.isCoprime
    rcases hcop with ⟨u, v, huv⟩
    have h0 : qB0 = 0 := by
      calc qB0
          = (1 : ℤ) • qB0 := (one_smul _ _).symm
        _ = (u * (a.val : ℤ) + v * (p : ℤ)) • qB0 := by rw [huv]
        _ = u • (g_hom a) + v • ((p : ℤ) • qB0) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]; rfl
        _ = 0 := by rw [ha, hkill, smul_zero, smul_zero, add_zero]
    change (QuotientAddGroup.mk ⟨(p : ℤ) • B.col 0, hB0_pS⟩ : Q) = 0 at h0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact hB0_not (pMultipleSubgroup_le p L h0)
  have hcard_Q : Nat.card Q = p := hmL_rel_pS
  have _ : Finite Q := Nat.finite_of_card_ne_zero (hcard_Q.symm ▸ hp.ne_zero)
  have hg_bij : Function.Bijective g_hom :=
    (Nat.bijective_iff_injective_and_card g_hom).mpr ⟨hg_inj, by rw [Nat.card_zmod, hcard_Q]⟩
  let c : Fin n → ZMod p := fun j ↦
    (hg_bij.2 (QuotientAddGroup.mk ⟨(p : ℤ) • B.col j.succ.castSucc,
      ⟨B.col j.succ.castSucc, hB_lat ▸ Matrix.col_mem_intLatticeSubgroup B _, rfl⟩⟩)).choose
  have hc_spec : ∀ j : Fin n,
      (p : ℤ) • B.col j.succ.castSucc - (c j).val • ((p : ℤ) • B.col 0) ∈ L := by
    intro j
    let hBj : (p : ℤ) • B.col j.succ.castSucc ∈ pS :=
      ⟨B.col j.succ.castSucc, hB_lat ▸ Matrix.col_mem_intLatticeSubgroup B _, rfl⟩
    have hspec :=
      (hg_bij.2 (QuotientAddGroup.mk ⟨(p : ℤ) • B.col j.succ.castSucc, hBj⟩)).choose_spec
    let a := (hg_bij.2 (QuotientAddGroup.mk ⟨(p : ℤ) • B.col j.succ.castSucc, hBj⟩)).choose
    change g_hom a = (QuotientAddGroup.mk ⟨(p : ℤ) • B.col j.succ.castSucc, hBj⟩ : Q) at hspec
    have hc_eq : c j = a := rfl
    have hsub : (QuotientAddGroup.mk ⟨(p : ℤ) • B.col j.succ.castSucc, hBj⟩ : Q) -
        g_hom (c j) = 0 := by
      rw [hc_eq, hspec, sub_self]
    have hsub' : (QuotientAddGroup.mk
        ⟨(p : ℤ) • B.col j.succ.castSucc - ((c j).val : ℤ) • ((p : ℤ) • B.col 0),
          pS.sub_mem hBj (pS.zsmul_mem hB0_pS _)⟩ : Q) = 0 := by
      rw [← hsub]
      change (QuotientAddGroup.mk' ((L.pMultipleSubgroup p).addSubgroupOf pS))
        (⟨(p : ℤ) • B.col j.succ.castSucc, hBj⟩ -
          ((c j).val : ℤ) • ⟨(p : ℤ) • B.col 0, hB0_pS⟩) = _
      rw [map_sub, map_zsmul]; rfl
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hsub'
    exact_mod_cast pMultipleSubgroup_le p L hsub'
  have hM_sub_L : fiberKernelSubgroup hp hS c ≤ L.toAddSubgroup := by
    rintro _ hmem
    obtain ⟨x, hx, rfl⟩ := (mem_fiberKernelSubgroup hp hS).mp hmem
    let x' : Fin (n + 2) → ℤ := x - (x (Fin.last (n + 1))) • y
    have hx'_last : x' (Fin.last (n + 1)) = 0 := by simp [x', y, fiberOneCoords_last]
    have hx'_ker : fiberChar y c x' = 0 := by
      dsimp only [x', y]
      rw [map_sub, map_zsmul, hx, fiberChar_fiberOneCoords, smul_zero, sub_zero]
    have hx'_sum : (p : ℤ) • (B *ᵥ x') =
        (x' 0 + ∑ j : Fin n, (c j).val * x' j.succ.castSucc) • ((p : ℤ) • B.col 0) +
        ∑ j : Fin n, x' j.succ.castSucc •
          ((p : ℤ) • B.col j.succ.castSucc - (c j).val • ((p : ℤ) • B.col 0)) := by
      have hdecomp : B *ᵥ x' = x' 0 • B.col 0 +
          ∑ j : Fin n, x' j.succ.castSucc • B.col j.succ.castSucc := by
        ext r
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hx'_last, mul_zero, add_zero,
          Fin.sum_univ_succ]
        simp [Matrix.col_apply, Finset.sum_apply, mul_comm]
      rw [hdecomp]
      ext r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        nsmul_eq_mul]
      have hsum1 : ∑ j : Fin n,
          x' j.succ.castSucc * ((p : ℤ) * B.col j.succ.castSucc r -
            ((c j).val : ℤ) * ((p : ℤ) * B.col 0 r)) =
          ∑ j : Fin n, ((p : ℤ) * (x' j.succ.castSucc * B.col j.succ.castSucc r)) -
          ∑ j : Fin n, ((p : ℤ) * B.col 0 r * ((c j).val * x' j.succ.castSucc)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      change (p : ℤ) *
          (x' 0 * B.col 0 r + ∑ x : Fin n, x' x.succ.castSucc * B.col x.succ.castSucc r) =
        (x' 0 + ∑ j : Fin n, ↑(c j).val * x' j.succ.castSucc) * ((p : ℤ) * B.col 0 r) +
          ∑ j : Fin n, x' j.succ.castSucc * ((p : ℤ) * B.col j.succ.castSucc r -
            ((c j).val : ℤ) * ((p : ℤ) * B.col 0 r))
      rw [hsum1, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have h0_dvd : (p : ℤ) ∣ (x' 0 + ∑ j : Fin n, (c j).val * x' j.succ.castSucc) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [fiberChar_apply, hx'_last] at hx'_ker
      push_cast
      simpa [ZMod.natCast_zmod_val] using hx'_ker
    obtain ⟨k, hk⟩ := h0_dvd
    have hB0_kill : (p : ℤ) • ((p : ℤ) • B.col 0) ∈ L :=
      pMultipleSubgroup_le p L (hp_pS_le_L ⟨(p : ℤ) • B.col 0, hB0_pS, rfl⟩)
    have hx'_L : (p : ℤ) • (B *ᵥ x') ∈ L := by
      change (p : ℤ) • (B *ᵥ x') ∈ L.toAddSubgroup
      rw [hx'_sum, hk, mul_comm (p : ℤ) k, mul_smul]
      exact L.toAddSubgroup.add_mem (L.toAddSubgroup.zsmul_mem hB0_kill k)
        (L.toAddSubgroup.sum_mem fun j _ ↦ L.toAddSubgroup.zsmul_mem (hc_spec j) _)
    have hx0 : B *ᵥ x = B *ᵥ x' + (x (Fin.last (n + 1))) • (1 : Fin (n + 2) → ℤ) := by
      conv_lhs =>
        rw [show x = x' + (x (Fin.last (n + 1))) • y by simp [x'], Matrix.mulVec_add,
          Matrix.mulVec_smul]
      dsimp only [B, y]
      rw [fiberBasisMatrix_mulVec_fiberOneCoords]
    have hx_eq : (p : ℤ) • (B *ᵥ x) =
        (p : ℤ) • (B *ᵥ x') + (x (Fin.last (n + 1))) • ((p : ℤ) • (1 : Fin (n + 2) → ℤ)) := by
      rw [hx0, smul_add, smul_comm (p : ℤ)]
    change (p : ℤ) • (B *ᵥ x) ∈ L
    rw [hx_eq]
    exact L.add_mem hx'_L (L.zsmul_mem (L.zsmul_mem L.one_mem (p : ℤ)) _)
  have hLc_sub_L : (liuFiberSubring hp hS c).toAddSubgroup ≤ L.toAddSubgroup := by
    intro v hv
    obtain ⟨m, u, hu, rfl⟩ := (mem_liuFiberSubring hp hS).mp hv
    exact L.add_mem (L.zsmul_mem L.one_mem m) (hM_sub_L hu)
  have hmul := AddSubgroup.relIndex_mul_index hLc_sub_L
  rw [(liuFiberSubring_mem_fiber hp hS c).1, hidx] at hmul
  have hrel1 : (liuFiberSubring hp hS c).toAddSubgroup.relIndex L.toAddSubgroup = 1 :=
    Nat.mul_right_cancel (pow_pos hp.pos (e + (n + 2))) (hmul.trans (one_mul _).symm)
  have hLc_eq : (liuFiberSubring hp hS c).toAddSubgroup = L.toAddSubgroup :=
    le_antisymm hLc_sub_L (AddSubgroup.relIndex_eq_one.mp hrel1)
  exact ⟨c, Subtype.ext (Subring.ext fun v ↦ SetLike.ext_iff.mp hLc_eq v)⟩

/-- Bijectivity of `c ↦ liuFiberSubring hp hS c` onto the fiber over `S`. -/
theorem liuFiberSubring_bijective {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    Function.Bijective (fun c : Fin n → ZMod p ↦
      (⟨liuFiberSubring hp hS c, liuFiberSubring_mem_fiber hp hS c⟩ :
        {L : Subring (Fin (n + 2) → ℤ) //
          L.toAddSubgroup.index = p ^ (e + (n + 2)) ∧ L.IsIrreducible p ∧
          (L.map (projTailRingHom (n + 1))).IsFullAt p ∧
          (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L ∧
          invPMultipleSubgroup p (tauSubring p L) = S.toAddSubgroup})) :=
  ⟨fun _ _ h ↦ liuFiberSubring_injective hp hS (congrArg Subtype.val h),
    liuFiberSubring_surjective hp hS⟩

/-- **Liu's ideal-quotient fiber equivalence**: for prime `p` and any subring
`S : Subring (Fin (n + 2) → ℤ)` of index `p ^ e`, the fiber of
`L ↦ invPMultipleSubgroup p (tauSubring p L)` over `S` is canonically equivalent to
`Fin n → ZMod p`. -/
noncomputable def liuQuotientSubringFiberEquiv {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    (Fin n → ZMod p) ≃
      {L : Subring (Fin (n + 2) → ℤ) //
        L.toAddSubgroup.index = p ^ (e + (n + 2)) ∧ L.IsIrreducible p ∧
        (L.map (projTailRingHom (n + 1))).IsFullAt p ∧
        (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L ∧
        invPMultipleSubgroup p (tauSubring p L) = S.toAddSubgroup} :=
  Equiv.ofBijective (fun c ↦ ⟨liuFiberSubring hp hS c, liuFiberSubring_mem_fiber hp hS c⟩)
    (liuFiberSubring_bijective hp hS)

/-- Evaluation formula for `NumberTheory.liuQuotientSubringFiberEquiv`. -/
@[simp, grind =]
theorem liuQuotientSubringFiberEquiv_apply {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) (c : Fin n → ZMod p) :
    ((liuQuotientSubringFiberEquiv hp hS c : Subring (Fin (n + 2) → ℤ))) =
      liuFiberSubring hp hS c :=
  rfl

/-- **Liu's ideal-quotient fiber cardinality**: for prime `p` and any subring
`S : Subring (Fin (n + 2) → ℤ)` of index `p ^ e`, the fiber of
`L ↦ invPMultipleSubgroup p (tauSubring p L)` over `S` has cardinality `p ^ n`. -/
theorem liu_idealQuotient_card_fiber {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    Nat.card {L : Subring (Fin (n + 2) → ℤ) //
      L.toAddSubgroup.index = p ^ (e + (n + 2)) ∧ L.IsIrreducible p ∧
      (L.map (projTailRingHom (n + 1))).IsFullAt p ∧
      (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L ∧
      invPMultipleSubgroup p (tauSubring p L) = S.toAddSubgroup} = p ^ n := by
  rw [← Nat.card_congr (liuQuotientSubringFiberEquiv hp hS), Nat.card_fun, Nat.card_fin,
    Nat.card_zmod]

/-- **Liu's ideal-quotient surjectivity**: for prime `p`, every subring
`S : Subring (Fin (n + 2) → ℤ)` of index `p ^ e` arises as
`liuQuotientSubring hp hidx hIrr hfull hnot` for some irreducible index-`p^(e + n + 2)`
subring `L` with `π(L)` full and `p • e₀ ∉ L`. -/
theorem liu_idealQuotient_surjective {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    ∃ (L : Subring (Fin (n + 2) → ℤ)) (hidx : L.toAddSubgroup.index = p ^ (e + (n + 2)))
      (hIrr : L.IsIrreducible p) (hfull : (L.map (projTailRingHom (n + 1))).IsFullAt p)
      (hnot : (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ L),
      liuQuotientSubring hp hidx hIrr hfull hnot = S := by
  obtain ⟨L, hidx, hIrr, hfull, hnot, hinv⟩ := (liuQuotientSubringFiberEquiv hp hS) 0
  exact ⟨L, hidx, hIrr, hfull, hnot,
    (liuQuotientSubring_eq_iff hp hidx hIrr hfull hnot).mpr hinv⟩

end QuotientFiber

end NumberTheory
