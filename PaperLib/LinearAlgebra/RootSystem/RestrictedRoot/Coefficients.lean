module

public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Exceptional
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.SquaredLength

/-!
# Unit Coefficients of Exceptional Simple Roots in `Θ` and `Θ̄^∨`

This module formalizes:

* `RootPairing.Base.IsExceptionalSimpleRoot.highestRoot_coeff_eq_one`: under a Satake involution
  `σ` relative to `b`, the coefficient of any exceptional simple root `αᵢ` in the simple-root
  expansion of `α_Θ` equals `1`.
* `RootPairing.Base.IsExceptionalSimpleRoot.highestRestrictedCoroot_coeff_eq_one`: the coefficient
  of the unmultipliable simple coroot `α̂ᵢ^∨` in the simple-coroot expansion of `Θ̄^∨` equals `1`.
-/

public section

open Function Module Set Submodule
open scoped IsDomain

noncomputable section

namespace RootPairing

namespace Base

section UnitCoefficients

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  (b : P.Base)

omit [CharZero K] in
private lemma b_quad_B_identity {r : ℕ} (hr : 2 ≤ r) (B : M →ₗ[K] M →ₗ[K] K) (α : Fin r → M)
    (s : K) (hdiag : ∀ a : Fin r, B (α a) (α a) = if a.val + 1 < r then 2 * s else s)
    (hsucc : ∀ (a : Fin r) (ha : a.val + 1 < r), 2 * B (α a) (α ⟨a.val + 1, ha⟩) = -2 * s)
    (hfar : ∀ a b' : Fin r, a.val + 1 < b'.val → B (α a) (α b') = 0)
    (hsymm : ∀ x y, B x y = B y x) (c : Fin r → ℤ) :
    2 * B (∑ a : Fin r, (c a : K) • α a) (∑ a : Fin r, (c a : K) • α a) =
      s * ((2 * (c ⟨0, by omega⟩) ^ 2 +
        ∑ a : Fin r,
          if ha : a.val + 1 < r then 2 * (c a - c ⟨a.val + 1, ha⟩) ^ 2 else 0 : ℤ) : K) := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [Fin.sum_univ_two, Fin.isValue]
    have hd0 : B (α 0) (α 0) = 2 * s := by simpa using hdiag 0
    have hd1 : B (α 1) (α 1) = s := by simpa using hdiag 1
    have hs0 : 2 * B (α 0) (α 1) = -2 * s := hsucc 0 (by decide)
    have hs10 : B (α 1) (α 0) = B (α 0) (α 1) := hsymm (α 1) (α 0)
    simp only [Fin.val_zero, Nat.zero_add, Nat.one_lt_two, ↓reduceDIte, Fin.val_one,
      Nat.reduceAdd, lt_self_iff_false, add_zero, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hd0, hd1, hs10]
    push_cast
    linear_combination 2 * (c 0 : K) * (c 1 : K) * hs0
  | succ k hk ih =>
    let α' : Fin k → M := fun a ↦ α a.succ
    let c' : Fin k → ℤ := fun a ↦ c a.succ
    have ih' := ih α'
      (fun a ↦ by
        have h := hdiag a.succ
        simpa [α', Fin.val_succ, Nat.add_lt_add_iff_right] using h)
      (fun a ha ↦ by
        have h := hsucc a.succ (Nat.add_lt_add_right ha 1)
        simpa [α', Fin.succ] using h)
      (fun a b' hab ↦ hfar a.succ b'.succ (by simp [Fin.val_succ]; omega)) c'
    rw [Fin.sum_univ_succ]
    set y : M := ∑ a : Fin k, (c' a : K) • α' a
    have hd0 : B (α 0) (α 0) = 2 * s := by
      have h := hdiag 0
      have h0 : (0 : Fin (k + 1)).val + 1 < k + 1 := by simp; omega
      simpa only [h0, ↓reduceIte] using h
    have hcross : 2 * B (α 0) y = (c ⟨1, by omega⟩ : K) * (-2 * s) := by
      dsimp only [y]
      rw [map_sum, Finset.mul_sum, Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
      · rw [map_smul, smul_eq_mul, mul_left_comm]
        have hs0 := hsucc 0 (by simp; omega : (0 : Fin (k + 1)).val + 1 < k + 1)
        have hα1 : α' ⟨0, by omega⟩ = α ⟨1, by omega⟩ := rfl
        have hc1 : c' ⟨0, by omega⟩ = c ⟨1, by omega⟩ := rfl
        rw [hα1, hc1]
        change (c ⟨1, by omega⟩ : K) * (2 * B (α 0) (α ⟨1, by omega⟩)) = _
        have hs0' : 2 * B (α 0) (α ⟨1, by omega⟩) = -2 * s := by
          simpa only [Fin.val_zero, zero_add] using hs0
        rw [hs0']
      · intro a _ ha
        have hlt : (0 : Fin (k + 1)).val + 1 < a.succ.val := by
          simp only [Fin.val_zero, Fin.val_succ]
          have : 0 < a.val := Nat.pos_of_ne_zero (by simpa using Fin.val_ne_of_ne ha)
          omega
        rw [map_smul, smul_eq_mul, show B (α 0) (α' a) = B (α 0) (α a.succ) from rfl,
          hfar 0 a.succ hlt, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcross_symm : B y (α 0) = B (α 0) y := hsymm y (α 0)
    have hsplit_sum :
        (∑ a : Fin (k + 1),
          if ha : a.val + 1 < k + 1 then 2 * (c a - c ⟨a.val + 1, ha⟩) ^ 2 else 0) =
        2 * (c 0 - c ⟨1, by omega⟩) ^ 2 +
          ∑ a : Fin k,
            if ha : a.val + 1 < k then 2 * (c' a - c' ⟨a.val + 1, ha⟩) ^ 2 else 0 := by
      rw [Fin.sum_univ_succ]
      have h0 : (0 : Fin (k + 1)).val + 1 < k + 1 := by simp; omega
      simp only [h0, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.val + 1 < k
      · have ha' : a.succ.val + 1 < k + 1 := by simp [Fin.val_succ]; omega
        simp only [ha, ha', ↓reduceDIte]; rfl
      · have ha' : ¬ a.succ.val + 1 < k + 1 := by simp [Fin.val_succ]; omega
        simp only [ha, ha', ↓reduceDIte]
    have hLHS : 2 * B ((c 0 : K) • α 0 + y) ((c 0 : K) • α 0 + y) =
        2 * (c 0 : K) ^ 2 * B (α 0) (α 0) + 2 * (c 0 : K) * (2 * B (α 0) y) + 2 * B y y := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hcross_symm]
      ring
    rw [hLHS, hd0, hcross, ih']
    have hc0 : (c ⟨0, by omega⟩ : K) = (c 0 : K) := rfl
    have hc1 : (c' ⟨0, by omega⟩ : K) = (c ⟨1, by omega⟩ : K) := rfl
    conv_rhs => rw [hsplit_sum]
    push_cast
    rw [hc0, hc1]
    ring

private lemma natAbs_last_le_one_of_quad_eq_one {r : ℕ} (hr : 1 ≤ r) (c : Fin r → ℤ)
    (h : (c ⟨0, by omega⟩) ^ 2 +
      ∑ a : Fin r, (if ha : a.val + 1 < r then (c a - c ⟨a.val + 1, ha⟩) ^ 2 else 0) = 1) :
    (c ⟨r - 1, by omega⟩).natAbs ≤ 1 := by
  have hnatAbs_le_sq : ∀ z : ℤ, (z.natAbs : ℤ) ≤ z ^ 2 := fun z ↦ by
    rw [← Int.natAbs_sq]; exact_mod_cast Nat.le_self_pow (by decide) z.natAbs
  have htel : ∀ m, (hm : m < r) →
      c ⟨m, hm⟩ = c ⟨0, by omega⟩ -
        ∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ a.val < m),
          (if ha : a.val + 1 < r then c a - c ⟨a.val + 1, ha⟩ else 0) := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let am : Fin r := ⟨m, by omega⟩
      have hfilt : Finset.univ.filter (fun a : Fin r ↦ a.val < m + 1) =
          insert am (Finset.univ.filter (fun a : Fin r ↦ a.val < m)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, am]; omega
      have hnot : am ∉ Finset.univ.filter (fun a : Fin r ↦ a.val < m) := by simp [am]
      have ham : am.val + 1 < r := hm
      have hterm : (if ha : am.val + 1 < r then c am - c ⟨am.val + 1, ha⟩ else 0) =
          c ⟨m, by omega⟩ - c ⟨m + 1, hm⟩ := by
        simp only [ham, ↓reduceDIte]; rfl
      have hih := ih (by omega)
      calc c ⟨m + 1, hm⟩
          = c ⟨0, by omega⟩ - (c ⟨m, by omega⟩ - c ⟨m + 1, hm⟩ +
              ∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ a.val < m),
                if ha : a.val + 1 < r then c a - c ⟨a.val + 1, ha⟩ else 0) := by
            rw [hih]; ring
        _ = _ := by rw [hfilt, Finset.sum_insert hnot, hterm]
  have hbound : (c ⟨r - 1, by omega⟩).natAbs ≤ (c ⟨0, by omega⟩).natAbs +
      ∑ a : Fin r, (if ha : a.val + 1 < r then c a - c ⟨a.val + 1, ha⟩ else 0).natAbs := by
    rw [htel (r - 1) (by omega)]
    refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (Int.natAbs_sum_le _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hle_z : ((c ⟨r - 1, by omega⟩).natAbs : ℤ) ≤ 1 := calc
    ((c ⟨r - 1, by omega⟩).natAbs : ℤ)
      ≤ (c ⟨0, by omega⟩).natAbs +
        ∑ a : Fin r,
          ((if ha : a.val + 1 < r then c a - c ⟨a.val + 1, ha⟩ else 0).natAbs : ℤ) := by
        exact_mod_cast hbound
    _ ≤ (c ⟨0, by omega⟩) ^ 2 +
        ∑ a : Fin r,
          (if ha : a.val + 1 < r then (c a - c ⟨a.val + 1, ha⟩) ^ 2 else 0) := by
        refine add_le_add (hnatAbs_le_sq _) (Finset.sum_le_sum fun a _ ↦ ?_)
        by_cases ha : a.val + 1 < r
        · simp only [ha, ↓reduceDIte]; exact hnatAbs_le_sq _
        · simp only [ha, ↓reduceDIte]; simp
    _ = 1 := h
  exact_mod_cast hle_z

private lemma last_coord_natAbs_le_one_of_B {κ U V : Type*}
    [Finite κ] [Nonempty κ] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {Q : RootPairing κ K U V} [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
    (bQ : Q.Base) (BQ : Q.InvariantForm) {r : ℕ} (hr : 2 ≤ r)
    (e : bQ.support ≃ Fin r)
    (he : ∀ x y, bQ.cartanMatrix x y = (TauCeti.DynkinType.B r).cartanMatrix (e x) (e y))
    {v : bQ.support} (hv : (e v).val = r - 1) {η : κ}
    (hη_len : BQ.form (Q.root η) (Q.root η) = BQ.form (Q.root v.1) (Q.root v.1))
    (g : κ → ℤ) (hg : Q.root η = ∑ j ∈ bQ.support, g j • Q.root j) :
    (g v.1).natAbs ≤ 1 := by
  obtain ⟨q, -, hq_len⟩ := BQ.exists_forall_apply_root_root_eq_mul_rootLength he
  let α : Fin r → U := fun a ↦ Q.root (e.symm a).1
  let c : Fin r → ℤ := fun a ↦ g (e.symm a).1
  have hη_sum : Q.root η = ∑ a : Fin r, (c a : K) • α a := by
    rw [hg, ← Finset.sum_coe_sort bQ.support]
    refine (Finset.sum_equiv e.symm (fun _ ↦ by simp) fun _ _ ↦ ?_).symm
    simp only [Int.cast_smul_eq_zsmul, c, α]
  have hlen_α (a : Fin r) : BQ.form (α a) (α a) = if a.val + 1 < r then 2 * q else q := by
    have h := hq_len (e.symm a)
    have happ : e (e.symm a) = a := e.apply_symm_apply a
    rw [TauCeti.DynkinType.rootLength_B] at h
    change BQ.form (α a) (α a) =
      q * ((if (e (e.symm a)).val + 1 = r then (1 : ℤ) else 2 : ℤ) : K) at h
    rw [happ] at h
    rw [h]
    by_cases hlt : a.val + 1 < r
    · have hne : a.val + 1 ≠ r := by omega
      simp [hlt, hne]; ring
    · have heq : a.val + 1 = r := by have := a.isLt; omega
      simp [heq]
  have hsucc (a : Fin r) (ha : a.val + 1 < r) :
      2 * BQ.form (α a) (α ⟨a.val + 1, ha⟩) = -2 * q := by
    let a1 : Fin r := ⟨a.val + 1, ha⟩
    have h2 := BQ.two_mul_apply_root_root (e.symm a).1 (e.symm a1).1
    have hpair : Q.pairing (e.symm a).1 (e.symm a1).1 =
        ((bQ.cartanMatrix (e.symm a) (e.symm a1) : ℤ) : K) := by
      rw [← Q.algebraMap_pairingIn ℤ, Base.cartanMatrix, Base.cartanMatrixIn_def]; simp
    have ha0 : e (e.symm a) = a := e.apply_symm_apply a
    have ha1 : e (e.symm a1) = a1 := e.apply_symm_apply a1
    rw [he, ha0, ha1, TauCeti.DynkinType.cartanMatrix_B, CartanMatrix.B, Matrix.of_apply] at hpair
    have hne_a : a ≠ a1 := Fin.ne_of_val_ne (by dsimp [a1]; omega)
    have hsucc_val : a.val + 1 = a1.val := rfl
    simp only [hne_a, ite_false, hsucc_val, ite_true] at hpair
    change 2 * BQ.form (α a) (α a1) = _
    rw [h2, hpair, show BQ.form (Q.root (e.symm a1).1) (Q.root (e.symm a1).1) =
      BQ.form (α a1) (α a1) from rfl, hlen_α a1]
    by_cases hlast : a1.val = r - 1
    · have hnot : ¬ a1.val + 1 < r := by omega
      have hite : (if a1.val + 1 < r then 2 * q else q) = q := by simp only [hnot, ↓reduceIte]
      rw [hite]
      simp only [hlast, ↓reduceIte]; push_cast; ring
    · have hlt : a1.val + 1 < r := by have := a1.isLt; omega
      have hite : (if a1.val + 1 < r then 2 * q else q) = 2 * q := by simp only [hlt, ↓reduceIte]
      rw [hite]
      simp only [hlast, ↓reduceIte]; push_cast; ring
  have hfar (a b' : Fin r) (hab : a.val + 1 < b'.val) : BQ.form (α a) (α b') = 0 := by
    have h2 := BQ.two_mul_apply_root_root (e.symm a).1 (e.symm b').1
    have hpair : Q.pairing (e.symm a).1 (e.symm b').1 =
        ((bQ.cartanMatrix (e.symm a) (e.symm b') : ℤ) : K) := by
      rw [← Q.algebraMap_pairingIn ℤ, Base.cartanMatrix, Base.cartanMatrixIn_def]; simp
    have ha : e (e.symm a) = a := e.apply_symm_apply a
    have hb : e (e.symm b') = b' := e.apply_symm_apply b'
    rw [he, ha, hb, TauCeti.DynkinType.cartanMatrix_B, CartanMatrix.B, Matrix.of_apply] at hpair
    have hne' : a ≠ b' := Fin.ne_of_val_ne (by omega)
    have h1' : ¬ a.val + 1 = b'.val := by omega
    have h2' : ¬ b'.val + 1 = a.val := by omega
    simp only [hne', ite_false, h1', h2'] at hpair
    rw [hpair, Int.cast_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hquad := b_quad_B_identity hr BQ.form α q hlen_α hsucc hfar
    (fun x y ↦ BQ.symm.eq x y) c
  rw [← hη_sum, hη_len] at hquad
  have hq_eq : q = BQ.form (Q.root v.1) (Q.root v.1) := by
    have h := hlen_α (e v)
    have hnot : ¬ (e v).val + 1 < r := by omega
    simp only [hnot, ite_false] at h
    have hαv : α (e v) = Q.root v.1 := by simp [α]
    rw [hαv] at h
    exact h.symm
  rw [← hq_eq] at hquad
  have hq_ne0 : q ≠ 0 := by rw [hq_eq]; exact BQ.ne_zero v.1
  have hquadZ : (2 * c ⟨0, by omega⟩ ^ 2 + ∑ a : Fin r,
      if ha : a.val + 1 < r then 2 * (c a - c ⟨a.val + 1, ha⟩) ^ 2 else 0 : ℤ) = 2 := by
    apply Int.cast_injective (α := K)
    apply mul_left_cancel₀ hq_ne0
    rw [← hquad]; push_cast; ring
  have hquad1 : c ⟨0, by omega⟩ ^ 2 +
      ∑ a : Fin r, (if ha : a.val + 1 < r then (c a - c ⟨a.val + 1, ha⟩) ^ 2 else 0) = 1 := by
    have hmul : 2 * (c ⟨0, by omega⟩ ^ 2 +
        ∑ a : Fin r, (if ha : a.val + 1 < r then (c a - c ⟨a.val + 1, ha⟩) ^ 2 else 0)) = 2 := by
      rw [mul_add, Finset.mul_sum]
      simpa only [mul_dite, mul_zero] using hquadZ
    omega
  have hlast := natAbs_last_le_one_of_quad_eq_one (by omega) c hquad1
  have hc_last : c ⟨r - 1, by omega⟩ = g v.1 := by
    dsimp only [c]
    have he_last : (⟨r - 1, by omega⟩ : Fin r) = e v := Fin.ext hv.symm
    rw [he_last, Equiv.symm_apply_apply]
  rwa [hc_last] at hlast

private lemma dynkinType_rank_and_cartanMatrix_eq_B {t : TauCeti.DynkinType} {r : ℕ}
    (ht : t = .B r) :
    ∃ (h : t.rank = r), ∀ i j : Fin t.rank,
      t.cartanMatrix i j = (TauCeti.DynkinType.B r).cartanMatrix (Fin.cast h i) (Fin.cast h j) := by
  subst ht; exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- **Unit coefficient of exceptional simple roots in `Θ`
(`thm:restricted-root-exceptional-coefficients` (3b))**: if `σ` is a Satake involution and `i`
is an exceptional simple root, then the coefficient of `αᵢ` in the simple-root expansion of `α_Θ`
equals `1`. -/
theorem IsExceptionalSimpleRoot.highestRoot_coeff_eq_one [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsat : b.IsSatakeInvolution σ) {i : ι}
    (hex : b.IsExceptionalSimpleRoot σ i) (f : ι → ℕ)
    (hf : P.root b.highestRoot = ∑ k ∈ b.support, f k • P.root k) : f i = 1 := by
  classical
  have hsplit : b.IsSplitInvolution σ := ((b.isSatakeInvolution_def σ).mp hsat).1
  obtain ⟨hi_split, hne_bar, -⟩ := (b.isExceptionalSimpleRoot_def σ i).mp hex
  have hne : (b.splitSimpleSet σ).Nonempty := ⟨i, hi_split⟩
  have hhex : b.IsExceptionalInvolution σ := (b.isExceptionalInvolution_def σ).mpr ⟨i, hex⟩
  have hnot_red : ¬ (P.restrictedRootPairing hnorm).IsReduced :=
    b.not_isReduced_of_isExceptionalInvolution hnorm hsplit hhex
  have hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced :=
    ((b.isExceptionalInvolution_tfae_of_not_isReduced hnorm hsat hnot_red).out 1 3).mp hhex
  have hΘ_neg : P.root (σ.indexEquiv b.highestRoot) = -P.root b.highestRoot :=
    ((b.isExceptionalInvolution_tfae_of_not_isReduced hnorm hsat hnot_red).out 1 2).mp hhex
  obtain ⟨hbased, hsq, -⟩ := b.satakeDiagramAut_mem_basedAut hsplit
  have hσbar_Θ : (b.satakeDiagramAut σ).indexEquiv b.highestRoot = b.highestRoot :=
    b.indexEquiv_highestRoot _ (fun k hk ↦ by
      rw [← Finset.mem_coe, ← b.mem_basedAut_iff.mp hbased]; exact ⟨k, hk, rfl⟩)
  have hf_bar : f ((b.satakeDiagramAut σ).indexEquiv i) = f i := by
    have hmaps (k : ι) : k ∈ b.support ↔ (b.satakeDiagramAut σ).indexEquiv k ∈ b.support := by
      constructor
      · intro hk; rw [← Finset.mem_coe, ← b.mem_basedAut_iff.mp hbased]; exact ⟨k, hk, rfl⟩
      · intro hk
        have hk' : ((b.satakeDiagramAut σ) ^ 2).indexEquiv k = k := by rw [hsq]; rfl
        change (b.satakeDiagramAut σ).indexEquiv ((b.satakeDiagramAut σ).indexEquiv k) = k at hk'
        rw [← hk', ← Finset.mem_coe, ← b.mem_basedAut_iff.mp hbased]
        exact ⟨_, hk, rfl⟩
    have h1 : P.root b.highestRoot =
        ∑ k ∈ b.support, f ((b.satakeDiagramAut σ).indexEquiv k) • P.root k := by
      calc P.root b.highestRoot
          = (b.satakeDiagramAut σ).weightEquiv (P.root b.highestRoot) := by
              rw [Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P _
                (b.satakeDiagramAut σ).toHom, hσbar_Θ]
        _ = ∑ k ∈ b.support, f k • P.root ((b.satakeDiagramAut σ).indexEquiv k) := by
              rw [hf, map_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by
                rw [map_nsmul, Equiv.weightEquiv_apply,
                  Hom.root_weightMap_apply P P k (b.satakeDiagramAut σ).toHom]
        _ = _ := Finset.sum_bij (fun k _ ↦ (b.satakeDiagramAut σ).indexEquiv k)
              (fun k hk ↦ (hmaps k).mp hk)
              (fun _ _ _ _ h ↦ (b.satakeDiagramAut σ).indexEquiv.injective h)
              (fun k hk ↦ ⟨(b.satakeDiagramAut σ).indexEquiv k, (hmaps k).mp hk, by
                change ((b.satakeDiagramAut σ) ^ 2).indexEquiv k = k; rw [hsq]; rfl⟩)
              (fun k _ ↦ by
                have hk' : ((b.satakeDiagramAut σ) ^ 2).indexEquiv k = k := by rw [hsq]; rfl
                change _ = f ((b.satakeDiagramAut σ).indexEquiv
                  ((b.satakeDiagramAut σ).indexEquiv k)) • _
                change (b.satakeDiagramAut σ).indexEquiv
                  ((b.satakeDiagramAut σ).indexEquiv k) = k at hk'
                rw [hk'])
    have hlin : ∑ k : b.support, ((f k : K) - (f ((b.satakeDiagramAut σ).indexEquiv k) : K)) •
        P.root k.1 = 0 := calc
      ∑ k : b.support, ((f k : K) - (f ((b.satakeDiagramAut σ).indexEquiv k) : K)) • P.root k.1
        = (∑ k : b.support, (f k.1 : K) • P.root k.1) -
            ∑ k : b.support, (f ((b.satakeDiagramAut σ).indexEquiv k.1) : K) • P.root k.1 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
      _ = (∑ k ∈ b.support, f k • P.root k) -
            ∑ k ∈ b.support, f ((b.satakeDiagramAut σ).indexEquiv k) • P.root k := by
          congr 1
          · rw [← Finset.sum_coe_sort b.support (fun k ↦ f k • P.root k)]
            exact Finset.sum_congr rfl fun k _ ↦ Nat.cast_smul_eq_nsmul K _ _
          · rw [← Finset.sum_coe_sort b.support
              (fun k ↦ f ((b.satakeDiagramAut σ).indexEquiv k) • P.root k)]
            exact Finset.sum_congr rfl fun k _ ↦ Nat.cast_smul_eq_nsmul K _ _
      _ = P.root b.highestRoot - P.root b.highestRoot := by rw [← hf, ← h1]
      _ = 0 := sub_self _
    have hi0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin
      ⟨i, (b.mem_splitSimpleSet.mp hi_split).1⟩
    exact (Nat.cast_injective (sub_eq_zero.mp hi0)).symm
  obtain ⟨f₀, hf₀_pos, hf₀_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
  have hf_pos_i : 0 < f i := by
    have hlin : ∑ k : b.support, ((f k : K) - (f₀ k : K)) • P.root k.1 = 0 := calc
      ∑ k : b.support, ((f k : K) - (f₀ k : K)) • P.root k.1
        = (∑ k : b.support, (f k.1 : K) • P.root k.1) -
            ∑ k : b.support, (f₀ k.1 : K) • P.root k.1 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
      _ = (∑ k ∈ b.support, f k • P.root k) - ∑ k ∈ b.support, f₀ k • P.root k := by
          congr 1
          · rw [← Finset.sum_coe_sort b.support (fun k ↦ f k • P.root k)]
            exact Finset.sum_congr rfl fun k _ ↦ Nat.cast_smul_eq_nsmul K _ _
          · rw [← Finset.sum_coe_sort b.support (fun k ↦ f₀ k • P.root k)]
            exact Finset.sum_congr rfl fun k _ ↦ Nat.cast_smul_eq_nsmul K _ _
      _ = P.root b.highestRoot - P.root b.highestRoot := by rw [← hf, ← hf₀_eq]
      _ = 0 := sub_self _
    have hi0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin
      ⟨i, (b.mem_splitSimpleSet.mp hi_split).1⟩
    have hfi : f i = f₀ i := Nat.cast_injective (sub_eq_zero.mp hi0)
    rw [hfi]; exact hf₀_pos i (b.mem_splitSimpleSet.mp hi_split).1
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
  let vi : bInd.support := ⟨_, b.splitSimple_mk_mem_support hnorm hsplit hi_split⟩
  have : Nonempty PR.indivisibleRoots := ⟨vi.1⟩
  have hvi_mult : PR.IsMultipliableRoot vi.1.1 := b.splitSimple_isMultipliableRoot hnorm hsplit
    hi_split (hex.two_smul_restrictedRoot_mem b hnorm hsplit)
  have hB₀_const :=
    let : Fintype ι := Fintype.ofFinite ι
    b.rootLength_const_of_isSimplyLaced
      (TauCeti.hasCartanType_classifiedDynkinType b) (TauCeti.valid_classifiedDynkinType b) hsl
  let : Fintype ι := Fintype.ofFinite ι
  let B₀ := P.posRootForm ℤ
  obtain ⟨B_ind, hB_ind⟩ := inv_restrictedRoot_invariantForm_exists hnorm
  have hvi_len : B_ind.form (Qind.root vi.1) (Qind.root vi.1) = (B₀.rootLength i : K) := by
    rw [hB_ind vi.1]
    have hform := P.rootForm_restrictedRoot_self_of_pairingIn_one B₀
      (fun x y ↦ σ.toHom.rootForm_weightMap x y) (hex.pairingIn_eq_one b hnorm hsplit)
    change B₀.form (P.restrictedRoot σ i) (P.restrictedRoot σ i) = _
    rw [hform, ← B₀.algebraMap_rootLength]; simp
  obtain ⟨htype, e, he, hev⟩ :=
    b.restrictedSimpleBase_type_of_isMultipliableRoot hnorm hsplit hne hvi_mult
  obtain ⟨-, η, hΘ_2η, hη_ind, hη_B₀⟩ := b.exists_half_highestRestrictedRoot hnorm hsplit hi_split
    (hex.pairingIn_eq_one b hnorm hsplit) hΘ_neg (hB₀_const b.highestRoot i).ge
  let ηi : PR.indivisibleRoots := ⟨η, PR.mem_indivisibleRoots.mpr hη_ind⟩
  have hη_len : B_ind.form (Qind.root ηi) (Qind.root ηi) =
      B_ind.form (Qind.root vi.1) (Qind.root vi.1) := by
    rw [hB_ind ηi, hvi_len, hη_B₀]
  obtain ⟨g, -, -, hg⟩ := bInd.exists_root_eq_sum_int ηi
  have hΘ_in_bInd : Qind.root ηi =
      (2 : K)⁻¹ • ∑ s : bInd.support,
        ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), f k : ℕ) : K) •
          Qind.root s.1 := by
    apply Subtype.ext
    rw [SetLike.val_smul, Submodule.coe_sum, PR.indivisiblePairing_root,
      P.coe_restrictedRootPairing_root hnorm]
    have hΘ_sum : P.restrictedRoot σ b.highestRoot = ∑ s : bInd.support,
        ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), f k : ℕ) : K) •
          s.1.1.1 := by
      have hproj : P.restrictedRoot σ b.highestRoot =
          ∑ k ∈ b.support.filter (fun k ↦ σ.indexEquiv k ≠ k),
            (f k : K) • P.restrictedRoot σ k := by
        rw [P.restrictedRoot_eq_restrictedWeightMap, hf, map_sum,
          ← Finset.sum_filter_add_sum_filter_not b.support (fun k ↦ σ.indexEquiv k ≠ k)]
        have hz : ∑ k ∈ b.support.filter (fun k ↦ ¬ σ.indexEquiv k ≠ k),
            P.restrictedWeightMap σ (f k • P.root k) = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hfix : σ.indexEquiv k = k := not_not.mp (Finset.mem_filter.mp hk).2
          rw [map_nsmul, ← P.restrictedRoot_eq_restrictedWeightMap,
            (P.restrictedRoot_eq_zero_iff σ k).mpr (P.mem_fixedRoots.mpr hfix), smul_zero]
        rw [hz, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_nsmul, ← P.restrictedRoot_eq_restrictedWeightMap, Nat.cast_smul_eq_nsmul K]
      rw [hproj]
      have hfib : ∑ s : bInd.support,
          ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), f k : ℕ) : K) •
            s.1.1.1 =
          ∑ s : bInd.support,
            ∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1),
              (f k : K) • P.restrictedRoot σ k := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Nat.cast_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      rw [hfib]
      refine (Finset.sum_fiberwise_of_maps_to
        (s := b.support.filter (fun k ↦ σ.indexEquiv k ≠ k)) (t := Finset.univ)
        (g := fun k ↦
          if hk : k ∈ b.support ∧ σ.indexEquiv k ≠ k then
            ⟨_, b.splitSimple_mk_mem_support hnorm hsplit (b.mem_splitSimpleSet.mpr hk)⟩
          else vi)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k ↦ (f k : K) • P.restrictedRoot σ k)).symm.trans
          (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr (Eq.symm ?_) (fun _ _ ↦ rfl))
      ext k; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hk_supp, hk_eq⟩ ↦ ?_, fun ⟨⟨hk_supp, hk_nf⟩, hmap⟩ ↦ ?_⟩
      · have hk_nf : σ.indexEquiv k ≠ k := fun hfix ↦ PR.ne_zero s.1.1 <| Subtype.ext <| by
          rw [P.coe_restrictedRootPairing_root hnorm, ← hk_eq,
            (P.restrictedRoot_eq_zero_iff σ k).mpr (P.mem_fixedRoots.mpr hfix)]; rfl
        refine ⟨⟨hk_supp, hk_nf⟩, ?_⟩
        split_ifs with hcond
        · exact Subtype.ext (Subtype.ext (Subtype.ext hk_eq))
        · exact absurd ⟨hk_supp, hk_nf⟩ hcond
      · split_ifs at hmap with hcond
        · exact ⟨hk_supp, congrArg (fun x : bInd.support ↦ x.1.1.1) hmap⟩
        · exact absurd ⟨hk_supp, hk_nf⟩ hcond
    have hη_val : η.1 = (2 : K)⁻¹ • P.restrictedRoot σ b.highestRoot := by
      rw [hΘ_2η, inv_smul_smul₀ two_ne_zero]
    rw [hη_val, hΘ_sum]; congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [SetLike.val_smul, PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]
  have hvi_coord : g vi.1 = (f i : ℤ) := by
    have hfib_vi : (∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = vi.1.1.1), f k) =
        2 * f i := by
      have hfilter : b.support.filter (fun k ↦ P.restrictedRoot σ k = vi.1.1.1) =
          {i, (b.satakeDiagramAut σ).indexEquiv i} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hk_supp, hk_eq⟩
          have hk_nf : σ.indexEquiv k ≠ k := fun hfix ↦ PR.ne_zero vi.1.1 <| Subtype.ext <| by
            rw [P.coe_restrictedRootPairing_root hnorm, ← hk_eq,
              (P.restrictedRoot_eq_zero_iff σ k).mpr (P.mem_fixedRoots.mpr hfix)]; rfl
          obtain ⟨hiff, -⟩ := b.restrictedRoot_eq_iff_and_linearIndepOn hsplit
          exact (hiff i hi_split k (b.mem_splitSimpleSet.mpr ⟨hk_supp, hk_nf⟩)).mp hk_eq.symm
        · rintro (rfl | rfl)
          · exact ⟨(b.mem_splitSimpleSet.mp hi_split).1, rfl⟩
          · obtain ⟨-, hmaps, -⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
            exact ⟨(b.mem_splitSimpleSet.mp (hmaps hi_split)).1,
              b.restrictedRoot_satakeDiagramAut hsplit i⟩
      rw [hfilter, Finset.sum_pair hne_bar.symm, hf_bar, two_mul]
    let c : bInd.support → K := fun s ↦
      (2 : K)⁻¹ * ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), f k : ℕ) : K)
    have hlin : ∑ s : bInd.support, ((g s.1 : K) - c s) • Qind.root s.1 = 0 := calc
      ∑ s : bInd.support, ((g s.1 : K) - c s) • Qind.root s.1
        = (∑ s : bInd.support, (g s.1 : K) • Qind.root s.1) -
            (2 : K)⁻¹ • ∑ s : bInd.support,
              ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), f k : ℕ) : K) •
                Qind.root s.1 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, c, mul_smul, ← Finset.smul_sum]
      _ = (∑ s ∈ bInd.support, g s • Qind.root s) - Qind.root ηi := by
          congr 1
          · rw [← Finset.sum_coe_sort bInd.support (fun s ↦ g s • Qind.root s)]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Int.cast_smul_eq_zsmul K]
          · rw [← hΘ_in_bInd]
      _ = Qind.root ηi - Qind.root ηi := by rw [← hg]
      _ = 0 := sub_self _
    have h0 := Fintype.linearIndependent_iff.mp bInd.linearIndepOn_root _ hlin vi
    have h0' : (g vi.1 : K) = (2 : K)⁻¹ * ((2 * f i : ℕ) : K) := by
      rw [← hfib_vi]; exact sub_eq_zero.mp h0
    push_cast at h0'
    exact Int.cast_injective (show (g vi.1 : K) = ((f i : ℤ) : K) by
      push_cast; linear_combination h0')
  have hg_le_one : (g vi.1).natAbs ≤ 1 := by
    rcases htype with hA1 | ⟨r, hr, hBr⟩
    · have hsupp_eq : bInd.support = {vi.1} := by
        have hcard : bInd.support.card = 1 := by
          rw [← TauCeti.rank_classifiedDynkinType bInd, hA1]; rfl
        rw [Finset.card_eq_one] at hcard; obtain ⟨u, hu⟩ := hcard
        have : vi.1 = u := by simpa [hu] using vi.2
        rwa [← this] at hu
      have h1 : Qind.root ηi = g vi.1 • Qind.root vi.1 := by
        rw [hg, Finset.sum_eq_single vi.1
          (fun j hj hne' ↦ by rw [hsupp_eq, Finset.mem_singleton] at hj; exact absurd hj hne')
          (fun h ↦ absurd vi.2 h)]
      have hlen_g : B_ind.form (Qind.root ηi) (Qind.root ηi) =
          ((g vi.1 : K) ^ 2) * B_ind.form (Qind.root vi.1) (Qind.root vi.1) := by
        rw [h1]
        simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; ring
      rw [hη_len] at hlen_g
      have hne0 := B_ind.ne_zero vi.1
      have hsq1 : ((g vi.1 ^ 2 : ℤ) : K) = ((1 : ℤ) : K) := by
        push_cast; apply mul_right_cancel₀ hne0; rw [one_mul, ← hlen_g]
      have hsqZ : g vi.1 ^ 2 = 1 := Int.cast_injective hsq1
      have hnat2 : (g vi.1).natAbs ^ 2 = 1 := by
        have := Int.natAbs_sq (g vi.1); rw [hsqZ] at this; exact_mod_cast this
      exact le_of_eq ((Nat.pow_eq_one.mp hnat2).resolve_right (by decide))
    · obtain ⟨hrank, hcm_B⟩ := dynkinType_rank_and_cartanMatrix_eq_B hBr
      let e' : bInd.support ≃ Fin r := e.trans (finCongr hrank)
      have he' : ∀ x y, bInd.cartanMatrix x y =
          (TauCeti.DynkinType.B r).cartanMatrix (e' x) (e' y) := fun x y ↦ by
        rw [he x y]
        exact hcm_B (e x) (e y)
      have hev' : (e' vi).val = r - 1 := by
        change (Fin.cast hrank (e vi)).val = r - 1
        rw [Fin.val_cast, hev, hrank]
      exact last_coord_natAbs_le_one_of_B bInd B_ind hr e' he' hev' hη_len g hg
  rw [hvi_coord, Int.natAbs_natCast] at hg_le_one
  omega

omit [Finite ι] [Nonempty ι] [P.IsReduced] [P.IsIrreducible] in
private lemma coroot_eq_sum_of_rootLength_const [P.IsRootSystem] [Fintype ι]
    (hconst : ∀ u v : ι, (P.posRootForm ℤ).rootLength u = (P.posRootForm ℤ).rootLength v)
    {x : M} {s : Finset ι} {c : ι → K} (hx : x = ∑ k ∈ s, c k • P.root k)
    {y : ι} (hy : P.root y = x) :
    P.coroot y = ∑ k ∈ s, c k • P.coroot k := by
  refine (LinearMap.IsPerfPair.bijective_left P.flip.toLinearMap).injective
    (LinearMap.ext fun z ↦ ?_)
  have hz_top : z ∈ span K (range P.root) := by rw [IsRootSystem.span_root_eq_top]; trivial
  refine Submodule.span_induction (p := fun z _ ↦ P.flip.toLinearMap (P.coroot y) z =
      P.flip.toLinearMap (∑ k ∈ s, c k • P.coroot k) z) (fun w hw ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by simp only [map_add, hu, hv])
    (fun a u _ hu ↦ by simp only [map_smul, hu]) hz_top
  obtain ⟨j, rfl⟩ := hw
  change P.toLinearMap (P.root j) (P.coroot y) =
    P.toLinearMap (P.root j) (∑ k ∈ s, c k • P.coroot k)
  have h2y : 2 * (P.posRootForm ℤ).form (P.root j) (P.root y) =
      P.toLinearMap (P.root j) (P.coroot y) * ((P.posRootForm ℤ).rootLength y : K) := by
    rw [(P.posRootForm ℤ).two_mul_apply_root_root j y, root_coroot_eq_pairing,
      ← (P.posRootForm ℤ).algebraMap_rootLength]
    simp only [algebraMap_int_eq, eq_intCast]
  have h2s : 2 * (P.posRootForm ℤ).form (P.root j) x =
      P.toLinearMap (P.root j) (∑ k ∈ s, c k • P.coroot k) *
        ((P.posRootForm ℤ).rootLength y : K) := by
    rw [hx, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, map_smul, smul_eq_mul,
      mul_left_comm 2 (c k), (P.posRootForm ℤ).two_mul_apply_root_root j k,
      root_coroot_eq_pairing, ← (P.posRootForm ℤ).algebraMap_rootLength, hconst k y]
    simp only [algebraMap_int_eq, eq_intCast]
    ring
  have hy_ne : ((P.posRootForm ℤ).rootLength y : K) ≠ 0 :=
    Int.cast_ne_zero.mpr ((P.posRootForm ℤ).rootLength_pos y).ne'
  apply mul_right_cancel₀ hy_ne
  rw [← h2y, ← h2s, hy]

omit [CharZero K] [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] in
private lemma antiFixedProj_coroot_eq {σ : P.Aut}
    (hinv : P.IsRootInvolution σ) (k : ι) :
    ((2 : K)⁻¹ • (LinearMap.id - σ.coweightEquiv.toLinearMap) : N →ₗ[K] N) (P.coroot k) =
      (2 : K)⁻¹ • (P.coroot k - P.coroot (σ.indexEquiv k)) := by
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, hinv.coweightEquiv_coroot]

omit [CharZero K] [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] in
private lemma antiFixedProj_compact_eq_zero {σ : P.Aut}
    (hinv : P.IsRootInvolution σ) {k : ι} (hk : k ∈ b.compactSimpleSet σ) :
    ((2 : K)⁻¹ • (LinearMap.id - σ.coweightEquiv.toLinearMap) : N →ₗ[K] N) (P.coroot k) = 0 := by
  rw [antiFixedProj_coroot_eq hinv k, (b.mem_compactSimpleSet.mp hk).2, sub_self, smul_zero]

omit [Nonempty ι] [P.IsIrreducible] in
private lemma antiFixedProj_pair_contrib [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hconst : let : Fintype ι := Fintype.ofFinite ι
      ∀ u v : ι, (P.posRootForm ℤ).rootLength u = (P.posRootForm ℤ).rootLength v)
    {i : ι} (hex : b.IsExceptionalSimpleRoot σ i)
    (v : (b.restrictedSimpleBase hnorm hsplit).support) (hv : v.1.1.1 = P.restrictedRoot σ i) :
    let π : N →ₗ[K] N := (2 : K)⁻¹ • (LinearMap.id - σ.coweightEquiv.toLinearMap)
    (2 : K)⁻¹ • (π (P.coroot i) + π (P.coroot ((b.satakeDiagramAut σ).indexEquiv i))) =
      ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot
        (b.unmultipliableSimpleMap hnorm hsplit v) : N) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have : HasUniqueDiv N := .of_isTorsionFree K N
  intro π
  obtain ⟨hi_split, -, -⟩ := (b.isExceptionalSimpleRoot_def σ i).mp hex
  have hinv : P.IsRootInvolution σ := ((b.isSplitInvolution_def σ).mp hsplit).1
  have hu₀_cor : ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot
      (b.unmultipliableSimpleMap hnorm hsplit v) : N) =
      (2 : K)⁻¹ • (P.coroot i - P.coroot (σ.indexEquiv i)) := by
    rw [b.coe_coroot_unmultipliableSimpleMap hnorm hsplit hi_split v hv,
      P.unmultipliableRestrictedCoroot_of_pairingIn_eq_one (hex.pairingIn_eq_one b hnorm hsplit),
      P.restrictedCoroot_of_pairingIn_one (hex.pairingIn_eq_one b hnorm hsplit)]
  obtain ⟨-, hmaps, hexp⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
  obtain ⟨c, hc_supp, hc⟩ := hexp i hi_split
  have hmem_bar : (b.satakeDiagramAut σ).indexEquiv i ∈ b.support :=
    (b.mem_splitSimpleSet.mp (hmaps hi_split)).1
  let := P.indexNeg
  have hc_root : P.root (-(σ.indexEquiv i)) =
      ∑ k ∈ b.support, ((if k = (b.satakeDiagramAut σ).indexEquiv i then (1 : K) else 0) +
        (c k : K)) • P.root k := by
    rw [P.root_neg_index, hc]
    simp_rw [← Nat.cast_smul_eq_nsmul K]
    simp [add_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem_bar]
  have hcor_neg : P.coroot (-(σ.indexEquiv i)) =
      ∑ k ∈ b.support, ((if k = (b.satakeDiagramAut σ).indexEquiv i then (1 : K) else 0) +
        (c k : K)) • P.coroot k := coroot_eq_sum_of_rootLength_const hconst hc_root rfl
  have hπ_neg : π (-P.coroot (σ.indexEquiv i)) =
      π (P.coroot ((b.satakeDiagramAut σ).indexEquiv i)) := by
    have hcn : P.coroot (-(σ.indexEquiv i)) = -P.coroot (σ.indexEquiv i) :=
      P.flip.root_neg_index (σ.indexEquiv i)
    rw [← hcn, hcor_neg, map_sum]
    have hsum : (∑ k ∈ b.support, π (((if k = (b.satakeDiagramAut σ).indexEquiv i
        then (1 : K) else 0) + (c k : K)) • P.coroot k)) =
        (∑ k ∈ b.support, π (if k = (b.satakeDiagramAut σ).indexEquiv i
          then P.coroot k else 0)) +
        ∑ k ∈ b.support, π ((c k : K) • P.coroot k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [add_smul, ite_smul, one_smul, zero_smul, map_add]
    have h1 : (∑ k ∈ b.support, π (if k = (b.satakeDiagramAut σ).indexEquiv i
        then P.coroot k else 0)) = π (P.coroot ((b.satakeDiagramAut σ).indexEquiv i)) := by
      rw [← map_sum, Finset.sum_ite_eq']; simp [hmem_bar]
    have h2 : (∑ k ∈ b.support, π ((c k : K) • P.coroot k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hck : c k = 0
        · simp [hck]
        · rw [map_smul, antiFixedProj_compact_eq_zero b hinv (hc_supp k hck), smul_zero]
    rw [hsum, h1, h2, add_zero]
  rw [← hπ_neg, map_neg, ← sub_eq_add_neg, ← map_sub]
  have hanti : P.coroot i - P.coroot (σ.indexEquiv i) ∈ P.antiFixedCoweightSubmodule σ := by
    have h1 := P.restrictedCoroot_mem_antiFixedCoweightSubmodule hinv i
    rwa [P.restrictedCoroot_of_pairingIn_one (hex.pairingIn_eq_one b hnorm hsplit)] at h1
  have hπ_fix : π (P.coroot i - P.coroot (σ.indexEquiv i)) =
      P.coroot i - P.coroot (σ.indexEquiv i) := by
    have hmem := P.mem_antiFixedCoweightSubmodule.mp hanti
    simp only [π, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, hmem, sub_neg_eq_add, ← two_smul K]
    rw [inv_smul_smul₀ two_ne_zero]
  rw [hπ_fix, hu₀_cor]

private lemma antiFixedProj_other_mem_span [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    {i : ι} (hex : b.IsExceptionalSimpleRoot σ i)
    (v : (b.restrictedSimpleBase hnorm hsplit).support) (hv : v.1.1.1 = P.restrictedRoot σ i)
    {k : ι} (hk : k ∈ b.support) (hki : k ≠ i)
    (hkb : k ≠ (b.satakeDiagramAut σ).indexEquiv i) :
    ((2 : K)⁻¹ • (LinearMap.id - σ.coweightEquiv.toLinearMap) : N →ₗ[K] N) (P.coroot k) ∈
      span K ((fun u : (b.unmultipliableSimpleBase hnorm hsplit).support ↦
        ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u.1 : N)) ''
        {u : (b.unmultipliableSimpleBase hnorm hsplit).support |
          u.1 ≠ b.unmultipliableSimpleMap hnorm hsplit v}) := by
  have : HasUniqueDiv M := .of_isTorsionFree K M
  have : HasUniqueDiv N := .of_isTorsionFree K N
  have hinv : P.IsRootInvolution σ := ((b.isSplitInvolution_def σ).mp hsplit).1
  by_cases hk_fix : σ.indexEquiv k = k
  · rw [antiFixedProj_compact_eq_zero b hinv (b.mem_compactSimpleSet.mpr ⟨hk, hk_fix⟩)]
    exact zero_mem _
  · obtain ⟨hi_split, -, -⟩ := (b.isExceptionalSimpleRoot_def σ i).mp hex
    have hne : (b.splitSimpleSet σ).Nonempty := ⟨i, hi_split⟩
    have hk_split : k ∈ b.splitSimpleSet σ := b.mem_splitSimpleSet.mpr ⟨hk, hk_fix⟩
    have hk_nf : k ∈ P.nonFixedRoots σ := P.mem_nonFixedRoots.mpr hk_fix
    let vk : (b.restrictedSimpleBase hnorm hsplit).support :=
      ⟨_, b.splitSimple_mk_mem_support hnorm hsplit hk_split⟩
    let uk : (P.restrictedRootPairing hnorm).unmultipliableRoots :=
      b.unmultipliableSimpleMap hnorm hsplit vk
    have huk_supp : uk ∈ (b.unmultipliableSimpleBase hnorm hsplit).support :=
      (b.mem_support_unmultipliableSimpleBase hnorm hsplit uk).mpr ⟨vk, rfl⟩
    have hvk_ne : vk ≠ v := fun heqv ↦ by
      have hrt : P.restrictedRoot σ i = P.restrictedRoot σ k := by
        rw [← hv]; exact (congrArg (fun x : (b.restrictedSimpleBase hnorm hsplit).support ↦
          x.1.1.1) heqv).symm
      obtain ⟨hiff, -⟩ := b.restrictedRoot_eq_iff_and_linearIndepOn hsplit
      rcases (hiff i hi_split k hk_split).mp hrt with rfl | rfl
      · exact hki rfl
      · exact hkb rfl
    have huk_ne : uk ≠ b.unmultipliableSimpleMap hnorm hsplit v := fun hequ ↦
      hvk_ne (b.unmultipliableSimpleMap_injective hnorm hsplit hequ)
    have huk_mem : ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot uk : N) ∈
        (fun u : (b.unmultipliableSimpleBase hnorm hsplit).support ↦
          ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u.1 : N)) ''
          {u : (b.unmultipliableSimpleBase hnorm hsplit).support |
            u.1 ≠ b.unmultipliableSimpleMap hnorm hsplit v} :=
      ⟨⟨uk, huk_supp⟩, huk_ne, rfl⟩
    have hcor_uk : ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot uk : N) =
        P.unmultipliableRestrictedCoroot σ k :=
      b.coe_coroot_unmultipliableSimpleMap hnorm hsplit hk_split vk rfl
    have hnot1 : P.pairingIn ℤ k (σ.indexEquiv k) ≠ 1 := fun hp1 ↦ by
      have hvk_mult : (P.restrictedRootPairing hnorm).IsMultipliableRoot vk.1.1 :=
        b.splitSimple_isMultipliableRoot hnorm hsplit hk_split
          ((P.two_smul_restrictedRoot_mem_iff hnorm hk_nf).mpr hp1)
      have hvi_mult : (P.restrictedRootPairing hnorm).IsMultipliableRoot v.1.1 :=
        ((P.restrictedRootPairing hnorm).isMultipliableRoot_iff).mpr
          ⟨⟨(2 : K) • P.restrictedRoot σ i, hex.two_smul_restrictedRoot_mem b hnorm hsplit⟩,
            Subtype.ext (by rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
              P.coe_restrictedRootPairing_root hnorm, hv])⟩
      exact hvk_ne (b.unique_isMultipliableRoot_restrictedSimpleBase hnorm hsplit hne
        hvk_mult hvi_mult)
    rw [P.unmultipliableRestrictedCoroot_of_pairingIn_ne_one hnot1] at hcor_uk
    rcases P.trichotomy_of_isNormalInvolution hnorm hk_nf with
        ⟨hk_neg, _⟩ | ⟨_, hk0⟩ | ⟨_, hk1⟩
    · have hpk : ((2 : K)⁻¹ • (LinearMap.id - σ.coweightEquiv.toLinearMap) : N →ₗ[K] N)
          (P.coroot k) =
          (2 : K) • ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot uk : N) := by
        rw [hcor_uk, P.restrictedCoroot_of_root_neg hk_neg, antiFixedProj_coroot_eq hinv k,
          show P.coroot (σ.indexEquiv k) = -P.coroot k by
            simpa using (P.coroot_eq_smul_coroot_iff.mpr
              (show P.root k = (-1 : K) • P.root (σ.indexEquiv k) by
                rw [hk_neg, neg_one_smul, neg_neg])),
          sub_neg_eq_add, ← two_smul K, inv_smul_smul₀ two_ne_zero, smul_inv_smul₀ two_ne_zero]
      rw [hpk]; exact smul_mem _ _ (subset_span huk_mem)
    · have hpk : ((2 : K)⁻¹ • (LinearMap.id - σ.coweightEquiv.toLinearMap) : N →ₗ[K] N)
          (P.coroot k) =
          ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot uk : N) := by
        rw [hcor_uk, P.restrictedCoroot_of_pairingIn_zero hk0, antiFixedProj_coroot_eq hinv k]
      rw [hpk]; exact subset_span huk_mem
    · exact absurd hk1 hnot1

/-- **Unit coefficient of exceptional simple coroots in `Θ̄^∨`
(`thm:restricted-root-exceptional-coefficients` (3b))**: if `σ` is a Satake involution, `i` is
an exceptional simple root, and `v` is the simple root of `b.restrictedSimpleBase hnorm hsplit`
representing `ᾱᵢ`, then the coefficient of `(b.unmultipliableSimpleMap hnorm hsplit v)^∨` in the
simple-coroot expansion of `Θ̄^∨ = P.restrictedCoroot σ b.highestRoot` equals `1`. -/
theorem IsExceptionalSimpleRoot.highestRestrictedCoroot_coeff_eq_one [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsat : b.IsSatakeInvolution σ) {i : ι}
    (hex : b.IsExceptionalSimpleRoot σ i)
    (v : (b.restrictedSimpleBase hnorm ((b.isSatakeInvolution_def σ).mp hsat).1).support)
    (hv : v.1.1.1 = P.restrictedRoot σ i)
    (g : (P.restrictedRootPairing hnorm).unmultipliableRoots → ℕ)
    (hg : P.restrictedCoroot σ b.highestRoot =
      ∑ u ∈ (b.unmultipliableSimpleBase hnorm
        ((b.isSatakeInvolution_def σ).mp hsat).1).support,
        g u • ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u : N)) :
    g (b.unmultipliableSimpleMap hnorm ((b.isSatakeInvolution_def σ).mp hsat).1 v) = 1 := by
  classical
  have : HasUniqueDiv M := .of_isTorsionFree K M
  have : HasUniqueDiv N := .of_isTorsionFree K N
  have hsplit : b.IsSplitInvolution σ := ((b.isSatakeInvolution_def σ).mp hsat).1
  have hinv : P.IsRootInvolution σ := ((b.isSplitInvolution_def σ).mp hsplit).1
  obtain ⟨hi_split, hne_bar, -⟩ := (b.isExceptionalSimpleRoot_def σ i).mp hex
  have hhex : b.IsExceptionalInvolution σ := (b.isExceptionalInvolution_def σ).mpr ⟨i, hex⟩
  have hnot_red : ¬ (P.restrictedRootPairing hnorm).IsReduced :=
    b.not_isReduced_of_isExceptionalInvolution hnorm hsplit hhex
  have hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced :=
    ((b.isExceptionalInvolution_tfae_of_not_isReduced hnorm hsat hnot_red).out 1 3).mp hhex
  have hΘ_neg : P.root (σ.indexEquiv b.highestRoot) = -P.root b.highestRoot :=
    ((b.isExceptionalInvolution_tfae_of_not_isReduced hnorm hsat hnot_red).out 1 2).mp hhex
  let : Fintype ι := Fintype.ofFinite ι
  have hconst := b.rootLength_const_of_isSimplyLaced
    (TauCeti.hasCartanType_classifiedDynkinType b) (TauCeti.valid_classifiedDynkinType b) hsl
  let bUnm := b.unmultipliableSimpleBase hnorm hsplit
  let u₀ := b.unmultipliableSimpleMap hnorm hsplit v
  have hu₀_supp : u₀ ∈ bUnm.support :=
    (b.mem_support_unmultipliableSimpleBase hnorm hsplit u₀).mpr ⟨v, rfl⟩
  let π : N →ₗ[K] N := (2 : K)⁻¹ • (LinearMap.id - σ.coweightEquiv.toLinearMap)
  obtain ⟨f, -, hf_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
  have hf_eq' : P.root b.highestRoot = ∑ k ∈ b.support, (f k : K) • P.root k := by
    simpa only [Nat.cast_smul_eq_nsmul] using hf_eq
  have hcor_Θ : P.coroot b.highestRoot = ∑ k ∈ b.support, (f k : K) • P.coroot k :=
    coroot_eq_sum_of_rootLength_const hconst hf_eq' rfl
  have hΘ_cor : P.restrictedCoroot σ b.highestRoot =
      (2 : K)⁻¹ • ∑ k ∈ b.support, (f k : K) • π (P.coroot k) := by
    have hneg_c : P.coroot (σ.indexEquiv b.highestRoot) = -P.coroot b.highestRoot := by
      simpa using (P.coroot_eq_smul_coroot_iff.mpr
        (show P.root b.highestRoot = (-1 : K) • P.root (σ.indexEquiv b.highestRoot) by
          rw [hΘ_neg, neg_one_smul, neg_neg]))
    have hπ_Θ : π (P.coroot b.highestRoot) = P.coroot b.highestRoot := by
      rw [antiFixedProj_coroot_eq hinv, hneg_c, sub_neg_eq_add, ← two_smul K,
        inv_smul_smul₀ two_ne_zero]
    rw [P.restrictedCoroot_of_root_neg hΘ_neg, ← hπ_Θ, hcor_Θ, map_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ map_smul π _ _
  have hfi : f i = 1 := hex.highestRoot_coeff_eq_one b hnorm hsat f hf_eq
  have hf_bar : f ((b.satakeDiagramAut σ).indexEquiv i) = 1 :=
    (hex.satakeDiagramAut b hsplit).highestRoot_coeff_eq_one b hnorm hsat f hf_eq
  have hpair_contrib : (2 : K)⁻¹ • ((f i : K) • π (P.coroot i) +
      (f ((b.satakeDiagramAut σ).indexEquiv i) : K) •
        π (P.coroot ((b.satakeDiagramAut σ).indexEquiv i))) =
      ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u₀ : N) := by
    rw [hfi, hf_bar, Nat.cast_one, one_smul, one_smul]
    exact antiFixedProj_pair_contrib b hnorm hsplit hconst hex v hv
  let S_other : Set N := (fun u : bUnm.support ↦
    ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u.1 : N)) ''
    {u : bUnm.support | u.1 ≠ u₀}
  have hdiff_in : P.restrictedCoroot σ b.highestRoot -
      ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u₀ : N) ∈ span K S_other := by
    have hsplit_pair : (∑ k ∈ b.support, (f k : K) • π (P.coroot k)) =
        ((f i : K) • π (P.coroot i) +
          (f ((b.satakeDiagramAut σ).indexEquiv i) : K) •
            π (P.coroot ((b.satakeDiagramAut σ).indexEquiv i))) +
        ∑ k ∈ (b.support.erase i).erase ((b.satakeDiagramAut σ).indexEquiv i),
          (f k : K) • π (P.coroot k) := by
      have hi_supp' : i ∈ b.support := (b.mem_splitSimpleSet.mp hi_split).1
      obtain ⟨-, hmaps, -⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
      have hbar_supp : (b.satakeDiagramAut σ).indexEquiv i ∈ b.support.erase i :=
        Finset.mem_erase.mpr ⟨hne_bar, (b.mem_splitSimpleSet.mp (hmaps hi_split)).1⟩
      rw [← Finset.add_sum_erase _ _ hi_supp', ← Finset.add_sum_erase _ _ hbar_supp, add_assoc]
    rw [hΘ_cor, hsplit_pair, smul_add, hpair_contrib, add_sub_cancel_left]
    refine smul_mem _ _ (sum_mem fun k hk ↦ smul_mem _ _ ?_)
    have h1 := Finset.mem_erase.mp hk
    have h2 := Finset.mem_erase.mp h1.2
    exact antiFixedProj_other_mem_span b hnorm hsplit hex v hv h2.2 h2.1 h1.1
  have hli : LinearIndependent K (fun u : bUnm.support ↦
      ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u.1 : N)) :=
    bUnm.linearIndepOn_coroot.linearIndependent.map'
      (P.antiFixedCoweightSubmodule σ).subtype (Submodule.ker_subtype _)
  have hcoeff0 : ((g u₀ : K) - 1) •
      ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u₀ : N) +
      ∑ u ∈ bUnm.support.erase u₀, (g u : K) •
        ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u : N) ∈ span K S_other := by
    have hsum : P.restrictedCoroot σ b.highestRoot -
        ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u₀ : N) =
        ((g u₀ : K) - 1) •
          ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u₀ : N) +
        ∑ u ∈ bUnm.support.erase u₀, (g u : K) •
          ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u : N) := by
      rw [hg, ← Finset.add_sum_erase _ _ hu₀_supp]
      simp only [sub_smul, one_smul, Nat.cast_smul_eq_nsmul K]
      abel
    rwa [← hsum]
  have hu₀_in : ((g u₀ : K) - 1) •
      ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u₀ : N) ∈ span K S_other := by
    have hrem : ∑ u ∈ bUnm.support.erase u₀, (g u : K) •
        ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u : N) ∈ span K S_other :=
      sum_mem fun u hu ↦ by
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
        exact smul_mem _ _ (subset_span ⟨⟨u, hmem⟩, hne, rfl⟩)
    exact (Submodule.add_mem_iff_left _ hrem).mp hcoeff0
  have hnot_mem : ((P.restrictedRootPairing hnorm).unmultipliablePairing.coroot u₀ : N) ∉
      span K S_other := by
    simpa [S_other] using hli.notMem_span_image
      (show (⟨u₀, hu₀_supp⟩ : bUnm.support) ∉ {u : bUnm.support | u.1 ≠ u₀} by simp)
  have hzero : (g u₀ : K) - 1 = 0 := by
    by_contra hne0
    exact hnot_mem (by
      have h := smul_mem (span K S_other) ((g u₀ : K) - 1)⁻¹ hu₀_in
      rwa [inv_smul_smul₀ hne0] at h)
  exact Nat.cast_injective (by simpa only [Nat.cast_one] using sub_eq_zero.mp hzero)

end UnitCoefficients

end Base

end RootPairing
