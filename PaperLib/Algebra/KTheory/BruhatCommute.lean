module

public import PaperLib.Algebra.KTheory.BruhatBimodule

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Left–Right Weyl Commutativity and Covariant Left Bruhat Operators

Building on `PaperLib.Algebra.KTheory.BruhatBimodule`, this module proves Matsumoto's crucial
commutation law `Commute (bruhatLeftWeyl s l hl) (bruhatRightWeyl s k hk)` between arbitrary left
and right adjacent Weyl permutations on `GL (Fin m) F × A` when `Nontrivial Fˣ` and
`IsSteinbergSymbol s` (Matsumoto 1969 and Milnor 1971, Section 12), and packages left-covariant
permutations via `Algebra.KTheory.IsLeftCovariant` so that operator identities among composites of
`bruhatLeftUpper` and `bruhatLeftWeyl` reduce to point evaluation at `(1, 1)`.

## Main declarations

* `Algebra.KTheory.bruhatLeftWeyl_comm_rightWeyl`: pairwise commutativity of `bruhatLeftWeyl` and
  `bruhatRightWeyl` for every Steinberg symbol `s`.
* `Algebra.KTheory.IsLeftCovariant`, `Algebra.KTheory.IsLeftCovariant.one`,
  `Algebra.KTheory.IsLeftCovariant.mul`, `Algebra.KTheory.IsLeftCovariant.inv`,
  `Algebra.KTheory.IsLeftCovariant.ext_at_one`,
  `Algebra.KTheory.IsLeftCovariant.eq_rightCentral_of_one`,
  `Algebra.KTheory.isLeftCovariant_bruhatRightCentral`,
  `Algebra.KTheory.isLeftCovariant_bruhatLeftUpper`,
  `Algebra.KTheory.isLeftCovariant_bruhatLeftWeyl`: left-covariant permutations, determination by
  evaluation at `(1, 1)`, central action on the matrix kernel, and covariance of all left Bruhat
  generators.
-/

public section

noncomputable section

open scoped MatrixGroups

namespace PaperLib.Algebra.KTheory

/-! ## Left–right Weyl commutativity -/

section BruhatWeylCommute

variable {F A : Type*} [Field F] [CommGroup A]

omit [Field F] [CommGroup A] in
private lemma adj_swap_lt_preserve {m : ℕ} {a b x y : Fin m} (hab : a.val + 1 = b.val)
    (h1 : ¬(x = a ∧ y = b)) (h2 : ¬(x = b ∧ y = a)) :
    Equiv.swap a b x < Equiv.swap a b y ↔ x < y := by
  simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at h1 h2 ⊢
  split_ifs
  all_goals omega

omit [CommGroup A] in
private lemma transvectionUnit_mem_inversion_of_zero_or_gt {m : ℕ} (w : Equiv.Perm (Fin m))
    {l₀ l' : Fin m} (hll' : l₀ < l') (r : F) (hr0 : w.symm l₀ < w.symm l' → r = 0) :
    TauCeti.transvectionUnit hll'.ne r ∈ TauCeti.unitriangularInversionGroup F w := by
  rw [TauCeti.mem_unitriangularInversionGroup_iff]
  refine ⟨TauCeti.UpperUnitriangularGroup.mem_iff.mp
    (transvectionUnit_mem_upperUnitriangular hll' r), fun a b hab hw ↦ ?_⟩
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
    Matrix.one_apply_ne hab.ne, zero_add, Matrix.single_apply]
  exact ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ by
    rw [← ha, ← hb] at hw
    exact hr0 hw

omit [CommGroup A] in
private lemma upper_mul_adj_entry {m : ℕ} {l₀ l' : Fin m} (hl_adj : l₀.val + 1 = l'.val)
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin m) F)
    (h₁ : g₁ ∈ TauCeti.upperUnitriangularGroup (Fin m) F)
    (h₂ : g₂ ∈ TauCeti.upperUnitriangularGroup (Fin m) F) :
    ((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' =
      (g₁ : Matrix (Fin m) (Fin m) F) l₀ l' + (g₂ : Matrix (Fin m) (Fin m) F) l₀ l' := by
  rw [Units.val_mul]
  exact upperUnitriangular_mul_adj_apply hl_adj
    (TauCeti.UpperUnitriangularGroup.mem_iff.mp h₁)
    (TauCeti.UpperUnitriangularGroup.mem_iff.mp h₂)

variable [Nontrivial Fˣ]

omit [CommGroup A] in
private lemma bruhatCoords_model {m : ℕ} (M₀ : Matrix.GeneralLinearGroup (Fin m) F)
    (w : Equiv.Perm (Fin m)) {l₀ l' k₀ k' : Fin m}
    (hll' : l₀ < l') (hkk' : k₀ < k') (r q₀ : F) (hr0 : w.symm l₀ < w.symm l' → r = 0)
    (hM₀ : M₀ = TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w *
      TauCeti.transvectionUnit hkk'.ne q₀) :
    bruhatPerm M₀ = w ∧ bruhatDiag M₀ = 1 ∧
      ((bruhatLeftUnip M₀ : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) l₀ l' = r ∧
      ((bruhatRightUnip M₀ : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) k₀ k' = q₀ := by
  let j_m : TauCeti.unitriangularInversionGroup F w :=
    ⟨TauCeti.transvectionUnit hll'.ne r, transvectionUnit_mem_inversion_of_zero_or_gt w hll' r hr0⟩
  let u_m : TauCeti.upperUnitriangularGroup (Fin m) F :=
    ⟨TauCeti.transvectionUnit hkk'.ne q₀, transvectionUnit_mem_upperUnitriangular hkk' q₀⟩
  obtain ⟨hw, hd, hj, hu⟩ := bruhatCoords_eq_of_eq (M := M₀) (w := w) (d := 1) (j := j_m)
    (u := u_m) (by simp [hM₀, j_m, u_m])
  refine ⟨hw, hd, ?_, ?_⟩
  · rw [hj]
    simp [j_m, TauCeti.coe_transvectionUnit_eq_one_add_single, hll'.ne]
  · rw [congrArg Subtype.val hu]
    simp [u_m, TauCeti.coe_transvectionUnit_eq_one_add_single, hkk'.ne]

omit [CommGroup A] in
private lemma bruhatCoords_mul_leftWeyl_eq {m : ℕ} (l : ℕ) (hl : l + 1 < m)
    (M : Matrix.GeneralLinearGroup (Fin m) F)
    (l₀ l' : Fin m) (hl₀ : l₀ = ⟨l, by omega⟩) (hl' : l' = ⟨l + 1, hl⟩) :
    (((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) l₀ l' = 0 →
        (bruhatPerm M).symm l₀ < (bruhatPerm M).symm l' →
        bruhatPerm (titsWeyl F m (Equiv.swap l₀ l') * M) = Equiv.swap l₀ l' * bruhatPerm M ∧
          bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M) = bruhatDiag M) ∧
      (((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) l₀ l' = 0 →
        (bruhatPerm M).symm l' < (bruhatPerm M).symm l₀ →
        bruhatPerm (titsWeyl F m (Equiv.swap l₀ l') * M) = Equiv.swap l₀ l' * bruhatPerm M ∧
          bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M) =
            pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(Equiv.swap l₀ l' * bruhatPerm M) *
              bruhatDiag M) ∧
      (∀ (r : F),
        ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) l₀ l' = r →
        ∀ (hr : r ≠ 0),
        bruhatPerm (titsWeyl F m (Equiv.swap l₀ l') * M) = bruhatPerm M ∧
          bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M) =
            pairUnits l₀ l' (-(Units.mk0 r hr)⁻¹) (-Units.mk0 r hr) ∘ ⇑(bruhatPerm M) *
              bruhatDiag M) := by
  subst hl₀
  subst hl'
  obtain ⟨h1, h2, h3⟩ := bruhatCoords_mul_leftWeyl l hl M
  refine ⟨h1, h2, fun r hr_eq hr ↦ ?_⟩
  have hrM : ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) ⟨l, _⟩ ⟨l + 1, hl⟩ ≠ 0 := hr_eq ▸ hr
  have hu : Units.mk0 _ hrM = Units.mk0 r hr := Units.ext hr_eq
  obtain ⟨hw, hd⟩ := h3 hrM
  rw [hu] at hd
  exact ⟨hw, hd⟩

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma pairUnits_comp_swap {m : ℕ} {a b : Fin m} (hab : a ≠ b) (x y : Fˣ) :
    pairUnits a b x y ∘ ⇑(Equiv.swap a b) = pairUnits a b y x := by
  ext i
  by_cases ha : i = a
  · simp [ha, pairUnits_def, hab.symm]
  · by_cases hb : i = b
    · simp [hb, pairUnits_def, hab.symm]
    · simp [pairUnits_def, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma pairUnits_neg_inv {m : ℕ} (a b : Fin m) (u : Fˣ) :
    pairUnits a b (-u) (-u⁻¹) = pairUnits a b (-u) ((-u)⁻¹) :=
  funext fun _ ↦ by simp [pairUnits_def]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma pairUnits_neg_one {m : ℕ} (a b : Fin m) :
    pairUnits a b (-1 : Fˣ) (-1 : Fˣ) = pairUnits a b (-1 : Fˣ) ((-1 : Fˣ)⁻¹) :=
  funext fun _ ↦ by simp [pairUnits_def]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma pairUnits_neg_inv_left {m : ℕ} (a b : Fin m) (u : Fˣ) :
    pairUnits a b (-u⁻¹) (-u) = pairUnits a b (-u⁻¹) ((-u⁻¹)⁻¹) :=
  funext fun _ ↦ by simp [pairUnits_def]

omit [CommGroup A] in
private lemma bruhatCoords_mul_rightWeyl_eq {m : ℕ} (k : ℕ) (hk : k + 1 < m)
    (M : Matrix.GeneralLinearGroup (Fin m) F)
    (k₀ k' : Fin m) (hk₀ : k₀ = ⟨k, by omega⟩) (hk' : k' = ⟨k + 1, hk⟩) :
    (bruhatPerm M k₀ < bruhatPerm M k' →
        bruhatPerm (M * titsWeyl F m (Equiv.swap k₀ k')) = bruhatPerm M * Equiv.swap k₀ k' ∧
          bruhatDiag (M * titsWeyl F m (Equiv.swap k₀ k')) =
            bruhatDiag M ∘ ⇑(Equiv.swap k₀ k')) ∧
      (bruhatPerm M k' < bruhatPerm M k₀ →
        ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) k₀ k' = 0 →
        bruhatPerm (M * titsWeyl F m (Equiv.swap k₀ k')) = bruhatPerm M * Equiv.swap k₀ k' ∧
          bruhatDiag (M * titsWeyl F m (Equiv.swap k₀ k')) =
            pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) * (bruhatDiag M ∘ ⇑(Equiv.swap k₀ k'))) ∧
      (bruhatPerm M k' < bruhatPerm M k₀ →
        ∀ (q : F),
        ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) k₀ k' = q →
        ∀ (hq : q ≠ 0),
        let qp := Units.mk0 q hq * bruhatDiag M k₀ * (bruhatDiag M k')⁻¹
        bruhatPerm (M * titsWeyl F m (Equiv.swap k₀ k')) = bruhatPerm M ∧
          bruhatDiag (M * titsWeyl F m (Equiv.swap k₀ k')) =
            pairUnits k₀ k' (-qp) (-qp⁻¹) * (bruhatDiag M ∘ ⇑(Equiv.swap k₀ k'))) := by
  subst hk₀
  subst hk'
  obtain ⟨h1, h2, h3⟩ := bruhatCoords_mul_rightWeyl k hk M
  refine ⟨h1, h2, fun hgt q hq_eq hq ↦ ?_⟩
  have hqM : ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) ⟨k, _⟩ ⟨k + 1, hk⟩ ≠ 0 := hq_eq ▸ hq
  have hu : Units.mk0 _ hqM = Units.mk0 q hq := Units.ext hq_eq
  obtain ⟨hw, hd⟩ := h3 hgt hqM
  rw [hu] at hd
  exact ⟨hw, hd⟩

private lemma bruhatLeftWeyl_comm_rightWeyl_same {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (l k : ℕ) (hl : l + 1 < m) (hk : k + 1 < m)
    (l₀ l' k₀ k' : Fin m) (hl₀ : l₀ = ⟨l, by omega⟩) (hl' : l' = ⟨l + 1, hl⟩)
    (hk₀ : k₀ = ⟨k, by omega⟩) (hk' : k' = ⟨k + 1, hk⟩)
    (hll' : l₀ < l') (hkk' : k₀ < k')
    (w : Equiv.Perm (Fin m)) (q₀ : F) (hwk₀ : w k₀ = l₀) (hwk' : w k' = l')
    (M₀ : Matrix.GeneralLinearGroup (Fin m) F)
    (hM₀ : M₀ = TauCeti.transvectionUnit hll'.ne (0 : F) * titsWeyl F m w *
      TauCeti.transvectionUnit hkk'.ne q₀) :
    bruhatLeftWeylFactor s l hl (M₀ * titsWeyl F m (Equiv.swap k₀ k')) =
      bruhatLeftWeylFactor s l hl M₀ *
        bruhatRightWeylFactor s k hk (titsWeyl F m (Equiv.swap l₀ l') * M₀) := by
  classical
  have hl_adj : l₀.val + 1 = l'.val := by simp [hl₀, hl']
  have hk_adj : k₀.val + 1 = k'.val := by simp [hk₀, hk']
  let s_l := Equiv.swap l₀ l'
  let s_k := Equiv.swap k₀ k'
  have hsymm_lt : w.symm l₀ < w.symm l' := by
    rw [← hwk₀, ← hwk', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hkk'
  have hsw_eq : s_l * w = w * s_k := by
    ext x
    by_cases hxk₀ : x = k₀
    · rw [hxk₀]
      simp [s_l, s_k, hwk₀, hwk']
    · by_cases hxk' : x = k'
      · rw [hxk']
        simp [s_l, s_k, hwk₀, hwk']
      · have hwx₀ : w x ≠ l₀ := fun h ↦ hxk₀ (w.injective (h.trans hwk₀.symm))
        have hwx' : w x ≠ l' := fun h ↦ hxk' (w.injective (h.trans hwk'.symm))
        simp [s_l, s_k, Equiv.swap_apply_of_ne_of_ne hxk₀ hxk',
          Equiv.swap_apply_of_ne_of_ne hwx₀ hwx']
  obtain ⟨hw₀, hd₀, hr₀, _⟩ := bruhatCoords_model M₀ w hll' hkk' 0 q₀ (fun _ ↦ rfl) hM₀
  have hfL₀ : bruhatLeftWeylFactor s l hl M₀ = 1 := by
    rw [bruhatLeftWeylFactor_eq s l hl M₀ l₀ l' hl₀ hl']
    simp [hw₀, hr₀, hsymm_lt]
  obtain ⟨hL1, _, _⟩ := bruhatCoords_mul_leftWeyl_eq l hl M₀ l₀ l' hl₀ hl'
  have hd_WL : bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M₀) = 1 :=
    (hL1 hr₀ (hw₀ ▸ hsymm_lt)).2.trans hd₀
  have hfR_WL : bruhatRightWeylFactor s k hk (titsWeyl F m (Equiv.swap l₀ l') * M₀) = 1 :=
    bruhatRightWeylFactor_of_diag_one hs k hk hd_WL
  rw [hfL₀, hfR_WL, mul_one]
  have hsign_eq : titsSign F m w k₀ = titsSign F m w k' :=
    titsSign_eq_of_apply_adj F hk_adj hl_adj hwk₀ hwk'
  have hconj_q : titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne q₀ =
      TauCeti.transvectionUnit hll'.ne q₀ * titsWeyl F m w := by
    have hc := titsWeyl_conj_transvectionUnit F w hkk'.ne q₀
    have hparam : (titsSign F m w k₀ : F) * q₀ * (((titsSign F m w k')⁻¹ : Fˣ) : F) = q₀ := by
      rw [hsign_eq, mul_comm (titsSign F m w k' : F) q₀, mul_assoc, Units.mul_inv, mul_one]
    have htransv : TauCeti.transvectionUnit (w.injective.ne hkk'.ne)
        ((titsSign F m w k₀ : F) * q₀ * (((titsSign F m w k')⁻¹ : Fˣ) : F)) =
        TauCeti.transvectionUnit hll'.ne q₀ := by
      rw [hparam]
      apply Units.ext
      simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hwk₀, hwk']
    rw [htransv] at hc
    rw [← hc]
    group
  have hMWk : M₀ * titsWeyl F m s_k =
      TauCeti.transvectionUnit hll'.ne q₀ * titsWeyl F m (w * s_k) *
        TauCeti.transvectionUnit hkk'.ne 0 := by
    have hw_lt : w k₀ < w k' := by
      rw [hwk₀, hwk']
      exact hll'
    rw [hM₀]
    dsimp only [s_k]
    rw [TauCeti.transvectionUnit_zero, one_mul, TauCeti.transvectionUnit_zero, mul_one, hconj_q,
      mul_assoc, titsWeyl_mul_swap_of_lt F hk_adj hw_lt]
  have hgt_wsk : (w * s_k).symm l' < (w * s_k).symm l₀ := by
    have h1 : (w * s_k) k₀ = l' := by simp [s_k, hwk']
    have h2 : (w * s_k) k' = l₀ := by simp [s_k, hwk₀]
    rw [← h1, ← h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hkk'
  obtain ⟨hw_mk, hd_mk, hr_mk, _⟩ := bruhatCoords_model (M₀ * titsWeyl F m (Equiv.swap k₀ k'))
    (w * s_k) hll' hkk' q₀ 0 (fun h ↦ False.elim (lt_asymm hgt_wsk h)) hMWk
  rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
  simp only [hw_mk, hd_mk, torusCocycle_one_right hs, mul_one]
  split_ifs with hq_zero hlt_bad
  · exact False.elim (lt_asymm hgt_wsk hlt_bad)
  · have hss : Equiv.swap l₀ l' * (w * s_k) = w := by
      change s_l * (w * s_k) = w
      rw [← hsw_eq, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hss]
    exact weylTorusCocycle_pairUnits_eq_one hs hk_adj hl_adj hwk₀ hwk' (Units.ext (by simp))
  · have hq₀_ne : q₀ ≠ 0 := hr_mk ▸ hq_zero
    have huq : Units.mk0 _ hq_zero = Units.mk0 q₀ hq₀_ne := Units.ext hr_mk
    rw [huq, ← hsw_eq, weylTorusCocycle_swap_mul_of_lt s hl_adj hsymm_lt]
    let uq := Units.mk0 q₀ hq₀_ne
    rw [pairUnits_comp_swap hll'.ne, weylTorusCocycle_pairUnits_eq_one hs hk_adj hl_adj hwk₀ hwk'
      (Units.ext (by simp)), mul_one]
    simp only [pairUnits_def, hll'.ne.symm, ↓reduceIte, neg_neg]
    exact (steinberg_neg_inv hs uq).1

private lemma bruhatLeftWeyl_comm_rightWeyl_disjoint {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (l k : ℕ) (hl : l + 1 < m) (hk : k + 1 < m)
    (l₀ l' k₀ k' : Fin m) (hl₀ : l₀ = ⟨l, by omega⟩) (hl' : l' = ⟨l + 1, hl⟩)
    (hk₀ : k₀ = ⟨k, by omega⟩) (hk' : k' = ⟨k + 1, hk⟩)
    (hll' : l₀ < l') (hkk' : k₀ < k')
    (w : Equiv.Perm (Fin m)) (r q₀ : F)
    (hr0 : w.symm l₀ < w.symm l' → r = 0)
    (hnot1 : ¬(w k₀ = l₀ ∧ w k' = l'))
    (hnot2 : ¬(w k' = l₀ ∧ w k₀ = l'))
    (M₀ : Matrix.GeneralLinearGroup (Fin m) F)
    (hM₀ : M₀ = TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w *
      TauCeti.transvectionUnit hkk'.ne q₀) :
    bruhatLeftWeylFactor s l hl (M₀ * titsWeyl F m (Equiv.swap k₀ k')) =
      bruhatLeftWeylFactor s l hl M₀ *
        bruhatRightWeylFactor s k hk (titsWeyl F m (Equiv.swap l₀ l') * M₀) := by
  classical
  have hl_adj : l₀.val + 1 = l'.val := by simp [hl₀, hl']
  have hk_adj : k₀.val + 1 = k'.val := by simp [hk₀, hk']
  let s_l := Equiv.swap l₀ l'
  let s_k := Equiv.swap k₀ k'
  obtain ⟨hw₀, hd₀, hr₀, hq₀⟩ := bruhatCoords_model M₀ w hll' hkk' r q₀ hr0 hM₀
  have hnot1_symm : ¬(w.symm l₀ = k₀ ∧ w.symm l' = k') := fun ⟨h1, h2⟩ ↦
    hnot1 ⟨by rw [← h1, Equiv.apply_symm_apply], by rw [← h2, Equiv.apply_symm_apply]⟩
  have hnot2_symm : ¬(w.symm l₀ = k' ∧ w.symm l' = k₀) := fun ⟨h1, h2⟩ ↦
    hnot2 ⟨by rw [← h1, Equiv.apply_symm_apply], by rw [← h2, Equiv.apply_symm_apply]⟩
  have hpres_l : (s_l * w) k₀ < (s_l * w) k' ↔ w k₀ < w k' :=
    adj_swap_lt_preserve hl_adj hnot1 (fun ⟨h1, h2⟩ ↦ hnot2 ⟨h2, h1⟩)
  have hpres_k : (w * s_k).symm l₀ < (w * s_k).symm l' ↔ w.symm l₀ < w.symm l' :=
    adj_swap_lt_preserve hk_adj hnot1_symm hnot2_symm
  have hMWk_r : ((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
      Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = r := by
    rcases lt_or_gt_of_ne (w.injective.ne hkk'.ne) with hlt_k | hgt_k
    · let c_l : F := (titsSign F m w k₀ : F) * q₀ * (((titsSign F m w k')⁻¹ : Fˣ) : F)
      have he_move : titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne q₀ =
          TauCeti.transvectionUnit hlt_k.ne c_l * titsWeyl F m w := by
        rw [← titsWeyl_conj_transvectionUnit F w hkk'.ne q₀]
        group
      let u_top : TauCeti.upperUnitriangularGroup (Fin m) F :=
        ⟨TauCeti.transvectionUnit hll'.ne r * TauCeti.transvectionUnit hlt_k.ne c_l,
          mul_mem (transvectionUnit_mem_upperUnitriangular hll' r)
            (transvectionUnit_mem_upperUnitriangular hlt_k c_l)⟩
      have hu_top_entry : ((u_top : Matrix.GeneralLinearGroup (Fin m) F) :
          Matrix (Fin m) (Fin m) F) l₀ l' = r := by
        change ((TauCeti.transvectionUnit hll'.ne r * TauCeti.transvectionUnit hlt_k.ne c_l :
          Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = r
        rw [upper_mul_adj_entry hl_adj _ _
          (transvectionUnit_mem_upperUnitriangular hll' r)
          (transvectionUnit_mem_upperUnitriangular hlt_k c_l)]
        simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hll'.ne, hnot1]
      let M₁ := titsWeyl F m (w * s_k)
      have hM₁ := bruhatCoords_eq_of_eq (M := M₁) (w := w * s_k) (d := 1) (j := 1) (u := 1)
        (by simp [M₁])
      have hprod : M₀ * titsWeyl F m (Equiv.swap k₀ k') =
          (u_top : Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
        rw [hM₀]
        dsimp only [u_top, M₁, s_k]
        rw [mul_assoc (TauCeti.transvectionUnit hll'.ne r), he_move,
          ← titsWeyl_mul_swap_of_lt F hk_adj hlt_k]
        group
      obtain ⟨j', h', _, hjh, _, _, _, hj', _⟩ := exists_bruhat_leftUpper u_top M₁
      rw [hprod, hj']
      have hsum : ((u_top : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' =
          ((j' : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' +
            ((h' : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' := by
        have hm := congrArg (fun g : Matrix.GeneralLinearGroup (Fin m) F ↦
          (g : Matrix (Fin m) (Fin m) F) l₀ l') hjh
        rw [hM₁.2.2.1, Subgroup.coe_one, mul_one] at hm
        exact hm.trans (upper_mul_adj_entry hl_adj _ _
          (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup _ j'.2)
          (TauCeti.unitriangularStabilizerGroup_le_upperUnitriangularGroup _ h'.2))
      rcases lt_or_gt_of_ne (w.symm.injective.ne hll'.ne) with hlt_l | hgt_l
      · have hj'0 := (TauCeti.mem_unitriangularInversionGroup_iff.mp j'.2).2 l₀ l' hll'
          (hM₁.1 ▸ hpres_k.mpr hlt_l)
        rw [hj'0, hr0 hlt_l]
      · have hh'0 := (TauCeti.mem_unitriangularStabilizerGroup_iff.mp h'.2).2 l₀ l' hll'
          (hM₁.1 ▸ (not_lt.mp (mt hpres_k.mp (not_lt_of_gt hgt_l))).lt_of_ne
            ((w * s_k).symm.injective.ne hll'.ne).symm)
        rw [hu_top_entry, hh'0, add_zero] at hsum
        exact hsum.symm
    · by_cases hq_z : q₀ = 0
      · have hprod : M₀ * titsWeyl F m (Equiv.swap k₀ k') =
            TauCeti.transvectionUnit hll'.ne r * titsWeyl F m (w * s_k) *
              TauCeti.diagGL (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) *
              (1 : Matrix.GeneralLinearGroup (Fin m) F) := by
          rw [hM₀]
          dsimp only [s_k]
          rw [hq_z, TauCeti.transvectionUnit_zero, mul_one, mul_one, mul_assoc,
            titsWeyl_mul_swap_of_gt F hk_adj hgt_k, mul_assoc]
        let j_m : TauCeti.unitriangularInversionGroup F (w * s_k) :=
          ⟨TauCeti.transvectionUnit hll'.ne r,
            transvectionUnit_mem_inversion_of_zero_or_gt (w * s_k) hll' r
              (fun h ↦ hr0 (hpres_k.mp h))⟩
        obtain ⟨_, _, hj', _⟩ := bruhatCoords_eq_of_eq
          (M := M₀ * titsWeyl F m (Equiv.swap k₀ k'))
          (w := w * s_k) (d := pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) (j := j_m) (u := 1) hprod
        rw [hj']
        simp [j_m, TauCeti.coe_transvectionUnit_eq_one_add_single, hll'.ne]
      · let uq := Units.mk0 q₀ hq_z
        let c_l : F := (titsSign F m w k' : F) * q₀⁻¹ * (((titsSign F m w k₀)⁻¹ : Fˣ) : F)
        have he_move : titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne.symm (q₀⁻¹) =
            TauCeti.transvectionUnit hgt_k.ne c_l * titsWeyl F m w := by
          rw [← titsWeyl_conj_transvectionUnit F w hkk'.ne.symm (q₀⁻¹)]
          group
        let u_top : TauCeti.upperUnitriangularGroup (Fin m) F :=
          ⟨TauCeti.transvectionUnit hll'.ne r * TauCeti.transvectionUnit hgt_k.ne c_l,
            mul_mem (transvectionUnit_mem_upperUnitriangular hll' r)
              (transvectionUnit_mem_upperUnitriangular hgt_k c_l)⟩
        have hu_top_entry : ((u_top : Matrix.GeneralLinearGroup (Fin m) F) :
            Matrix (Fin m) (Fin m) F) l₀ l' = r := by
          change ((TauCeti.transvectionUnit hll'.ne r * TauCeti.transvectionUnit hgt_k.ne c_l :
            Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = r
          rw [upper_mul_adj_entry hl_adj _ _
            (transvectionUnit_mem_upperUnitriangular hll' r)
            (transvectionUnit_mem_upperUnitriangular hgt_k c_l)]
          simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hll'.ne, hnot2]
        let u_bot : TauCeti.upperUnitriangularGroup (Fin m) F :=
          ⟨TauCeti.transvectionUnit hkk'.ne (-q₀⁻¹),
            transvectionUnit_mem_upperUnitriangular hkk' (-q₀⁻¹)⟩
        let M₁ := titsWeyl F m w * TauCeti.diagGL (pairUnits k₀ k' (-uq) (-uq⁻¹)) *
          (u_bot : Matrix.GeneralLinearGroup (Fin m) F)
        have hM₁ := bruhatCoords_eq_of_eq (M := M₁) (w := w)
          (d := pairUnits k₀ k' (-uq) (-uq⁻¹)) (j := 1) (u := u_bot) (by simp [M₁])
        have hprod : M₀ * titsWeyl F m (Equiv.swap k₀ k') =
            (u_top : Matrix.GeneralLinearGroup (Fin m) F) * M₁ := by
          rw [hM₀]
          dsimp only [u_top, M₁, u_bot, uq]
          rw [mul_assoc (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w),
            transvectionUnit_mul_titsWeyl_swap_eq hk_adj hq_z,
            ← mul_assoc (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w),
            ← mul_assoc (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w),
            mul_assoc (TauCeti.transvectionUnit hll'.ne r), he_move]
          group
        obtain ⟨j', h', _, hjh, _, _, _, hj', _⟩ := exists_bruhat_leftUpper u_top M₁
        rw [hprod, hj']
        have hsum : ((u_top : Matrix.GeneralLinearGroup (Fin m) F) :
            Matrix (Fin m) (Fin m) F) l₀ l' =
            ((j' : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' +
              ((h' : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' := by
          have hm := congrArg (fun g : Matrix.GeneralLinearGroup (Fin m) F ↦
            (g : Matrix (Fin m) (Fin m) F) l₀ l') hjh
          rw [hM₁.2.2.1, Subgroup.coe_one, mul_one] at hm
          exact hm.trans (upper_mul_adj_entry hl_adj _ _
            (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup _ j'.2)
            (TauCeti.unitriangularStabilizerGroup_le_upperUnitriangularGroup _ h'.2))
        rcases lt_or_gt_of_ne (w.symm.injective.ne hll'.ne) with hlt_l | hgt_l
        · rw [(TauCeti.mem_unitriangularInversionGroup_iff.mp j'.2).2 l₀ l' hll' (hM₁.1 ▸ hlt_l),
            hr0 hlt_l]
        · rw [hu_top_entry,
            (TauCeti.mem_unitriangularStabilizerGroup_iff.mp h'.2).2 l₀ l' hll' (hM₁.1 ▸ hgt_l),
            add_zero] at hsum
          exact hsum.symm
  obtain ⟨hR1, hR2, hR3⟩ := bruhatCoords_mul_rightWeyl_eq k hk M₀ k₀ k' hk₀ hk'
  by_cases hlt_l : w.symm l₀ < w.symm l'
  · have hr_z : r = 0 := hr0 hlt_l
    obtain ⟨hL1, _, _⟩ := bruhatCoords_mul_leftWeyl_eq l hl M₀ l₀ l' hl₀ hl'
    have hd_WL : bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M₀) = 1 :=
      (hL1 (hr₀.trans hr_z) (hw₀ ▸ hlt_l)).2.trans hd₀
    rw [bruhatRightWeylFactor_of_diag_one hs k hk hd_WL, mul_one]
    have hf₀ : bruhatLeftWeylFactor s l hl M₀ = 1 := by
      rw [bruhatLeftWeylFactor_eq s l hl M₀ l₀ l' hl₀ hl']
      simp [hw₀, hr₀, hr_z, hlt_l]
    rw [hf₀]
    rcases lt_or_gt_of_ne (w.injective.ne hkk'.ne) with hlt_k | hgt_k
    · have hw_mk : bruhatPerm (M₀ * titsWeyl F m (Equiv.swap k₀ k')) = w * s_k :=
        hw₀ ▸ (hR1 (hw₀ ▸ hlt_k)).1
      rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
      simp [hw_mk, hMWk_r, hr_z, hpres_k.mpr hlt_l]
    · by_cases hq_z : q₀ = 0
      · have hw_mk : bruhatPerm (M₀ * titsWeyl F m (Equiv.swap k₀ k')) = w * s_k :=
          hw₀ ▸ (hR2 (hw₀ ▸ hgt_k) (hq₀.trans hq_z)).1
        rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
        simp [hw_mk, hMWk_r, hr_z, hpres_k.mpr hlt_l]
      · have hw_mk : bruhatPerm (M₀ * titsWeyl F m (Equiv.swap k₀ k')) = w :=
          (hR3 (hw₀ ▸ hgt_k) q₀ hq₀ hq_z).1.trans hw₀
        rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
        simp [hw_mk, hMWk_r, hr_z, hlt_l]
  · have hgt_l : w.symm l' < w.symm l₀ :=
      lt_of_le_of_ne (not_lt.mp hlt_l) (w.symm.injective.ne hll'.ne).symm
    have hWL_q : ((bruhatRightUnip (titsWeyl F m (Equiv.swap l₀ l') * M₀) :
        Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) k₀ k' = q₀ := by
      by_cases hr_z : r = 0
      · have hWLN : titsWeyl F m (Equiv.swap l₀ l') * M₀ =
            (1 : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m (s_l * w) *
              TauCeti.diagGL (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(s_l * w)) *
              TauCeti.transvectionUnit hkk'.ne q₀ := by
          rw [hM₀]
          dsimp only [s_l]
          rw [hr_z, TauCeti.transvectionUnit_zero, one_mul, one_mul,
            ← mul_assoc (titsWeyl F m (Equiv.swap l₀ l')),
            titsWeyl_swap_mul_of_gt F hl_adj hgt_l,
            mul_assoc (TauCeti.diagGL _),
            ← titsWeyl_inv_conj_diagGL F (Equiv.swap l₀ l' * w)
              (pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ))]
          group
        obtain ⟨_, _, _, hu_w⟩ := bruhatCoords_eq_of_eq
          (M := titsWeyl F m (Equiv.swap l₀ l') * M₀)
          (w := s_l * w) (d := pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(s_l * w)) (j := 1)
          (u := ⟨TauCeti.transvectionUnit hkk'.ne q₀,
            transvectionUnit_mem_upperUnitriangular hkk' q₀⟩) hWLN
        rw [congrArg Subtype.val hu_w]
        simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hkk'.ne]
      · let ur := Units.mk0 r hr_z
        let c_r : F :=
          (((titsSign F m w (w.symm l'))⁻¹ : Fˣ) : F) * r⁻¹ * (titsSign F m w (w.symm l₀) : F)
        let u_r : TauCeti.upperUnitriangularGroup (Fin m) F :=
          ⟨TauCeti.transvectionUnit hgt_l.ne c_r * TauCeti.transvectionUnit hkk'.ne q₀,
            mul_mem (transvectionUnit_mem_upperUnitriangular hgt_l c_r)
              (transvectionUnit_mem_upperUnitriangular hkk' q₀)⟩
        have he_move : TauCeti.transvectionUnit hll'.ne.symm (r⁻¹) * titsWeyl F m w =
            titsWeyl F m w * TauCeti.transvectionUnit hgt_l.ne c_r := by
          rw [← titsWeyl_inv_conj_transvectionUnit F w hll'.ne.symm (r⁻¹)]
          group
        have hd_m : TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur)) * titsWeyl F m w =
            titsWeyl F m w * TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur) ∘ ⇑w) := by
          rw [← titsWeyl_inv_conj_diagGL F w (pairUnits l₀ l' (-ur⁻¹) (-ur))]
          group
        have hWLN : titsWeyl F m (Equiv.swap l₀ l') * M₀ =
            TauCeti.transvectionUnit hll'.ne (-r⁻¹) * titsWeyl F m w *
              TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur) ∘ ⇑w) *
              (u_r : Matrix.GeneralLinearGroup (Fin m) F) := by
          have hcell : titsWeyl F m (Equiv.swap l₀ l') * TauCeti.transvectionUnit hll'.ne r =
              TauCeti.transvectionUnit hll'.ne (-r⁻¹) *
                TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur)) *
                TauCeti.transvectionUnit hll'.ne.symm (r⁻¹) :=
            titsWeyl_swap_mul_transvectionUnit_eq hl_adj hr_z
          rw [hM₀]
          dsimp only [u_r]
          calc
            titsWeyl F m (Equiv.swap l₀ l') *
                (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w *
                  TauCeti.transvectionUnit hkk'.ne q₀)
              = (titsWeyl F m (Equiv.swap l₀ l') * TauCeti.transvectionUnit hll'.ne r) *
                  titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne q₀ := by
                  simp only [mul_assoc]
            _ = TauCeti.transvectionUnit hll'.ne (-r⁻¹) *
                  TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur)) *
                  (TauCeti.transvectionUnit hll'.ne.symm (r⁻¹) * titsWeyl F m w) *
                  TauCeti.transvectionUnit hkk'.ne q₀ := by
                  rw [hcell]
                  simp only [mul_assoc]
            _ = TauCeti.transvectionUnit hll'.ne (-r⁻¹) *
                  (TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur)) * titsWeyl F m w) *
                  TauCeti.transvectionUnit hgt_l.ne c_r *
                  TauCeti.transvectionUnit hkk'.ne q₀ := by
                  rw [he_move]
                  simp only [mul_assoc]
            _ = _ := by
                  rw [hd_m]
                  simp only [mul_assoc]
        let j_m : TauCeti.unitriangularInversionGroup F w :=
          ⟨TauCeti.transvectionUnit hll'.ne (-r⁻¹),
            transvectionUnit_mem_inversion_of_zero_or_gt w hll' (-r⁻¹)
              (fun h ↦ False.elim (lt_asymm hgt_l h))⟩
        obtain ⟨_, _, _, hu_w⟩ := bruhatCoords_eq_of_eq
          (M := titsWeyl F m (Equiv.swap l₀ l') * M₀)
          (w := w) (d := pairUnits l₀ l' (-ur⁻¹) (-ur) ∘ ⇑w) (j := j_m) (u := u_r) hWLN
        rw [congrArg Subtype.val hu_w]
        change ((TauCeti.transvectionUnit hgt_l.ne c_r * TauCeti.transvectionUnit hkk'.ne q₀ :
          Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) k₀ k' = q₀
        rw [upper_mul_adj_entry hk_adj _ _
          (transvectionUnit_mem_upperUnitriangular hgt_l c_r)
          (transvectionUnit_mem_upperUnitriangular hkk' q₀)]
        simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
          Matrix.one_apply_ne hkk'.ne, Matrix.single_apply, zero_add, and_self, ↓reduceIte]
        have hfalse : ¬(w.symm l' = k₀ ∧ w.symm l₀ = k') := fun ⟨h1, h2⟩ ↦ hnot2_symm ⟨h2, h1⟩
        simp [hfalse]
    have hcomm_core : ∀ (w_L : Equiv.Perm (Fin m)) (x_L : Fˣ),
        (w_L k₀ < w_L k' ↔ w k₀ < w k') →
        bruhatPerm (titsWeyl F m (Equiv.swap l₀ l') * M₀) = w_L →
        bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M₀) = pairUnits l₀ l' x_L x_L⁻¹ ∘ ⇑w_L →
        bruhatLeftWeylFactor s l hl M₀ =
          weylTorusCocycle s m w_L (pairUnits l₀ l' x_L x_L⁻¹) →
        (∀ d_R : Fin m → Fˣ,
          (bruhatPerm (M₀ * titsWeyl F m (Equiv.swap k₀ k')) = w * s_k →
            bruhatDiag (M₀ * titsWeyl F m (Equiv.swap k₀ k')) = d_R →
            bruhatLeftWeylFactor s l hl (M₀ * titsWeyl F m (Equiv.swap k₀ k')) =
              weylTorusCocycle s m (w_L * s_k) (pairUnits l₀ l' x_L x_L⁻¹) *
                torusCocycle s m (pairUnits l₀ l' x_L x_L⁻¹ ∘ ⇑(w_L * s_k)) d_R) ∧
          (bruhatPerm (M₀ * titsWeyl F m (Equiv.swap k₀ k')) = w →
            bruhatDiag (M₀ * titsWeyl F m (Equiv.swap k₀ k')) = d_R →
            bruhatLeftWeylFactor s l hl (M₀ * titsWeyl F m (Equiv.swap k₀ k')) =
              weylTorusCocycle s m w_L (pairUnits l₀ l' x_L x_L⁻¹) *
                torusCocycle s m (pairUnits l₀ l' x_L x_L⁻¹ ∘ ⇑w_L) d_R)) →
        bruhatLeftWeylFactor s l hl (M₀ * titsWeyl F m (Equiv.swap k₀ k')) =
          bruhatLeftWeylFactor s l hl M₀ *
            bruhatRightWeylFactor s k hk (titsWeyl F m (Equiv.swap l₀ l') * M₀) := by
      intro w_L x_L hpres_wL hw_WL hd_WL hf_L₀ h_eval
      let v_L := pairUnits l₀ l' x_L x_L⁻¹
      rw [hf_L₀, bruhatRightWeylFactor_eq s k hk _ k₀ k' hk₀ hk']
      simp only [hw_WL, hd_WL]
      rcases lt_or_gt_of_ne (w.injective.ne hkk'.ne) with hlt_k | hgt_k
      · have hlt_wL : w_L k₀ < w_L k' := hpres_wL.mpr hlt_k
        obtain ⟨hw_mk, hd_mk⟩ := hR1 (hw₀ ▸ hlt_k)
        rw [hd₀] at hd_mk
        have hd_mk1 : (1 : Fin m → Fˣ) ∘ ⇑(Equiv.swap k₀ k') = 1 := by rfl
        rw [(h_eval 1).1 (hw_mk.trans (congrArg (· * _) hw₀)) (hd_mk.trans hd_mk1),
          torusCocycle_one_right hs, mul_one]
        simp only [hlt_wL, ↓reduceIte, Function.comp_apply]
        exact weylTorusCocycle_mul_swap_of_lt s hk_adj hlt_wL v_L
      · have hnot_lt_wL : ¬(w_L k₀ < w_L k') := mt hpres_wL.mp (not_lt_of_gt hgt_k)
        have hgt_wL : w_L k' < w_L k₀ :=
          lt_of_le_of_ne (not_lt.mp hnot_lt_wL) (w_L.injective.ne hkk'.ne).symm
        simp only [hnot_lt_wL, ↓reduceIte]
        split_ifs with hq_WL
        · have hq_z : q₀ = 0 := hWL_q ▸ hq_WL
          obtain ⟨hw_mk, hd_mk⟩ := hR2 (hw₀ ▸ hgt_k) (hq₀.trans hq_z)
          rw [hd₀] at hd_mk
          have hd_mk1 : pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) *
              ((1 : Fin m → Fˣ) ∘ ⇑(Equiv.swap k₀ k')) =
              pairUnits k₀ k' (-1 : Fˣ) ((-1 : Fˣ)⁻¹) := funext fun _ ↦ by simp [pairUnits_def]
          rw [(h_eval _).1 (hw_mk.trans (congrArg (· * _) hw₀)) (hd_mk.trans hd_mk1),
            torusCocycle_pairUnits_right hs hk_adj (-1 : Fˣ),
            show (-1 : Fˣ)⁻¹ = -1 from Units.ext (by simp),
            pairUnits_neg_one k₀ k', torusCocycle_pairUnits_left hs hk_adj (-1 : Fˣ)]
          have hw_step : weylTorusCocycle s m w_L v_L =
              weylTorusCocycle s m (w_L * s_k) v_L * s (v_L (w_L k₀)) (-v_L (w_L k')) := by
            have hlt' : (w_L * s_k) k₀ < (w_L * s_k) k' := by simpa [s_k] using hgt_wL
            have hs1 := weylTorusCocycle_mul_swap_of_lt s hk_adj hlt' v_L
            have hss : w_L * s_k * Equiv.swap k₀ k' = w_L := by simp [s_k]
            rw [hss] at hs1
            simpa [s_k] using hs1
          rw [hw_step]
          simp only [Function.comp_apply, Equiv.Perm.coe_mul]
          have hsk_k' : s_k k' = k₀ := by simp [s_k]
          rw [hsk_k', Equiv.swap_apply_left k₀ k']
          set a := v_L (w_L k₀)
          set b := v_L (w_L k')
          have hsym_id : s a (-b) * s b (-a) * s (-1) b = s a (-1) := by
            rw [show (-a : Fˣ) = (-1 : Fˣ) * a from Units.ext (by simp),
              show (-b : Fˣ) = (-1 : Fˣ) * b from Units.ext (by simp),
              hs.map_mul_right a (-1) b, hs.map_mul_right b (-1) a, hs.symm a b, hs.symm b (-1)]
            calc
              s a (-1) * s a b * (s b (-1) * (s a b)⁻¹) * (s b (-1))⁻¹
                = s a (-1) * (s a b * (s a b)⁻¹) * (s b (-1) * (s b (-1))⁻¹) := by
                    simp only [mul_assoc, mul_left_comm]
              _ = s a (-1) := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
          rw [mul_assoc (weylTorusCocycle s m (w_L * s_k) v_L), ← mul_assoc (s a (-b)), hsym_id]
        · have hq_nz : q₀ ≠ 0 := hWL_q ▸ hq_WL
          have huq_eq : Units.mk0 _ hq_WL = Units.mk0 q₀ hq_nz := Units.ext hWL_q
          let uq := Units.mk0 q₀ hq_nz
          obtain ⟨hw_mk, hd_mk⟩ := hR3 (hw₀ ▸ hgt_k) q₀ hq₀ hq_nz
          rw [hd₀] at hd_mk
          have hd_mk1 : pairUnits k₀ k' (-(uq * (1 : Fin m → Fˣ) k₀ * ((1 : Fin m → Fˣ) k')⁻¹))
              (-(uq * (1 : Fin m → Fˣ) k₀ * ((1 : Fin m → Fˣ) k')⁻¹)⁻¹) *
              ((1 : Fin m → Fˣ) ∘ ⇑(Equiv.swap k₀ k')) =
              pairUnits k₀ k' (-uq) ((-uq)⁻¹) := by
            ext i
            simp [pairUnits_def]
          rw [(h_eval _).2 (hw_mk.trans hw₀) (hd_mk.trans hd_mk1),
            torusCocycle_pairUnits_right hs hk_adj (-uq), huq_eq]
          set a := v_L (w_L k₀)
          set b := v_L (w_L k')
          let qp_n := uq * a * b⁻¹
          change _ = weylTorusCocycle s m w_L v_L *
            (s b (-a) * torusCocycle s m (pairUnits k₀ k' (-qp_n) (-qp_n⁻¹))
              ((v_L ∘ ⇑w_L) ∘ ⇑(Equiv.swap k₀ k')))
          rw [pairUnits_neg_inv k₀ k' qp_n, torusCocycle_pairUnits_left hs hk_adj (-qp_n)]
          simp only [Function.comp_apply, Equiv.swap_apply_left]
          congr 1
          have hqp_split : (-qp_n : Fˣ) = (-uq) * a * b⁻¹ := Units.ext (by simp [qp_n])
          rw [hqp_split, hs.map_mul_left, hs.map_mul_left, hs.map_inv_left,
            hs.map_self_eq_neg_one b]
          have hab_id : s b (-a) * s a b * (s b (-1))⁻¹ = 1 := by
            have hna : (-a : Fˣ) = (-1 : Fˣ) * a := Units.ext (by simp)
            have hb_inv : (s b (-1))⁻¹ = s b (-1) := inv_eq_of_mul_eq_one_right
              (by simpa [sq] using hs.map_neg_one_right_sq b)
            rw [hna, hs.map_mul_right, hs.symm a b, hb_inv]
            calc
              s b (-1) * (s a b)⁻¹ * s a b * s b (-1)
                = ((s a b)⁻¹ * s a b) * (s b (-1) * s b (-1)) := by
                    simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = 1 := by
                  rw [inv_mul_cancel, one_mul]
                  simpa [sq] using hs.map_neg_one_right_sq b
          have huq_sym : s (-uq) b = s b ((-uq)⁻¹) := by
            conv_lhs => rw [show -uq = ((-uq)⁻¹)⁻¹ from (inv_inv (-uq)).symm]
            rw [hs.map_inv_left, hs.symm b ((-uq)⁻¹), inv_inv]
          calc
            s b ((-uq)⁻¹) = s (-uq) b * 1 := by rw [huq_sym, mul_one]
            _ = s (-uq) b * (s b (-a) * s a b * (s b (-1))⁻¹) := by rw [← hab_id]
            _ = s b (-a) * (s (-uq) b * s a b * (s b (-1))⁻¹) := by
                simp only [mul_assoc, mul_left_comm, mul_comm]
    obtain ⟨_, hL2, hL3⟩ := bruhatCoords_mul_leftWeyl_eq l hl M₀ l₀ l' hl₀ hl'
    by_cases hr_z : r = 0
    · have hm1_inv : (-1 : Fˣ)⁻¹ = -1 := Units.ext (by simp)
      obtain ⟨hw_WL, hd_WL⟩ := hL2 (hr₀.trans hr_z) (hw₀ ▸ hgt_l)
      rw [hd₀, mul_one, ← hm1_inv] at hd_WL
      have hw_WL' : bruhatPerm (titsWeyl F m (Equiv.swap l₀ l') * M₀) = s_l * w :=
        hw_WL.trans (congrArg _ hw₀)
      have hd_WL' : bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M₀) =
          pairUnits l₀ l' (-1 : Fˣ) ((-1 : Fˣ)⁻¹) ∘ ⇑(s_l * w) := by
        rw [hw₀] at hd_WL
        exact hd_WL
      refine hcomm_core (s_l * w) (-1) hpres_l hw_WL' hd_WL' ?_ fun d_R ↦ ⟨fun h1 h2 ↦ ?_,
        fun h1 h2 ↦ ?_⟩
      · rw [bruhatLeftWeylFactor_eq s l hl M₀ l₀ l' hl₀ hl']
        simp [hw₀, hd₀, hr₀, hr_z, hlt_l, hm1_inv, torusCocycle_one_right hs, s_l]
      · rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
        have hnot_lt_k : ¬((w * s_k).symm l₀ < (w * s_k).symm l') := mt hpres_k.mp hlt_l
        simp [h1, h2, hMWk_r, hr_z, hnot_lt_k, hm1_inv, mul_assoc, s_l]
      · rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
        simp [h1, h2, hMWk_r, hr_z, hlt_l, hm1_inv, s_l]
    · let ur := Units.mk0 r hr_z
      obtain ⟨hw_WL, hd_WL⟩ := hL3 r hr₀ hr_z
      have hw_WL' : bruhatPerm (titsWeyl F m (Equiv.swap l₀ l') * M₀) = w := hw_WL.trans hw₀
      have hinv_ur : (-ur⁻¹)⁻¹ = -ur := Units.ext (by simp)
      have hd_WL' : bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M₀) =
          pairUnits l₀ l' (-ur⁻¹) ((-ur⁻¹)⁻¹) ∘ ⇑w := by
        rw [hw₀, hd₀, mul_one] at hd_WL
        change bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M₀) =
          pairUnits l₀ l' (-ur⁻¹) (-ur) ∘ ⇑w at hd_WL
        rwa [← hinv_ur] at hd_WL
      have hz₀ : ((bruhatLeftUnip M₀ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' ≠ 0 :=
        hr₀ ▸ hr_z
      have hu₀ : ∀ h, Units.mk0 (((bruhatLeftUnip M₀ : GL (Fin m) F) :
          Matrix (Fin m) (Fin m) F) l₀ l') h = ur := fun _ ↦ Units.ext hr₀
      have hz_mk : ((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) : GL (Fin m) F) :
          Matrix (Fin m) (Fin m) F) l₀ l' ≠ 0 := hMWk_r ▸ hr_z
      have hu_mk : ∀ h, Units.mk0 (((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
          GL (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l') h = ur := fun _ ↦ Units.ext hMWk_r
      refine hcomm_core w (-ur⁻¹) Iff.rfl hw_WL' hd_WL' ?_ fun d_R ↦ ⟨fun h1 h2 ↦ ?_,
        fun h1 h2 ↦ ?_⟩
      · rw [bruhatLeftWeylFactor_eq s l hl M₀ l₀ l' hl₀ hl']
        simp only [hz₀, ↓reduceDIte, hu₀, hw₀, hd₀, torusCocycle_one_right hs, mul_one, hinv_ur]
      · rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
        simp only [hz_mk, ↓reduceDIte, hu_mk, h1, h2, hinv_ur]
      · rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
        simp only [hz_mk, ↓reduceDIte, hu_mk, h1, h2, hinv_ur]

private lemma bruhatLeftWeyl_comm_rightWeyl_opp {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (l k : ℕ) (hl : l + 1 < m) (hk : k + 1 < m)
    (l₀ l' k₀ k' : Fin m) (hl₀ : l₀ = ⟨l, by omega⟩) (hl' : l' = ⟨l + 1, hl⟩)
    (hk₀ : k₀ = ⟨k, by omega⟩) (hk' : k' = ⟨k + 1, hk⟩)
    (hll' : l₀ < l') (hkk' : k₀ < k')
    (w : Equiv.Perm (Fin m)) (r q₀ : F) (hwk' : w k' = l₀) (hwk₀ : w k₀ = l')
    (M₀ : Matrix.GeneralLinearGroup (Fin m) F)
    (hM₀ : M₀ = TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w *
      TauCeti.transvectionUnit hkk'.ne q₀) :
    bruhatLeftWeylFactor s l hl (M₀ * titsWeyl F m (Equiv.swap k₀ k')) =
      bruhatLeftWeylFactor s l hl M₀ *
        bruhatRightWeylFactor s k hk (titsWeyl F m (Equiv.swap l₀ l') * M₀) := by
  classical
  have hl_adj : l₀.val + 1 = l'.val := by simp [hl₀, hl']
  have hk_adj : k₀.val + 1 = k'.val := by simp [hk₀, hk']
  let s_l := Equiv.swap l₀ l'
  let s_k := Equiv.swap k₀ k'
  let w' := s_l * w
  have hw'_k₀ : w' k₀ = l₀ := by simp [w', s_l, hwk₀]
  have hw'_k' : w' k' = l' := by simp [w', s_l, hwk']
  have hw_sk : w * s_k = w' := by
    ext x
    by_cases hxk₀ : x = k₀
    · rw [hxk₀]
      simp [w', s_l, s_k, hwk₀, hwk']
    · by_cases hxk' : x = k'
      · rw [hxk']
        simp [w', s_l, s_k, hwk₀, hwk']
      · have hwx₀ : w x ≠ l₀ := fun h ↦ hxk' (w.injective (h.trans hwk'.symm))
        have hwx' : w x ≠ l' := fun h ↦ hxk₀ (w.injective (h.trans hwk₀.symm))
        simp [w', s_l, s_k, Equiv.swap_apply_of_ne_of_ne hxk₀ hxk',
          Equiv.swap_apply_of_ne_of_ne hwx₀ hwx']
  have hw_eq_l : w = s_l * w' := by simp [w', s_l]
  have hw_eq_r : w = w' * s_k := by rw [← hw_sk, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hw'_symm_lt : w'.symm l₀ < w'.symm l' := by
    rw [← hw'_k₀, ← hw'_k', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hkk'
  have hsymm_gt : w.symm l' < w.symm l₀ := by
    rw [← hwk₀, ← hwk', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hkk'
  have hgt_k : w k' < w k₀ := by
    rw [hwk', hwk₀]
    exact hll'
  have hsign_w' : titsSign F m w' k₀ = titsSign F m w' k' :=
    titsSign_eq_of_apply_adj F hk_adj hl_adj hw'_k₀ hw'_k'
  have hw'_conj_low : ∀ x : F,
      titsWeyl F m w' * TauCeti.transvectionUnit hkk'.ne.symm x =
        TauCeti.transvectionUnit hll'.ne.symm x * titsWeyl F m w' := by
    intro x
    have hc := titsWeyl_conj_transvectionUnit F w' hkk'.ne.symm x
    have hparam : (titsSign F m w' k' : F) * x * (((titsSign F m w' k₀)⁻¹ : Fˣ) : F) = x := by
      rw [hsign_w', mul_comm (titsSign F m w' k' : F) x, mul_assoc, Units.mul_inv, mul_one]
    have htr : TauCeti.transvectionUnit (w'.injective.ne hkk'.ne.symm)
        ((titsSign F m w' k' : F) * x * (((titsSign F m w' k₀)⁻¹ : Fˣ) : F)) =
        TauCeti.transvectionUnit hll'.ne.symm x := by
      rw [hparam]
      apply Units.ext
      simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hw'_k₀, hw'_k']
    rw [htr] at hc
    rw [← hc]
    group
  have hw_move_left : ∀ x : F,
      titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne.symm x =
        TauCeti.transvectionUnit hll'.ne (-x) * titsWeyl F m w := by
    intro x
    have hWl_eq : titsWeyl F m w = titsWeyl F m s_l * titsWeyl F m w' := by
      rw [hw_eq_l]
      exact (titsWeyl_swap_mul_of_lt F hl_adj hw'_symm_lt).symm
    have hWl_conj : titsWeyl F m s_l * TauCeti.transvectionUnit hll'.ne.symm x *
        (titsWeyl F m s_l)⁻¹ = TauCeti.transvectionUnit hll'.ne (-x) := by
      rw [titsWeyl_swap_eq_transvectionWeylElement F hl_adj, TauCeti.transvectionWeylElement_inv,
        TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_symm]
    calc
      titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne.symm x
        = titsWeyl F m s_l * (titsWeyl F m w' * TauCeti.transvectionUnit hkk'.ne.symm x) := by
            rw [hWl_eq, mul_assoc]
      _ = (titsWeyl F m s_l * TauCeti.transvectionUnit hll'.ne.symm x *
            (titsWeyl F m s_l)⁻¹) * (titsWeyl F m s_l * titsWeyl F m w') := by
            rw [hw'_conj_low]
            group
      _ = TauCeti.transvectionUnit hll'.ne (-x) * titsWeyl F m w := by rw [hWl_conj, ← hWl_eq]
  have hw_move_right : ∀ x : F,
      TauCeti.transvectionUnit hll'.ne.symm x * titsWeyl F m w =
        titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne (-x) := by
    intro x
    have hWk_eq : titsWeyl F m w = titsWeyl F m w' * titsWeyl F m s_k := by
      have hw'_lt : w' k₀ < w' k' := by
        rw [hw'_k₀, hw'_k']
        exact hll'
      rw [hw_eq_r]
      exact (titsWeyl_mul_swap_of_lt F hk_adj hw'_lt).symm
    have hWk_conj : (titsWeyl F m s_k)⁻¹ * TauCeti.transvectionUnit hkk'.ne.symm x *
        titsWeyl F m s_k = TauCeti.transvectionUnit hkk'.ne (-x) := by
      rw [titsWeyl_swap_eq_transvectionWeylElement F hk_adj, TauCeti.transvectionWeylElement_inv,
        ← TauCeti.transvectionWeylElement_inv hkk'.ne.symm,
        TauCeti.transvectionWeylElement_inv,
        TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_self]
    calc
      TauCeti.transvectionUnit hll'.ne.symm x * titsWeyl F m w
        = (TauCeti.transvectionUnit hll'.ne.symm x * titsWeyl F m w') * titsWeyl F m s_k := by
            rw [hWk_eq, mul_assoc]
      _ = (titsWeyl F m w' * titsWeyl F m s_k) *
            ((titsWeyl F m s_k)⁻¹ * TauCeti.transvectionUnit hkk'.ne.symm x *
              titsWeyl F m s_k) := by
            rw [← hw'_conj_low x]
            group
      _ = titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne (-x) := by rw [hWk_conj, ← hWk_eq]
  have hcomp_w : ∀ a b : Fˣ, pairUnits l₀ l' a b ∘ ⇑w = pairUnits k₀ k' b a := fun a b ↦ by
    ext i
    by_cases hi0 : i = k₀
    · simp [hi0, pairUnits_def, hwk₀, hll'.ne.symm]
    · by_cases hi1 : i = k'
      · simp [hi1, pairUnits_def, hwk', hkk'.ne.symm]
      · have hwi₀ : w i ≠ l₀ := fun h ↦ hi1 (w.injective (h.trans hwk'.symm))
        have hwi' : w i ≠ l' := fun h ↦ hi0 (w.injective (h.trans hwk₀.symm))
        simp [pairUnits_def, hi0, hi1, hwi₀, hwi']
  have hcomp_w' : ∀ a b : Fˣ, pairUnits l₀ l' a b ∘ ⇑w' = pairUnits k₀ k' a b := fun a b ↦ by
    ext i
    by_cases hi0 : i = k₀
    · simp [hi0, pairUnits_def, hw'_k₀]
    · by_cases hi1 : i = k'
      · simp [hi1, pairUnits_def, hw'_k', hll'.ne.symm, hkk'.ne.symm]
      · have hwi₀ : w' i ≠ l₀ := fun h ↦ hi0 (w'.injective (h.trans hw'_k₀.symm))
        have hwi' : w' i ≠ l' := fun h ↦ hi1 (w'.injective (h.trans hw'_k'.symm))
        simp [pairUnits_def, hi0, hi1, hwi₀, hwi']
  have hweyl_w_one : ∀ u₀ : Fˣ,
      weylTorusCocycle s m w (pairUnits l₀ l' u₀ u₀⁻¹) = 1 := fun u₀ ↦ by
    rw [hw_eq_l, weylTorusCocycle_swap_mul_of_lt s hl_adj hw'_symm_lt,
      pairUnits_comp_swap hll'.ne,
      weylTorusCocycle_pairUnits_eq_one hs hk_adj hl_adj hw'_k₀ hw'_k' (inv_mul_cancel u₀), mul_one]
    simp only [pairUnits_def, hll'.ne.symm, ↓reduceIte]
    exact (steinberg_neg_inv hs u₀).2.2.2
  obtain ⟨hw₀, hd₀, hr₀, hq₀⟩ := bruhatCoords_model M₀ w hll' hkk' r q₀
    (fun h ↦ False.elim (lt_asymm hsymm_gt h)) hM₀
  have hfL₀ : bruhatLeftWeylFactor s l hl M₀ = 1 := by
    rw [bruhatLeftWeylFactor_eq s l hl M₀ l₀ l' hl₀ hl']
    simp only [hw₀, hd₀, torusCocycle_one_right hs, mul_one]
    split_ifs with hr_z hlt_bad
    · exact False.elim (lt_asymm hsymm_gt hlt_bad)
    · exact weylTorusCocycle_pairUnits_eq_one hs hk_adj hl_adj hw'_k₀ hw'_k' (Units.ext (by simp))
    · rw [pairUnits_neg_inv_left l₀ l' (Units.mk0 _ hr_z)]
      exact hweyl_w_one (-(Units.mk0 _ hr_z)⁻¹)
  rw [hfL₀, one_mul]
  by_cases hr_z : r = 0
  · obtain ⟨_, hL2, _⟩ := bruhatCoords_mul_leftWeyl_eq l hl M₀ l₀ l' hl₀ hl'
    obtain ⟨hw_WL, hd_WL⟩ := hL2 (hr₀.trans hr_z) (hw₀ ▸ hsymm_gt)
    have hw_WL' : bruhatPerm (titsWeyl F m (Equiv.swap l₀ l') * M₀) = Equiv.swap l₀ l' * w :=
      hw_WL.trans (congrArg _ hw₀)
    have hd_WL' : bruhatDiag (titsWeyl F m (Equiv.swap l₀ l') * M₀) =
        pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) := by
      rw [hw₀, hd₀, mul_one] at hd_WL
      exact hd_WL.trans (hcomp_w' (-1) (-1))
    have hfR_WL : bruhatRightWeylFactor s k hk (titsWeyl F m (Equiv.swap l₀ l') * M₀) = 1 := by
      rw [bruhatRightWeylFactor_eq s k hk _ k₀ k' hk₀ hk']
      have hlt_w' : Equiv.swap l₀ l' (w k₀) < Equiv.swap l₀ l' (w k') := by
        change w' k₀ < w' k'
        rw [hw'_k₀, hw'_k']
        exact hll'
      simp [hw_WL', hd_WL', hlt_w', pairUnits_def, hkk'.ne.symm, hs.map_one_right]
    rw [hfR_WL]
    by_cases hq_z : q₀ = 0
    · obtain ⟨_, hR2, _⟩ := bruhatCoords_mul_rightWeyl_eq k hk M₀ k₀ k' hk₀ hk'
      obtain ⟨hw_mk, _⟩ := hR2 (hw₀ ▸ hgt_k) (hq₀.trans hq_z)
      have hw_mk' : bruhatPerm (M₀ * titsWeyl F m (Equiv.swap k₀ k')) = w' :=
        (hw_mk.trans (congrArg (· * _) hw₀)).trans hw_sk
      have hMWk_r0 : ((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
          Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = 0 := by
        have hM_eq : M₀ * titsWeyl F m (Equiv.swap k₀ k') =
            (1 : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w' *
              TauCeti.diagGL (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) *
              (1 : Matrix.GeneralLinearGroup (Fin m) F) := by
          rw [hM₀]
          rw [hr_z, hq_z, TauCeti.transvectionUnit_zero, TauCeti.transvectionUnit_zero, one_mul,
            mul_one, one_mul, mul_one, ← hw_sk]
          exact titsWeyl_mul_swap_of_gt F hk_adj hgt_k
        obtain ⟨_, _, hj_mk, _⟩ := bruhatCoords_eq_of_eq
          (M := M₀ * titsWeyl F m (Equiv.swap k₀ k')) (w := w')
          (d := pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) (j := 1) (u := 1) hM_eq
        rw [hj_mk, Subgroup.coe_one, Units.val_one, Matrix.one_apply_ne hll'.ne]
      rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
      simp [hw_mk', hMWk_r0, hw'_symm_lt]
    · let uq := Units.mk0 q₀ hq_z
      have hM_eq : M₀ * titsWeyl F m (Equiv.swap k₀ k') =
          TauCeti.transvectionUnit hll'.ne (-q₀⁻¹) * titsWeyl F m w *
            TauCeti.diagGL (pairUnits k₀ k' (-uq) (-uq⁻¹)) *
            TauCeti.transvectionUnit hkk'.ne (-q₀⁻¹) := by
        rw [hM₀]
        dsimp only [uq]
        rw [hr_z, TauCeti.transvectionUnit_zero, one_mul, mul_assoc,
          transvectionUnit_mul_titsWeyl_swap_eq hk_adj hq_z,
          ← mul_assoc (titsWeyl F m w), ← mul_assoc (titsWeyl F m w), hw_move_left (q₀⁻¹)]
      let j_m : TauCeti.unitriangularInversionGroup F w :=
        ⟨TauCeti.transvectionUnit hll'.ne (-q₀⁻¹),
          transvectionUnit_mem_inversion_of_zero_or_gt w hll' (-q₀⁻¹)
            (fun h ↦ False.elim (lt_asymm hsymm_gt h))⟩
      obtain ⟨hw_mk, hd_mk, hj_mk, _⟩ := bruhatCoords_eq_of_eq
        (M := M₀ * titsWeyl F m (Equiv.swap k₀ k'))
        (w := w) (d := pairUnits k₀ k' (-uq) (-uq⁻¹)) (j := j_m)
        (u := ⟨TauCeti.transvectionUnit hkk'.ne (-q₀⁻¹),
          transvectionUnit_mem_upperUnitriangular hkk' (-q₀⁻¹)⟩) hM_eq
      have hr_mk : ((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
          Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = -q₀⁻¹ := by
        rw [hj_mk]
        simp [j_m, TauCeti.coe_transvectionUnit_eq_one_add_single, hll'.ne]
      have hnq_ne : -q₀⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq_z)
      have hz_mk : ((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) : GL (Fin m) F) :
          Matrix (Fin m) (Fin m) F) l₀ l' ≠ 0 := hr_mk ▸ hnq_ne
      have hu_mk : ∀ h, Units.mk0 (((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
          GL (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l') h = -uq⁻¹ := fun _ ↦
        Units.ext (by simp only [Units.val_mk0, Units.val_neg, Units.val_inv_eq_inv_val, hr_mk, uq])
      have hp1 : pairUnits l₀ l' (-(-uq⁻¹)⁻¹) (-(-uq⁻¹)) = pairUnits l₀ l' uq uq⁻¹ :=
        funext fun _ ↦ by simp [pairUnits_def]
      rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
      simp only [hz_mk, ↓reduceDIte, hu_mk, hw_mk, hd_mk, hp1, hweyl_w_one uq, one_mul, hcomp_w,
        pairUnits_neg_inv k₀ k' uq, torusCocycle_pairUnits_right hs hk_adj (-uq)]
      simp only [pairUnits_def, hkk'.ne.symm, ↓reduceIte]
      rw [show ((-uq)⁻¹ : Fˣ) = -uq⁻¹ from Units.ext (by simp)]
      exact (steinberg_neg_inv hs uq).2.1
  · let ur := Units.mk0 r hr_z
    have hWL_eq : titsWeyl F m (Equiv.swap l₀ l') * M₀ =
        TauCeti.transvectionUnit hll'.ne (-r⁻¹) * titsWeyl F m w *
          TauCeti.diagGL (pairUnits k₀ k' (-ur) (-ur⁻¹)) *
          TauCeti.transvectionUnit hkk'.ne (q₀ - r⁻¹) := by
      have hcell : titsWeyl F m (Equiv.swap l₀ l') * TauCeti.transvectionUnit hll'.ne r =
          TauCeti.transvectionUnit hll'.ne (-r⁻¹) *
            TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur)) *
            TauCeti.transvectionUnit hll'.ne.symm (r⁻¹) :=
        titsWeyl_swap_mul_transvectionUnit_eq hl_adj hr_z
      have hd_m : TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur)) * titsWeyl F m w =
          titsWeyl F m w * TauCeti.diagGL (pairUnits k₀ k' (-ur) (-ur⁻¹)) := by
        have hc := titsWeyl_inv_conj_diagGL F w (pairUnits l₀ l' (-ur⁻¹) (-ur))
        rw [hcomp_w] at hc
        rw [← hc]
        group
      rw [hM₀]
      calc
        titsWeyl F m (Equiv.swap l₀ l') *
            (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w *
              TauCeti.transvectionUnit hkk'.ne q₀)
          = (titsWeyl F m (Equiv.swap l₀ l') * TauCeti.transvectionUnit hll'.ne r) *
              titsWeyl F m w * TauCeti.transvectionUnit hkk'.ne q₀ := by simp only [mul_assoc]
        _ = TauCeti.transvectionUnit hll'.ne (-r⁻¹) *
              TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur)) *
              (TauCeti.transvectionUnit hll'.ne.symm (r⁻¹) * titsWeyl F m w) *
              TauCeti.transvectionUnit hkk'.ne q₀ := by
              rw [hcell]
              simp only [mul_assoc]
        _ = TauCeti.transvectionUnit hll'.ne (-r⁻¹) *
              (TauCeti.diagGL (pairUnits l₀ l' (-ur⁻¹) (-ur)) * titsWeyl F m w) *
              TauCeti.transvectionUnit hkk'.ne (-r⁻¹) *
              TauCeti.transvectionUnit hkk'.ne q₀ := by
              rw [hw_move_right (r⁻¹)]
              simp only [mul_assoc]
        _ = TauCeti.transvectionUnit hll'.ne (-r⁻¹) * titsWeyl F m w *
              TauCeti.diagGL (pairUnits k₀ k' (-ur) (-ur⁻¹)) *
              (TauCeti.transvectionUnit hkk'.ne (-r⁻¹) *
                TauCeti.transvectionUnit hkk'.ne q₀) := by
              rw [hd_m]
              simp only [mul_assoc]
        _ = _ := by rw [← TauCeti.transvectionUnit_add, sub_eq_neg_add]
    let j_wl : TauCeti.unitriangularInversionGroup F w :=
      ⟨TauCeti.transvectionUnit hll'.ne (-r⁻¹),
        transvectionUnit_mem_inversion_of_zero_or_gt w hll' (-r⁻¹)
          (fun h ↦ False.elim (lt_asymm hsymm_gt h))⟩
    obtain ⟨hw_wl, hd_wl, _, hu_wl⟩ := bruhatCoords_eq_of_eq
      (M := titsWeyl F m (Equiv.swap l₀ l') * M₀)
      (w := w) (d := pairUnits k₀ k' (-ur) (-ur⁻¹)) (j := j_wl)
      (u := ⟨TauCeti.transvectionUnit hkk'.ne (q₀ - r⁻¹),
        transvectionUnit_mem_upperUnitriangular hkk' (q₀ - r⁻¹)⟩) hWL_eq
    have hq_wl : ((bruhatRightUnip (titsWeyl F m (Equiv.swap l₀ l') * M₀) :
        Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) k₀ k' = q₀ - r⁻¹ := by
      rw [congrArg Subtype.val hu_wl]
      simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hkk'.ne]
    by_cases hq_z : q₀ = 0
    · have hqr_ne : q₀ - r⁻¹ ≠ 0 := by
        rw [hq_z, zero_sub]
        exact neg_ne_zero.mpr (inv_ne_zero hr_z)
      have hfR_wl : bruhatRightWeylFactor s k hk (titsWeyl F m (Equiv.swap l₀ l') * M₀) = 1 := by
        rw [bruhatRightWeylFactor_eq s k hk _ k₀ k' hk₀ hk']
        simp only [hw_wl, hd_wl, not_lt_of_gt hgt_k, ↓reduceIte]
        split_ifs with hz_bad
        · exact False.elim (hqr_ne (hq_wl ▸ hz_bad))
        · have hu_qr : Units.mk0 _ hz_bad = -ur⁻¹ := Units.ext (by simp [hq_wl, hq_z, ur])
          have hqp_val : (-ur⁻¹) * pairUnits k₀ k' (-ur) (-ur⁻¹) k₀ *
              (pairUnits k₀ k' (-ur) (-ur⁻¹) k')⁻¹ = -ur :=
            Units.ext (by simp [pairUnits_def, hkk'.ne.symm, ur])
          have hp_u : pairUnits k₀ k' (-(-ur)) (-(-ur)⁻¹) = pairUnits k₀ k' ur ur⁻¹ := by
            ext i
            simp [pairUnits_def]
          rw [hu_qr, hqp_val, hp_u, torusCocycle_pairUnits_left hs hk_adj ur,
            pairUnits_comp_swap hkk'.ne]
          simp only [pairUnits_def, hkk'.ne.symm, ↓reduceIte, neg_neg]
          rw [(steinberg_neg_inv hs ur).2.2.1, (steinberg_neg_inv hs ur).2.1, mul_one]
      rw [hfR_wl]
      have hM_eq : M₀ * titsWeyl F m (Equiv.swap k₀ k') =
          (1 : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w' *
            TauCeti.diagGL (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) *
            TauCeti.transvectionUnit hkk'.ne r := by
        have hw'_up : TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w' =
            titsWeyl F m w' * TauCeti.transvectionUnit hkk'.ne r := by
          have hc := titsWeyl_conj_transvectionUnit F w' hkk'.ne r
          have hparam : (titsSign F m w' k₀ : F) * r * (((titsSign F m w' k')⁻¹ : Fˣ) : F) = r := by
            rw [hsign_w', mul_comm (titsSign F m w' k' : F) r, mul_assoc, Units.mul_inv, mul_one]
          have htr : TauCeti.transvectionUnit (w'.injective.ne hkk'.ne)
              ((titsSign F m w' k₀ : F) * r * (((titsSign F m w' k')⁻¹ : Fˣ) : F)) =
              TauCeti.transvectionUnit hll'.ne r := by
            rw [hparam]
            apply Units.ext
            simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hw'_k₀, hw'_k']
          rw [htr] at hc
          rw [← hc]
          group
        have hd_comm : TauCeti.transvectionUnit hkk'.ne r *
            TauCeti.diagGL (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) =
            TauCeti.diagGL (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) *
              TauCeti.transvectionUnit hkk'.ne r := by
          have hc := TauCeti.diagGL_mul_transvectionUnit_mul_inv hkk'.ne
            (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) r
          have hp : (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) k₀ : F) * r *
              (((pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) k')⁻¹ : Fˣ) : F) = r := by
            simp [pairUnits_def, hkk'.ne.symm]
          rw [hp] at hc
          exact (mul_inv_eq_iff_eq_mul.mp hc).symm
        rw [hM₀, hq_z, TauCeti.transvectionUnit_zero, mul_one, one_mul, mul_assoc,
          titsWeyl_mul_swap_of_gt F hk_adj hgt_k]
        change TauCeti.transvectionUnit hll'.ne r *
          (titsWeyl F m (w * s_k) * TauCeti.diagGL (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ))) = _
        rw [hw_sk, ← mul_assoc (TauCeti.transvectionUnit hll'.ne r), hw'_up, mul_assoc, hd_comm,
          mul_assoc]
      obtain ⟨hw_mk, _, hj_mk, _⟩ := bruhatCoords_eq_of_eq
        (M := M₀ * titsWeyl F m (Equiv.swap k₀ k')) (w := w')
        (d := pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) (j := 1)
        (u := ⟨TauCeti.transvectionUnit hkk'.ne r,
          transvectionUnit_mem_upperUnitriangular hkk' r⟩) hM_eq
      have hr_mk : ((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
          Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = 0 := by
        rw [hj_mk, Subgroup.coe_one, Units.val_one, Matrix.one_apply_ne hll'.ne]
      rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl']
      simp [hw_mk, hr_mk, hw'_symm_lt]
    · let uq := Units.mk0 q₀ hq_z
      have hMWk_eq : M₀ * titsWeyl F m (Equiv.swap k₀ k') =
          TauCeti.transvectionUnit hll'.ne (r - q₀⁻¹) * titsWeyl F m w *
            TauCeti.diagGL (pairUnits k₀ k' (-uq) (-uq⁻¹)) *
            TauCeti.transvectionUnit hkk'.ne (-q₀⁻¹) := by
        rw [hM₀]
        dsimp only [uq]
        rw [mul_assoc (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w),
          transvectionUnit_mul_titsWeyl_swap_eq hk_adj hq_z,
          ← mul_assoc (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w),
          ← mul_assoc (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w),
          mul_assoc (TauCeti.transvectionUnit hll'.ne r), hw_move_left (q₀⁻¹),
          ← mul_assoc (TauCeti.transvectionUnit hll'.ne r), ← TauCeti.transvectionUnit_add,
          sub_eq_add_neg]
      let j_mk : TauCeti.unitriangularInversionGroup F w :=
        ⟨TauCeti.transvectionUnit hll'.ne (r - q₀⁻¹),
          transvectionUnit_mem_inversion_of_zero_or_gt w hll' (r - q₀⁻¹)
            (fun h ↦ False.elim (lt_asymm hsymm_gt h))⟩
      obtain ⟨hw_mk, hd_mk, hj_mk, _⟩ := bruhatCoords_eq_of_eq
        (M := M₀ * titsWeyl F m (Equiv.swap k₀ k'))
        (w := w) (d := pairUnits k₀ k' (-uq) (-uq⁻¹)) (j := j_mk)
        (u := ⟨TauCeti.transvectionUnit hkk'.ne (-q₀⁻¹),
          transvectionUnit_mem_upperUnitriangular hkk' (-q₀⁻¹)⟩) hMWk_eq
      have hr_mk : ((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
          Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = r - q₀⁻¹ := by
        rw [hj_mk]
        simp [j_mk, TauCeti.coe_transvectionUnit_eq_one_add_single, hll'.ne]
      by_cases hp : r * q₀ - 1 = 0
      · have hrq : r * q₀ = 1 := sub_eq_zero.mp hp
        have huq_eq : uq = ur⁻¹ := Units.ext (eq_inv_of_mul_eq_one_right hrq)
        have hqr0 : q₀ - r⁻¹ = 0 := sub_eq_zero.mpr (eq_inv_of_mul_eq_one_right hrq)
        have hrq0 : r - q₀⁻¹ = 0 := sub_eq_zero.mpr (eq_inv_of_mul_eq_one_left hrq)
        rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl',
          bruhatRightWeylFactor_eq s k hk _ k₀ k' hk₀ hk']
        simp only [hw_mk, hd_mk, hw_wl, hd_wl, not_lt_of_gt hgt_k, ↓reduceIte, ↓reduceDIte, hr_mk,
          hrq0, hq_wl, hqr0, not_lt_of_gt hsymm_gt]
        have hss : Equiv.swap l₀ l' * w = w' := by rfl
        rw [hss, weylTorusCocycle_pairUnits_eq_one hs hk_adj hl_adj hw'_k₀ hw'_k'
          (Units.ext (by simp)), one_mul, hcomp_w', pairUnits_neg_one k₀ k',
          torusCocycle_pairUnits_left hs hk_adj (-1 : Fˣ),
          torusCocycle_pairUnits_left hs hk_adj (-1 : Fˣ), pairUnits_comp_swap hkk'.ne]
        simp only [pairUnits_def, hkk'.ne.symm, ↓reduceIte, neg_neg, huq_eq]
        rw [(steinberg_neg_inv hs ur).2.2.1, one_mul]
      · let up := Units.mk0 (r * q₀ - 1) hp
        have hqr_ne : q₀ - r⁻¹ ≠ 0 := fun h ↦ hp (by
          rw [sub_eq_zero.mp h, mul_inv_cancel₀ hr_z, sub_self])
        have hrq_ne : r - q₀⁻¹ ≠ 0 := fun h ↦ hp (by
          rw [sub_eq_zero.mp h, inv_mul_cancel₀ hq_z, sub_self])
        have hzL : ((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
            Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' ≠ 0 :=
          hr_mk ▸ hrq_ne
        have hzR : ((bruhatRightUnip (titsWeyl F m (Equiv.swap l₀ l') * M₀) :
            Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) k₀ k' ≠ 0 :=
          hq_wl ▸ hqr_ne
        have hu_mk : ∀ h, Units.mk0 (((bruhatLeftUnip (M₀ * titsWeyl F m (Equiv.swap k₀ k')) :
            Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l') h =
            up * uq⁻¹ := fun _ ↦ Units.ext (by
          dsimp only [up, uq]
          simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
          rw [hr_mk]
          field_simp)
        have hu_wl : ∀ h, Units.mk0 (((bruhatRightUnip (titsWeyl F m (Equiv.swap l₀ l') * M₀) :
            Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) k₀ k') h =
            up * ur⁻¹ := fun _ ↦ Units.ext (by
          dsimp only [up, ur]
          simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
          rw [hq_wl]
          field_simp)
        let ur_n := up * uq⁻¹
        have hqp_wl : (up * ur⁻¹) * pairUnits k₀ k' (-ur) (-ur⁻¹) k₀ *
            (pairUnits k₀ k' (-ur) (-ur⁻¹) k')⁻¹ = up * ur := Units.ext (by
          simp only [pairUnits_def, hkk'.ne.symm, ↓reduceIte, inv_neg, inv_inv, Units.val_mul,
            Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mk0, up, ur]
          field_simp)
        rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' hl₀ hl',
          bruhatRightWeylFactor_eq s k hk _ k₀ k' hk₀ hk']
        simp only [hw_mk, hd_mk, hw_wl, hd_wl, not_lt_of_gt hgt_k, ↓reduceIte, hzL, hzR,
          ↓reduceDIte, hu_mk, hu_wl, hqp_wl]
        change weylTorusCocycle s m w (pairUnits l₀ l' (-ur_n⁻¹) (-ur_n)) *
            torusCocycle s m (pairUnits l₀ l' (-ur_n⁻¹) (-ur_n) ∘ ⇑w)
              (pairUnits k₀ k' (-uq) (-uq⁻¹)) =
          s (pairUnits k₀ k' (-ur) (-ur⁻¹) k') (-pairUnits k₀ k' (-ur) (-ur⁻¹) k₀) *
            torusCocycle s m (pairUnits k₀ k' (-(up * ur)) (-(up * ur)⁻¹))
              (pairUnits k₀ k' (-ur) (-ur⁻¹) ∘ ⇑(Equiv.swap k₀ k'))
        rw [pairUnits_neg_inv_left l₀ l' ur_n, hweyl_w_one (-ur_n⁻¹), one_mul, hcomp_w,
          pairUnits_neg_inv k₀ k' uq, torusCocycle_pairUnits_right hs hk_adj (-uq),
          pairUnits_neg_inv k₀ k' (up * ur), pairUnits_comp_swap hkk'.ne,
          torusCocycle_pairUnits_left hs hk_adj (-(up * ur))]
        simp only [pairUnits_def, hkk'.ne.symm, ↓reduceIte, neg_neg]
        rw [(steinberg_neg_inv hs ur).2.2.1, one_mul]
        have hst := hs.of_add_eq_one (a := ur * uq) (b := -up) (by simp [ur, uq, up])
        rw [hs.map_mul_left] at hst
        have hside1 : s (-(up * ur)) (-ur⁻¹) = s (-up) (-1) * s ur (-up) := by
          rw [show (-(up * ur) : Fˣ) = (-up) * ur from Units.ext (by simp), hs.map_mul_left,
            (steinberg_neg_inv hs ur).2.1, mul_one,
            show (-ur⁻¹ : Fˣ) = (-1 : Fˣ) * ur⁻¹ from Units.ext (by simp), hs.map_mul_right,
            hs.map_inv_right, hs.symm ur (-up), inv_inv]
        have hside2 : s (-ur_n⁻¹) ((-uq)⁻¹) = s (-up) (-1) * (s uq (-up))⁻¹ := by
          have h2t : (s (-up) (-1))⁻¹ = s (-up) (-1) := inv_eq_of_mul_eq_one_right
            (by simpa [sq] using hs.map_neg_one_right_sq (-up))
          have hur_eq : (-ur_n⁻¹ : Fˣ) = uq * (-up)⁻¹ := Units.ext (by
            simp only [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mul, ur_n]
            field_simp)
          rw [hur_eq, hs.map_mul_left, show ((-uq)⁻¹ : Fˣ) = -uq⁻¹ from Units.ext (by simp),
            (steinberg_neg_inv hs uq).2.1, one_mul, hs.map_inv_left,
            show (-uq⁻¹ : Fˣ) = (-1 : Fˣ) * uq⁻¹ from Units.ext (by simp), hs.map_mul_right,
            hs.map_inv_right, mul_inv, inv_inv, h2t, hs.symm uq (-up)]
        rw [hside1, hside2, eq_inv_of_mul_eq_one_left hst]

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private lemma commute_apply_of_conj_left {α : Type*} {L R A_op B_op : Equiv.Perm α} {p : α}
    (hLA : L * A_op = B_op * L) (hRA : Commute R A_op) (hRB : Commute R B_op)
    (hp : L (R p) = R (L p)) :
    L (R (A_op p)) = R (L (A_op p)) := by
  have hLA' : L * (A_op * R) = B_op * (L * R) := by rw [← mul_assoc, hLA, mul_assoc]
  have h1 : L (A_op (R p)) = B_op (L (R p)) := Equiv.Perm.ext_iff.mp hLA' p
  have h2 : R (A_op p) = A_op (R p) := Equiv.Perm.ext_iff.mp hRA.eq p
  have h3 : B_op (R (L p)) = R (B_op (L p)) := Equiv.Perm.ext_iff.mp hRB.symm.eq (L p)
  have h4 : B_op (L p) = L (A_op p) := Equiv.Perm.ext_iff.mp hLA.symm p
  rw [h2, h1, hp, h3, h4]

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private lemma commute_apply_of_conj_right {α : Type*} {L R A_op B_op : Equiv.Perm α} {p : α}
    (hRA : R * A_op = B_op * R) (hLA : Commute L A_op) (hLB : Commute L B_op)
    (hp : L (R p) = R (L p)) :
    L (R (A_op p)) = R (L (A_op p)) :=
  (commute_apply_of_conj_left hRA hLA hLB hp.symm).symm

/-- **Left–Right Weyl Commutativity**: for every Steinberg symbol `s` and all adjacent indices
`l + 1 < m` and `k + 1 < m`, `bruhatLeftWeyl s l hl` and `bruhatRightWeyl s k hk` commute. -/
theorem bruhatLeftWeyl_comm_rightWeyl {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (l k : ℕ) (hl : l + 1 < m) (hk : k + 1 < m) :
    Commute (bruhatLeftWeyl s l hl) (bruhatRightWeyl s k hk) := by
  ext ⟨M, z⟩ : 1
  change bruhatLeftWeyl s l hl (bruhatRightWeyl s k hk (M, z)) =
    bruhatRightWeyl s k hk (bruhatLeftWeyl s l hl (M, z))
  let l₀ : Fin m := ⟨l, by omega⟩
  let l' : Fin m := ⟨l + 1, hl⟩
  let k₀ : Fin m := ⟨k, by omega⟩
  let k' : Fin m := ⟨k + 1, hk⟩
  have hll' : l₀ < l' := Fin.lt_def.mpr (Nat.lt_succ_self l)
  have hkk' : k₀ < k' := Fin.lt_def.mpr (Nat.lt_succ_self k)
  let w := bruhatPerm M
  let d := bruhatDiag M
  let r : F := ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
    Matrix (Fin m) (Fin m) F) l₀ l'
  let q : F := ((bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
    Matrix (Fin m) (Fin m) F) k₀ k'
  let q₀ : F := (d k₀ : F) * q * (((d k')⁻¹ : Fˣ) : F)
  have hr0 : w.symm l₀ < w.symm l' → r = 0 := fun hlt ↦
    (TauCeti.mem_unitriangularInversionGroup_iff.mp (bruhatLeftUnip M).2).2 l₀ l' hll' hlt
  let M₀ := TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w *
    TauCeti.transvectionUnit hkk'.ne q₀
  obtain ⟨_, hd₀, _, _⟩ := bruhatCoords_model M₀ w hll' hkk' r q₀ hr0 rfl
  have hcomm_M₀ : bruhatLeftWeyl s l hl (bruhatRightWeyl s k hk (M₀, (1 : A))) =
      bruhatRightWeyl s k hk (bruhatLeftWeyl s l hl (M₀, (1 : A))) := by
    simp only [bruhatLeftWeyl_apply, bruhatRightWeyl_apply,
      bruhatRightWeylFactor_of_diag_one hs k hk hd₀, one_mul, Prod.mk.injEq]
    refine ⟨(mul_assoc _ _ _).symm, ?_⟩
    by_cases hsame : w k₀ = l₀ ∧ w k' = l'
    · have hr_z : r = 0 := hr0 (by
        rw [← hsame.1, ← hsame.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hkk')
      have hM₀_z : M₀ = TauCeti.transvectionUnit hll'.ne 0 * titsWeyl F m w *
          TauCeti.transvectionUnit hkk'.ne q₀ := by
        dsimp only [M₀]
        rw [hr_z]
      exact bruhatLeftWeyl_comm_rightWeyl_same hs l k hl hk l₀ l' k₀ k' rfl rfl rfl rfl hll' hkk'
        w q₀ hsame.1 hsame.2 M₀ hM₀_z
    · by_cases hopp : w k' = l₀ ∧ w k₀ = l'
      · exact bruhatLeftWeyl_comm_rightWeyl_opp hs l k hl hk l₀ l' k₀ k' rfl rfl rfl rfl hll' hkk'
          w r q₀ hopp.1 hopp.2 M₀ rfl
      · exact bruhatLeftWeyl_comm_rightWeyl_disjoint hs l k hl hk l₀ l' k₀ k' rfl rfl rfl rfl
          hll' hkk' w r q₀ hr0 hsame hopp M₀ rfl
  let j₀_g : GL (Fin m) F :=
    (bruhatLeftUnip M : GL (Fin m) F) * TauCeti.transvectionUnit hll'.ne (-r)
  have hj₀_mem : j₀_g ∈ TauCeti.upperUnitriangularGroup (Fin m) F :=
    mul_mem (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w (bruhatLeftUnip M).2)
      (transvectionUnit_mem_upperUnitriangular hll' (-r))
  have hj₀_zero : (j₀_g : Matrix (Fin m) (Fin m) F) l₀ l' = 0 := by
    dsimp only [j₀_g]
    rw [upper_mul_adj_entry rfl _ _
      (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w (bruhatLeftUnip M).2)
      (transvectionUnit_mem_upperUnitriangular hll' (-r))]
    change r + (TauCeti.transvectionUnit hll'.ne (-r) : Matrix (Fin m) (Fin m) F) l₀ l' = 0
    simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hll'.ne]
  let h₂_g : GL (Fin m) F :=
    TauCeti.transvectionUnit hkk'.ne (-q) * (bruhatRightUnip M : GL (Fin m) F)
  have hh₂_mem : h₂_g ∈ TauCeti.upperUnitriangularGroup (Fin m) F :=
    mul_mem (transvectionUnit_mem_upperUnitriangular hkk' (-q)) (bruhatRightUnip M).2
  have hh₂_zero : (h₂_g : Matrix (Fin m) (Fin m) F) k₀ k' = 0 := by
    dsimp only [h₂_g]
    rw [upper_mul_adj_entry rfl _ _
      (transvectionUnit_mem_upperUnitriangular hkk' (-q)) (bruhatRightUnip M).2]
    change (TauCeti.transvectionUnit hkk'.ne (-q) : Matrix (Fin m) (Fin m) F) k₀ k' + q = 0
    simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hkk'.ne]
  let p₁ := bruhatRightDiag s d (M₀, (1 : A))
  let p₂ := bruhatRightUpper ⟨h₂_g, hh₂_mem⟩ p₁
  let p₃ := bruhatLeftUpper ⟨j₀_g, hj₀_mem⟩ p₂
  have hp_eq : bruhatRightCentral z p₃ = (M, z) := by
    dsimp [p₃, p₂, p₁, M₀]
    rw [hd₀, torusCocycle_one_left hs, mul_one, one_mul]
    refine Prod.ext ?_ rfl
    have hj_eq : j₀_g * TauCeti.transvectionUnit hll'.ne r = bruhatLeftUnip M := by
      dsimp [j₀_g]
      rw [mul_assoc, ← TauCeti.transvectionUnit_add, neg_add_cancel,
        TauCeti.transvectionUnit_zero, mul_one]
    have hu_eq : TauCeti.transvectionUnit hkk'.ne q * h₂_g = bruhatRightUnip M := by
      dsimp [h₂_g]
      rw [← mul_assoc, ← TauCeti.transvectionUnit_add, add_neg_cancel,
        TauCeti.transvectionUnit_zero, one_mul]
    have hd_q : TauCeti.transvectionUnit hkk'.ne q₀ * TauCeti.diagGL d =
        TauCeti.diagGL d * TauCeti.transvectionUnit hkk'.ne q := by
      rw [← TauCeti.diagGL_mul_transvectionUnit_mul_inv hkk'.ne d q]
      group
    calc
      j₀_g * (TauCeti.transvectionUnit hll'.ne r * titsWeyl F m w *
          TauCeti.transvectionUnit hkk'.ne q₀ * TauCeti.diagGL d * h₂_g)
        = (j₀_g * TauCeti.transvectionUnit hll'.ne r) * titsWeyl F m w *
            (TauCeti.transvectionUnit hkk'.ne q₀ * TauCeti.diagGL d) * h₂_g := by group
      _ = (bruhatLeftUnip M : GL (Fin m) F) * titsWeyl F m w *
            TauCeti.diagGL d * (TauCeti.transvectionUnit hkk'.ne q * h₂_g) := by
          rw [hj_eq, hd_q]
          group
      _ = M := by
          rw [hu_eq]
          exact (bruhat_spec M).symm
  have hcomm_zL : ∀ c : A, Commute (bruhatLeftWeyl s l hl) (bruhatRightCentral c) := fun c ↦ by
    ext ⟨g, y⟩ : 1
    simp [mul_right_comm]
  have hcomm_zR : ∀ c : A, Commute (bruhatRightWeyl s k hk) (bruhatRightCentral c) := fun c ↦ by
    ext ⟨g, y⟩ : 1
    simp [mul_right_comm]
  have hp₁ := commute_apply_of_conj_right (bruhatRightWeyl_comp_rightDiag hs k hk d)
    (bruhatLeftWeyl_comm_rightDiag hs l hl d)
    ((bruhatLeftWeyl_comm_rightDiag hs l hl _).mul_right (hcomm_zL _)) hcomm_M₀
  have hp₂ := commute_apply_of_conj_right
    (bruhatRightWeyl_comp_rightUpper_of_zero s k hk ⟨h₂_g, hh₂_mem⟩ hh₂_zero)
    (bruhatLeftWeyl_comm_rightUpper s l hl ⟨h₂_g, hh₂_mem⟩)
    (bruhatLeftWeyl_comm_rightUpper s l hl _) hp₁
  have hp₃ := commute_apply_of_conj_left
    (bruhatLeftWeyl_comp_leftUpper_of_zero s l hl ⟨j₀_g, hj₀_mem⟩ hj₀_zero)
    (bruhatLeftUpper_comm_rightWeyl s ⟨j₀_g, hj₀_mem⟩ k hk).symm
    (bruhatLeftUpper_comm_rightWeyl s _ k hk).symm hp₂
  rw [← hp_eq]
  exact commute_apply_of_conj_right (hcomm_zR z).eq (hcomm_zL z) (hcomm_zL z) hp₃

end BruhatWeylCommute

/-! ## Covariant left Bruhat permutations -/

section LeftCovariant

variable {F A : Type*} [Field F] [CommGroup A]

/-- A permutation `π` of `GL (Fin m) F × A` is **left-covariant** over `g ∈ GL (Fin m) F` if its
matrix projection is left multiplication by `g` and `π` commutes with `bruhatRightSubgroup s m`. -/
@[expose]
def IsLeftCovariant (s : Fˣ → Fˣ → A) {m : ℕ}
    (π : Equiv.Perm (GL (Fin m) F × A)) (g : GL (Fin m) F) : Prop :=
  (∀ p, (π p).1 = g * p.1) ∧ ∀ ρ ∈ bruhatRightSubgroup s m, Commute π ρ

namespace IsLeftCovariant

/-- The identity permutation is left-covariant over `1`. -/
theorem one (s : Fˣ → Fˣ → A) {m : ℕ} :
    IsLeftCovariant s (1 : Equiv.Perm (GL (Fin m) F × A)) 1 :=
  ⟨fun p ↦ by simp, fun ρ _ ↦ Commute.one_left ρ⟩

/-- Left-covariant permutations are closed under multiplication. -/
theorem mul {s : Fˣ → Fˣ → A} {m : ℕ} {π₁ π₂ : Equiv.Perm (GL (Fin m) F × A)} {g₁ g₂ : GL (Fin m) F}
    (h₁ : IsLeftCovariant s π₁ g₁) (h₂ : IsLeftCovariant s π₂ g₂) :
    IsLeftCovariant s (π₁ * π₂) (g₁ * g₂) :=
  ⟨fun p ↦ by rw [Equiv.Perm.coe_mul, Function.comp_apply, h₁.1, h₂.1, mul_assoc],
    fun ρ hρ ↦ (h₁.2 ρ hρ).mul_left (h₂.2 ρ hρ)⟩

/-- Left-covariant permutations are closed under inversion. -/
theorem inv {s : Fˣ → Fˣ → A} {m : ℕ} {π : Equiv.Perm (GL (Fin m) F × A)} {g : GL (Fin m) F}
    (h : IsLeftCovariant s π g) : IsLeftCovariant s π⁻¹ g⁻¹ :=
  ⟨fun p ↦ by
    have hq := h.1 (π⁻¹ p)
    have happ : π (π⁻¹ p) = p := by
      change (π * π⁻¹) p = p
      simp
    rw [happ] at hq
    exact eq_inv_mul_of_mul_eq hq.symm,
    fun ρ hρ ↦ (h.2 ρ hρ).inv_left⟩

/-- **Basepoint Extensionality**: two left-covariant permutations agree everywhere if they agree
at `(1, 1)`. -/
theorem ext_at_one {s : Fˣ → Fˣ → A} {m : ℕ} {π₁ π₂ : Equiv.Perm (GL (Fin m) F × A)}
    {g₁ g₂ : GL (Fin m) F} (h₁ : IsLeftCovariant s π₁ g₁) (h₂ : IsLeftCovariant s π₂ g₂)
    (heq : π₁ (1, 1) = π₂ (1, 1)) : π₁ = π₂ := by
  ext p : 1
  obtain ⟨ρ, hρ, rfl⟩ := exists_bruhatRight_eq s p
  change (π₁ * ρ) (1, 1) = (π₂ * ρ) (1, 1)
  rw [(h₁.2 ρ hρ).eq, (h₂.2 ρ hρ).eq]
  exact congrArg ρ heq

end IsLeftCovariant

/-- Every right central translation `bruhatRightCentral c` is left-covariant over `1`. -/
theorem isLeftCovariant_bruhatRightCentral (s : Fˣ → Fˣ → A) {m : ℕ} (c : A) :
    IsLeftCovariant s (bruhatRightCentral (F := F) (m := m) c) 1 := by
  refine ⟨fun p ↦ by simp, fun ρ hρ ↦ ?_⟩
  induction hρ using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩
      all_goals
        ext ⟨M, z⟩ : 1
        simp [mul_right_comm]
  | one => exact Commute.one_right _
  | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_right ih₂
  | inv _ _ ih => exact ih.inv_right

/-- Any left-covariant permutation over `1 ∈ GL (Fin m) F` equals `bruhatRightCentral` of its
`A`-value at `(1, 1)`. -/
theorem IsLeftCovariant.eq_rightCentral_of_one {s : Fˣ → Fˣ → A} {m : ℕ}
    {π : Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A)}
    (hπ : IsLeftCovariant s π 1) :
    π = bruhatRightCentral (π (1, 1)).2 := by
  refine hπ.ext_at_one (isLeftCovariant_bruhatRightCentral s (π (1, 1)).2) ?_
  refine Prod.ext ?_ (by simp)
  rw [hπ.1 (1, 1), one_mul]
  rfl

/-- When `Nontrivial Fˣ`, every `bruhatLeftUpper u` is left-covariant over `u`. -/
theorem isLeftCovariant_bruhatLeftUpper [Nontrivial Fˣ] (s : Fˣ → Fˣ → A) {m : ℕ}
    (u : TauCeti.upperUnitriangularGroup (Fin m) F) :
    IsLeftCovariant s (bruhatLeftUpper u) (u : Matrix.GeneralLinearGroup (Fin m) F) := by
  refine ⟨fun p ↦ rfl, fun ρ hρ ↦ ?_⟩
  induction hρ using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with ((⟨u', rfl⟩ | ⟨d', rfl⟩) | ⟨k, hk, rfl⟩) | ⟨c, rfl⟩
      · exact bruhatLeftUpper_comm_rightUpper u u'
      · exact bruhatLeftUpper_comm_rightDiag s u d'
      · exact bruhatLeftUpper_comm_rightWeyl s u k hk
      · ext ⟨M, z⟩ : 1
        simp
  | one => exact Commute.one_right _
  | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_right ih₂
  | inv _ _ ih => exact ih.inv_right

/-- When `Nontrivial Fˣ` and `IsSteinbergSymbol s`, every `bruhatLeftWeyl s l hl` is left-covariant
over `titsWeyl F m (Equiv.swap ⟨l, _⟩ ⟨l + 1, hl⟩)`. -/
theorem isLeftCovariant_bruhatLeftWeyl [Nontrivial Fˣ] {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (l : ℕ) (hl : l + 1 < m) :
    IsLeftCovariant s (bruhatLeftWeyl s l hl)
      (titsWeyl F m (Equiv.swap ⟨l, by omega⟩ ⟨l + 1, hl⟩)) := by
  refine ⟨fun p ↦ rfl, fun ρ hρ ↦ ?_⟩
  induction hρ using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with ((⟨u', rfl⟩ | ⟨d', rfl⟩) | ⟨k, hk, rfl⟩) | ⟨c, rfl⟩
      · exact bruhatLeftWeyl_comm_rightUpper s l hl u'
      · exact bruhatLeftWeyl_comm_rightDiag hs l hl d'
      · exact bruhatLeftWeyl_comm_rightWeyl hs l k hl hk
      · ext ⟨M, z⟩ : 1
        simp [mul_right_comm]
  | one => exact Commute.one_right _
  | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_right ih₂
  | inv _ _ ih => exact ih.inv_right

end LeftCovariant

end PaperLib.Algebra.KTheory
