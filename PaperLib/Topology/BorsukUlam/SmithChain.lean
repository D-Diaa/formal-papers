module

public import PaperLib.Topology.BorsukUlam.LevelPosetSubdivision

import PaperLib.Topology.BorsukUlam.ComparableChainComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Combinatorial Smith Chain Obstruction on Barycentric Level Posets

For a prime `p` and integers `m < n`, let `C_p := Multiplicative (ZMod p)` act freely on
`LevelPoset p n := C_p × Fin (n + 1)` and on its `r`-fold barycentric chain poset
`IteratedLevelPoset p n r`. Comparing the minimal `2`-periodic `C_p`-resolution of `ZMod p` against
an inductive strictly alternating chain projection on `ComparableChain (LevelPoset p m)`, this
module proves `SmithChain.false_of_equivariant_comparable_map`: no `C_p`-equivariant map
`IteratedLevelPoset p n r → LevelPoset p m` can send every comparable pair to a comparable pair.
All results are proved under standard Lean axioms.

## Main declarations

* `SmithChain.false_of_equivariant_comparable_map`: combinatorial Smith-chain no-map theorem
  between `IteratedLevelPoset p n r` and `LevelPoset p m` for `m < n`.
-/

public section

namespace SmithChain

private abbrev Cp (p : ℕ) : Type := Multiplicative (ZMod p)

private lemma cp_neZero {p : ℕ} [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

section MinimalResolution

private abbrev wSmul {p : ℕ} (g : Cp p) (a : Cp p → ZMod p) : Cp p → ZMod p :=
  fun h ↦ a (g⁻¹ * h)

private lemma wSmul_one {p : ℕ} (a : Cp p → ZMod p) : wSmul (1 : Cp p) a = a := by
  ext h
  simp [wSmul]

private lemma wSmul_mul {p : ℕ} (g₁ g₂ : Cp p) (a : Cp p → ZMod p) :
    wSmul (g₁ * g₂) a = wSmul g₁ (wSmul g₂ a) := by
  ext h
  simp [wSmul, mul_inv_rev, mul_assoc]

private lemma addMonoidHom_zmod_smul {p : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] [Module (ZMod p) A] [Module (ZMod p) B] (f : A →+ B) (r : ZMod p)
    (a : A) : f (r • a) = r • f a := by
  let _ : NeZero p := cp_neZero
  rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod p)]

private def wGen (p : ℕ) : Cp p := Multiplicative.ofAdd (1 : ZMod p)

private noncomputable def wUnit (p : ℕ) : Cp p → ZMod p := by
  classical exact Pi.single (1 : Cp p) (1 : ZMod p)

private lemma wUnit_apply {p : ℕ} (h : Cp p) :
    wUnit p h = if h = 1 then (1 : ZMod p) else 0 := by
  classical simp [wUnit, Pi.single_apply]

private lemma eq_sum_wSmul_wUnit {p : ℕ} [Fact p.Prime] (a : Cp p → ZMod p) :
    a = ∑ g : Cp p, a g • wSmul g (wUnit p) := by
  let _ : NeZero p := cp_neZero
  ext h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wUnit_apply]
  rw [Finset.sum_eq_single h
    (fun g _ hne ↦ by simp [show g⁻¹ * h ≠ 1 from fun e ↦ hne (inv_mul_eq_one.mp e)])
    (fun hm ↦ False.elim (hm (Finset.mem_univ h)))]
  simp

private def wSigma (p : ℕ) : (Cp p → ZMod p) →+ (Cp p → ZMod p) :=
  ⟨⟨fun a h ↦ a h - a ((wGen p)⁻¹ * h), by ext; simp⟩, fun _ _ ↦ by ext; simp; ring⟩

private noncomputable def wEps (p : ℕ) [Fact p.Prime] : (Cp p → ZMod p) →+ ZMod p :=
  let _ : NeZero p := cp_neZero
  ⟨⟨fun a ↦ ∑ x : Cp p, a x, by simp⟩, fun _ _ ↦ by simp [Finset.sum_add_distrib]⟩

private noncomputable def wTau (p : ℕ) [Fact p.Prime] :
    (Cp p → ZMod p) →+ (Cp p → ZMod p) :=
  ⟨⟨fun a _ ↦ wEps p a, by ext; exact map_zero (wEps p)⟩,
    fun _ _ ↦ by ext; exact map_add (wEps p) _ _⟩

private noncomputable def wDiff (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Cp p → ZMod p) →+ (Cp p → ZMod p) :=
  if Even k then wSigma p else wTau p

private lemma wEps_wSmul {p : ℕ} [Fact p.Prime] (g : Cp p) (a : Cp p → ZMod p) :
    wEps p (wSmul g a) = wEps p a :=
  let _ : NeZero p := cp_neZero
  Equiv.sum_comp (Equiv.mulLeft g⁻¹) a

private lemma wDiff_wSmul {p : ℕ} [Fact p.Prime] (k : ℕ) (g : Cp p) (a : Cp p → ZMod p) :
    wDiff p k (wSmul g a) = wSmul g (wDiff p k a) := by
  let _ : NeZero p := cp_neZero
  dsimp only [wDiff]
  split_ifs <;> ext h
  exacts [by simp [wSigma, wSmul, mul_left_comm], wEps_wSmul g a]

private lemma wEps_wUnit {p : ℕ} [Fact p.Prime] : wEps p (wUnit p) = 1 := by
  let _ : NeZero p := cp_neZero
  change ∑ x : Cp p, wUnit p x = 1
  simp_rw [wUnit_apply]
  simp

private lemma wDiff_wDiff {p : ℕ} [Fact p.Prime] (k : ℕ) (a : Cp p → ZMod p) :
    wDiff p k (wDiff p (k + 1) a) = 0 := by
  let _ : NeZero p := cp_neZero
  dsimp only [wDiff]
  ext h
  by_cases hk : Even k
  · simp [hk, show ¬Even (k + 1) by simpa [Nat.even_add_one] using hk, wSigma, wTau]
  · simp only [hk, ↓reduceIte, Nat.even_add_one.mpr hk, wTau, wSigma, wEps,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    change ∑ h, (a h - a ((wGen p)⁻¹ * h)) = 0
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.mulLeft (wGen p)⁻¹) a).symm

private lemma const_of_wSigma_eq_zero {p : ℕ} [Fact p.Prime] {a : Cp p → ZMod p}
    (ha : wSigma p a = 0) (h : Cp p) : a h = a 1 := by
  let _ : NeZero p := cp_neZero
  have hstep : ∀ x : Cp p, a (wGen p * x) = a x := fun x ↦ sub_eq_zero.mp <| by
    simpa [wSigma, inv_mul_cancel_left] using congrFun ha (wGen p * x)
  have hpow : ∀ n : ℕ, a (wGen p ^ n) = a 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', hstep, ih]
  rw [← show wGen p ^ (Multiplicative.toAdd h).val = h by
    rw [wGen, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd], hpow]

private lemma exists_wSigma_eq_of_wEps_eq_zero {p : ℕ} [Fact p.Prime] {a : Cp p → ZMod p}
    (ha : wEps p a = 0) : ∃ b, wSigma p b = a := by
  let _ : NeZero p := cp_neZero
  refine ⟨fun h ↦ ∑ j ∈ Finset.range ((Multiplicative.toAdd h).val + 1),
    a (Multiplicative.ofAdd (j : ZMod p)), funext fun h ↦ ?_⟩
  simp only [wSigma, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hshift : Multiplicative.toAdd ((wGen p)⁻¹ * h) = Multiplicative.toAdd h - 1 := by
    simp [wGen, sub_eq_add_neg, add_comm]
  by_cases h0 : (Multiplicative.toAdd h).val = 0
  · have hadd0 : Multiplicative.toAdd h = 0 := (ZMod.val_eq_zero _).mp h0
    have h1val : (Multiplicative.toAdd ((wGen p)⁻¹ * h)).val = p - 1 := by
      rw [hshift, hadd0, zero_sub]
      rcases p with _ | q
      exacts [False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl), ZMod.val_neg_one q]
    let e : Fin p ≃ Cp p := ⟨fun i ↦ Multiplicative.ofAdd (i.val : ZMod p),
      fun g ↦ ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩,
      fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun g ↦ by simp⟩
    have hsum_full :
        ∑ j ∈ Finset.range p, a (Multiplicative.ofAdd (j : ZMod p)) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ a (Multiplicative.ofAdd (j : ZMod p)))]
      exact (Equiv.sum_comp e a).trans ha
    rw [h0, h1val, Nat.sub_add_cancel (Fact.out : p.Prime).pos, hsum_full, sub_zero, zero_add,
      Finset.sum_range_one, Nat.cast_zero, ← hadd0, ofAdd_toAdd]
  · have hpos : 0 < (Multiplicative.toAdd h).val := Nat.pos_of_ne_zero h0
    have hval :
        (Multiplicative.toAdd ((wGen p)⁻¹ * h)).val = (Multiplicative.toAdd h).val - 1 := by
      have := ZMod.val_lt (Multiplicative.toAdd h)
      rw [hshift, ← ZMod.natCast_zmod_val (Multiplicative.toAdd h), ← Nat.cast_pred hpos,
        ZMod.val_natCast_of_lt (by omega)]
      simp
    rw [hval, Nat.sub_add_cancel hpos, Finset.sum_range_succ, add_sub_cancel_left,
      ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma exists_wDiff_succ_eq_of_wDiff_eq_zero {p : ℕ} [Fact p.Prime] (k : ℕ)
    {a : Cp p → ZMod p} (ha : wDiff p k a = 0) : ∃ b, wDiff p (k + 1) b = a := by
  classical
  let _ : NeZero p := cp_neZero
  dsimp only [wDiff] at ha ⊢
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte,
      show ¬Even (k + 1) by simpa [Nat.even_add_one] using hk] at ha ⊢
    exact ⟨Pi.single (1 : Cp p) (a 1), funext fun h ↦ by
      simpa [wTau, wEps] using (const_of_wSigma_eq_zero ha h).symm⟩
  · simp only [hk, ↓reduceIte, Nat.even_add_one.mpr hk] at ha ⊢
    exact exists_wSigma_eq_of_wEps_eq_zero (by simpa [wTau] using congrFun ha 1)

private lemma wEndo_eps_eq_one {p : ℕ} [Fact p.Prime] (n : ℕ)
    (F : (k : ℕ) → k ≤ n → ((Cp p → ZMod p) →+ (Cp p → ZMod p)))
    (hEquiv : ∀ k hk g a, F k hk (wSmul g a) = wSmul g (F k hk a))
    (hBase : wEps p (F 0 (Nat.zero_le n) (wUnit p)) = 1)
    (hComm : ∀ k (hk : k < n) a,
      wDiff p k (F (k + 1) hk a) = F k (Nat.le_of_lt hk) (wDiff p k a)) :
    ∀ k (hk : k ≤ n), wEps p (F k hk (wUnit p)) = 1 := by
  let _ : NeZero p := cp_neZero
  intro k hk
  induction k with
  | zero => exact hBase
  | succ k ih =>
      have ih_k := ih (Nat.le_of_lt hk)
      have hck := hComm k hk (wUnit p)
      dsimp only [wDiff] at hck
      by_cases hk_even : Even k
      · simp only [hk_even, ↓reduceIte] at hck
        rw [show wSigma p (wUnit p) = wUnit p - wSmul (wGen p) (wUnit p) by
            ext h; simp [wSigma, wUnit_apply],
          map_sub, hEquiv k _ (wGen p)] at hck
        have hker :
            wSigma p (F (k + 1) hk (wUnit p) - F k (Nat.le_of_lt hk) (wUnit p)) = 0 := by
          rw [map_sub, hck]
          ext h
          simp [wSigma, wSmul, wGen]
        have heps0 :
            wEps p (F (k + 1) hk (wUnit p) - F k (Nat.le_of_lt hk) (wUnit p)) = 0 := by
          change ∑ x : Cp p, _ = 0
          rw [show (fun x ↦
                (F (k + 1) hk (wUnit p) - F k (Nat.le_of_lt hk) (wUnit p)) x) =
              fun _ ↦ (F (k + 1) hk (wUnit p) - F k (Nat.le_of_lt hk) (wUnit p)) 1 from
              funext (const_of_wSigma_eq_zero hker),
            Finset.sum_const, Finset.card_univ, show Fintype.card (Cp p) = p by simp [Cp],
            nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [map_sub, sub_eq_zero] at heps0
        exact heps0.trans ih_k
      · simp only [hk_even, ↓reduceIte] at hck
        have htau : wTau p (wUnit p) = ∑ g : Cp p, wSmul g (wUnit p) := by
          conv_lhs => rw [eq_sum_wSmul_wUnit (wTau p (wUnit p))]
          exact Finset.sum_congr rfl fun g _ ↦ by
            change wEps p (wUnit p) • wSmul g (wUnit p) = _
            rw [wEps_wUnit, one_smul]
        rw [htau, map_sum] at hck
        simp_rw [hEquiv k (Nat.le_of_lt hk)] at hck
        have h1 := congrFun hck 1
        simp only [wTau, wEps, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply] at h1
        change _ = ∑ c : Cp p, F k (Nat.le_of_lt hk) (wUnit p) (c⁻¹ * 1) at h1
        simp_rw [mul_one] at h1
        exact h1.trans ((Equiv.sum_comp (Equiv.inv (Cp p)) _).trans ih_k)

end MinimalResolution

section ChainObstruction

private noncomputable def applyCp {p : ℕ} [Fact p.Prime] {P : Type*} [LE P]
    [MulAction (Cp p) P] [CovariantClass (Cp p) P (· • ·) (· ≤ ·)] {k : ℕ}
    (z : ComparableChain P k → ZMod p) : (Cp p → ZMod p) →+ (ComparableChain P k → ZMod p) where
  toFun a := let _ : NeZero p := cp_neZero; ∑ g : Cp p, a g • cSmul g z
  map_zero' := by simp
  map_add' _ _ := by let _ : NeZero p := cp_neZero; simp [add_smul, Finset.sum_add_distrib]

private lemma applyCp_wSmul {p : ℕ} [Fact p.Prime] {P : Type*} [LE P]
    [MulAction (Cp p) P] [CovariantClass (Cp p) P (· • ·) (· ≤ ·)] {k : ℕ}
    (z : ComparableChain P k → ZMod p) (h : Cp p) (a : Cp p → ZMod p) :
    applyCp z (wSmul h a) = cSmul h (applyCp z a) := by
  let _ : NeZero p := cp_neZero
  ext t
  simp only [applyCp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, cSmul_apply]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g : Cp p ↦ a g * z (g⁻¹ • h⁻¹ • t))]
  exact Finset.sum_congr rfl fun g _ ↦ by
    change a (h⁻¹ * g) * z ((h⁻¹ * g)⁻¹ • h⁻¹ • t) = a (h⁻¹ * g) * z (g⁻¹ • t)
    rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]

private lemma applyCp_wUnit {p : ℕ} [Fact p.Prime] {P : Type*} [LE P]
    [MulAction (Cp p) P] [CovariantClass (Cp p) P (· • ·) (· ≤ ·)] {k : ℕ}
    (z : ComparableChain P k → ZMod p) : applyCp z (wUnit p) = z := by
  let _ : NeZero p := cp_neZero
  dsimp only [applyCp, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single (1 : Cp p) (fun _ _ hne ↦ by simp [wUnit_apply, hne])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
    show wUnit p 1 = 1 by simp [wUnit_apply], one_smul]
  ext
  simp

private lemma applyCp_wDiff_wUnit {p k : ℕ} [Fact p.Prime] {P : Type*} [LE P]
    [MulAction (Cp p) P] [CovariantClass (Cp p) P (· • ·) (· ≤ ·)] {m : ℕ}
    (z : ComparableChain P m → ZMod p) (a : Cp p → ZMod p) :
    applyCp (applyCp z (wDiff p k (wUnit p))) a = applyCp z (wDiff p k a) := by
  let _ : NeZero p := cp_neZero
  conv_lhs => rw [eq_sum_wSmul_wUnit a, map_sum]
  conv_rhs => rw [eq_sum_wSmul_wUnit a, map_sum, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [addMonoidHom_zmod_smul, applyCp_wSmul, applyCp_wUnit, ← applyCp_wSmul, ← wDiff_wSmul,
      addMonoidHom_zmod_smul, addMonoidHom_zmod_smul]

private lemma boundary_applyCp {p : ℕ} [Fact p.Prime] {P : Type*} [LE P] [Fintype P]
    [DecidableEq P] [MulAction (Cp p) P] [CovariantClass (Cp p) P (· • ·) (· ≤ ·)] {k : ℕ}
    (z : ComparableChain P (k + 1) → ZMod p) (a : Cp p → ZMod p) :
    boundary p k (applyCp z a) = applyCp (boundary p k z) a := by
  let _ : NeZero p := cp_neZero
  dsimp only [applyCp, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [addMonoidHom_zmod_smul, boundary_cSmul]

private noncomputable def iotaGen (p n : ℕ) [Fact p.Prime] :
    (k : ℕ) → k ≤ n → (ComparableChain (LevelPoset p n) k → ZMod p)
  | 0, _ => cUnit p (ComparableChain.const ⟨1, ⟨0, Nat.succ_pos n⟩⟩ 0)
  | k + 1, hk => coneWithSign p k ⟨1, ⟨k + 1, Nat.lt_succ_of_le hk⟩⟩
      (applyCp (iotaGen p n k (Nat.le_of_lt hk)) (wDiff p k (wUnit p)))

private lemma iotaGen_supp {p n : ℕ} [Fact p.Prime] :
    ∀ (k : ℕ) (hk : k ≤ n) (t : ComparableChain (LevelPoset p n) k),
      iotaGen p n k hk t ≠ 0 → ∀ i, (t.toFun i).snd.val ≤ k
  | 0, _, t, ht, _ => by
      dsimp only [iotaGen] at ht
      rw [cUnit_apply] at ht
      split_ifs at ht with heq
      exacts [by subst heq; simp, False.elim (ht rfl)]
  | k + 1, hk, t, ht, i => by
      dsimp only [iotaGen] at ht
      obtain ⟨s, hs_nz, hlt, rfl⟩ := coneWithSign_support p k _ _ ht
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      simp only [coneTuple_castSucc]
      let _ : NeZero p := cp_neZero
      dsimp only [applyCp, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hs_nz
      rw [Finset.sum_apply] at hs_nz
      obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs_nz
      exact Nat.le_succ_of_le <| iotaGen_supp k (Nat.le_of_lt hk) (g⁻¹ • s) (fun h0 ↦ by
        change (wDiff p k (wUnit p) g • cSmul g (iotaGen p n k (Nat.le_of_lt hk)) s) ≠ 0 at hg
        simp [h0] at hg) j

private lemma applyCp_iotaGen_supp {p n k : ℕ} [Fact p.Prime] (hk : k ≤ n)
    (a : Cp p → ZMod p) (t : ComparableChain (LevelPoset p n) k)
    (ht : applyCp (iotaGen p n k hk) a t ≠ 0) (i : Fin (k + 1)) : (t.toFun i).snd.val ≤ k := by
  let _ : NeZero p := cp_neZero
  dsimp only [applyCp, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at ht
  rw [Finset.sum_apply] at ht
  obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact iotaGen_supp k hk (g⁻¹ • t) (fun h0 ↦ by
    change (a g • cSmul g (iotaGen p n k hk) t) ≠ 0 at hg
    simp [h0] at hg) i

private noncomputable def iota (p n : ℕ) [Fact p.Prime] (k : ℕ) (hk : k ≤ n) :
    (Cp p → ZMod p) →+ (ComparableChain (LevelPoset p n) k → ZMod p) :=
  applyCp (iotaGen p n k hk)

private lemma boundary_iotaGen {p n : ℕ} [Fact p.Prime] :
    ∀ (k : ℕ) (hk : k + 1 ≤ n), boundary p k (iotaGen p n (k + 1) hk) =
      applyCp (iotaGen p n k (Nat.le_of_lt hk)) (wDiff p k (wUnit p))
  | 0, hk => let _ : NeZero p := cp_neZero; coneWithSign_zero _ _ (fun s hs ↦
      Or.inr (Nat.lt_succ_of_le (applyCp_iotaGen_supp (Nat.le_of_lt hk) _ s hs 0))) (by
        calc ∑ t, applyCp (iotaGen p n 0 (Nat.zero_le n)) (wDiff p 0 (wUnit p)) t
            = ∑ g : Cp p, wDiff p 0 (wUnit p) g *
                ∑ t, cSmul g (iotaGen p n 0 (Nat.zero_le n)) t := by
              simp only [applyCp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun g _ ↦ (Finset.mul_sum _ _ _).symm
          _ = wEps p (wDiff p 0 (wUnit p)) := by
              have h1 : ∀ g : Cp p, (∑ t, cSmul g (iotaGen p n 0 (Nat.zero_le n)) t) = 1 :=
                fun g ↦ by
                  change ∑ t, cSmul g (cUnit p _) t = 1
                  rw [cSmul_cUnit]
                  simp only [cUnit_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              exact (Finset.sum_congr rfl fun g _ ↦ by rw [h1 g, mul_one]).trans rfl
          _ = 0 := by
              rw [show wDiff p 0 (wUnit p) = wUnit p - wSmul (wGen p) (wUnit p) by
                ext h; dsimp only [wDiff]; simp [wSigma, wUnit_apply],
                map_sub, wEps_wSmul, sub_self])
  | k + 1, hk => by
      change boundary p (k + 1) (coneWithSign p (k + 1) _ _) = _
      refine coneWithSign_succ k _ _ (fun s hs i ↦
        Or.inr (Nat.lt_succ_of_le (applyCp_iotaGen_supp (Nat.le_of_lt hk) _ s hs i))) ?_
      rw [boundary_applyCp, boundary_iotaGen k (Nat.le_of_lt hk), applyCp_wDiff_wUnit,
        wDiff_wDiff, map_zero]

private lemma boundary_iota {p n : ℕ} [Fact p.Prime] (k : ℕ) (hk : k + 1 ≤ n)
    (a : Cp p → ZMod p) : boundary p k (iota p n (k + 1) hk a) =
      iota p n k (Nat.le_of_lt hk) (wDiff p k a) := by
  dsimp only [iota]
  rw [boundary_applyCp, boundary_iotaGen k hk, applyCp_wDiff_wUnit]

private noncomputable def sdIter (p n : ℕ) [Fact p.Prime] :
    (r k : ℕ) → (ComparableChain (LevelPoset p n) k → ZMod p) →+
      (ComparableChain (IteratedLevelPoset p n r) k → ZMod p)
  | 0, _ => AddMonoidHom.id _
  | r + 1, k => (sd p k).comp (sdIter p n r k)

private lemma sdIter_cSmul {p n : ℕ} [Fact p.Prime] (r k : ℕ) (g : Cp p)
    (c : ComparableChain (LevelPoset p n) k → ZMod p) :
    sdIter p n r k (cSmul g c) = cSmul g (sdIter p n r k c) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change sd p k (sdIter p n r k (cSmul g c)) = cSmul g (sd p k (sdIter p n r k c))
      rw [ih]
      exact sd_cSmul k g _

private lemma boundary_sdIter {p n : ℕ} [Fact p.Prime] (r k : ℕ)
    (c : ComparableChain (LevelPoset p n) (k + 1) → ZMod p) :
    boundary p k (sdIter p n r (k + 1) c) = sdIter p n r k (boundary p k c) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change boundary p k (sd p (k + 1) (sdIter p n r (k + 1) c)) =
        sd p k (sdIter p n r k (boundary p k c))
      rw [boundary_sd, ih]

private lemma sdIter_zero_cUnit (p n r : ℕ) [Fact p.Prime]
    (t₀ : ComparableChain (LevelPoset p n) 0) :
    ∃ u₀ : ComparableChain (IteratedLevelPoset p n r) 0,
      sdIter p n r 0 (cUnit p t₀) = cUnit p u₀ := by
  induction r with
  | zero => exact ⟨t₀, rfl⟩
  | succ r ih =>
      obtain ⟨u₀, hu₀⟩ := ih
      exact ⟨ComparableChain.const (barycenter u₀) 0, by
        change sd p 0 (sdIter p n r 0 (cUnit p t₀)) = _
        rw [hu₀, sd_zero_cUnit]
        rfl⟩

private lemma snd_inj_of_inj {p m k : ℕ} {t : ComparableChain (LevelPoset p m) k}
    (ht : Function.Injective t.toFun) : Function.Injective (fun i ↦ (t.toFun i).snd) :=
  fun i j hij ↦ by_contra fun hne ↦ by
    rcases t.comp i j with (heq | hlt) | (heq | hlt)
    exacts [hne (ht heq), hlt.ne hij, hne (ht heq.symm), hlt.ne hij.symm]

private structure ExactProjection (p m k : ℕ) [Fact p.Prime] where
  fn : ComparableChain (LevelPoset p m) k → (Cp p → ZMod p)
  alt : IsAlt fn
  equiv : ∀ (g : Cp p) (t : ComparableChain (LevelPoset p m) k), fn (g • t) = wSmul g (fn t)
  exact : ∀ t₀ : ComparableChain (LevelPoset p m) (k + 1),
    ∃ b, wDiff p k b = coboundary p fn t₀

private noncomputable def projStep (p m : ℕ) [Fact p.Prime] (k : ℕ)
    (B : ExactProjection p m k) :
    { B' : ExactProjection p m (k + 1) // ∀ t, wDiff p k (B'.fn t) = coboundary p B.fn t } := by
  classical
  let pick := fun t₀ ↦ Classical.choose (B.exact t₀)
  let fn' : ComparableChain (LevelPoset p m) (k + 1) → (Cp p → ZMod p) := fun t ↦
    if h : Function.Injective t.toFun then
      let ρ := Tuple.sort (fun i ↦ (t.toFun i).snd)
      let g := ((t.perm ρ).toFun 0).fst
      (Equiv.Perm.sign ρ : ℤ) • wSmul g (pick (g⁻¹ • (t.perm ρ)))
    else 0
  have halt' : IsAlt fn' := (isAlt_iff fn').mpr
    ⟨fun t hni ↦ by dsimp only [fn']; split_ifs; rfl, fun t τ ↦ by
      by_cases ht : Function.Injective t.toFun
      · have htτ : Function.Injective (t.perm τ).toFun := by
          intro i j hij
          simp only [ComparableChain.perm_toFun] at hij
          exact τ.injective (ht hij)
        dsimp only [fn']
        split_ifs
        let s := fun i ↦ (t.toFun i).snd
        have hsort : τ * Tuple.sort (s ∘ τ) = Tuple.sort s := by
          ext i
          rw [Equiv.Perm.mul_apply]
          exact congrArg Fin.val ((snd_inj_of_inj ht)
            (congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := s) (σ := τ)) i))
        have hsign : Equiv.Perm.sign (Tuple.sort (s ∘ τ)) =
            Equiv.Perm.sign τ * Equiv.Perm.sign (Tuple.sort s) := by
          have h := congrArg Equiv.Perm.sign hsort
          rw [map_mul] at h
          rw [eq_inv_mul_of_mul_eq h]
          exact congrArg (· * _) (Int.units_inv_eq_self _)
        change _ = (Equiv.Perm.sign τ : ℤ) • _
        rw [show (fun i ↦ ((t.perm τ).toFun i).snd) = s ∘ τ from by ext; simp [s],
          show (t.perm τ).perm (Tuple.sort (s ∘ τ)) = t.perm (Tuple.sort s) from
            ComparableChain.ext <| funext fun i ↦ by
              simp only [ComparableChain.perm_toFun]
              exact congrArg t.toFun (congrFun (congrArg DFunLike.coe hsort) i),
          hsign, Units.val_mul, mul_smul]
      · have htτ : ¬ Function.Injective (t.perm τ).toFun := fun h ↦ ht fun i j hij ↦
          τ.symm.injective (h (by simp [hij]))
        dsimp only [fn']
        split_ifs
        rw [smul_zero]⟩
  have hequiv' : ∀ (g : Cp p) (t : ComparableChain (LevelPoset p m) (k + 1)),
      fn' (g • t) = wSmul g (fn' t) := fun g t ↦ by
    by_cases ht : Function.Injective t.toFun
    · have hgt : Function.Injective (g • t).toFun := fun i j hij ↦ ht (by
        have h1 := congrArg (g⁻¹ • ·) hij
        change g⁻¹ • g • t.toFun i = g⁻¹ • g • t.toFun j at h1
        rwa [inv_smul_smul, inv_smul_smul] at h1)
      dsimp only [fn']
      split_ifs
      let ρ := Tuple.sort (fun i ↦ (t.toFun i).snd)
      rw [show (fun i ↦ ((g • t).toFun i).snd) = fun i ↦ (t.toFun i).snd from by ext; simp,
        ComparableChain.smul_perm g t ρ,
        show ((g • t.perm ρ).toFun 0).fst = g * ((t.perm ρ).toFun 0).fst from rfl,
        mul_inv_rev, mul_smul, inv_smul_smul, wSmul_mul]
      rfl
    · have hgt : ¬ Function.Injective (g • t).toFun := fun h ↦ ht fun i j hij ↦ h (by
        change g • t.toFun i = g • t.toFun j; rw [hij])
      dsimp only [fn']
      split_ifs
      rfl
  have hdiff_eq : ∀ t, wDiff p k (fn' t) = coboundary p B.fn t := fun t ↦ by
    have hcob_alt := isAlt_coboundary (p := p) B.alt
    by_cases hinj : Function.Injective t.toFun
    · let ρ := Tuple.sort (fun i ↦ (t.toFun i).snd)
      let g := ((t.perm ρ).toFun 0).fst
      let t₀ := g⁻¹ • (t.perm ρ)
      have hinj₀ : Function.Injective t₀.toFun := fun i j hij ↦ by
        have h1 := congrArg (g • ·) hij
        change g • g⁻¹ • (t.perm ρ).toFun i = g • g⁻¹ • (t.perm ρ).toFun j at h1
        rw [smul_inv_smul, smul_inv_smul] at h1
        rw [ComparableChain.perm_toFun, ComparableChain.perm_toFun] at h1
        exact ρ.injective (hinj h1)
      have hcan : wDiff p k (fn' t₀) = coboundary p B.fn t₀ := by
        have hsort₀ : Tuple.sort (fun i ↦ (t₀.toFun i).snd) = 1 :=
          Tuple.sort_eq_refl_iff_monotone.mpr fun i j hij ↦ by
            simpa [t₀] using Tuple.monotone_sort (fun l ↦ (t.toFun l).snd) hij
        dsimp only [fn']
        rw [dite_eq_left hinj₀, hsort₀, ComparableChain.perm_one, map_one, Units.val_one,
          one_zsmul, show (t₀.toFun 0).fst = 1 from by
            change (g⁻¹ • (t.perm ρ).toFun 0).fst = 1
            exact inv_mul_cancel g,
          inv_one, one_smul, wSmul_one]
        exact Classical.choose_spec (B.exact t₀)
      rw [show t = (g • t₀).perm ρ⁻¹ from ComparableChain.ext <| funext fun i ↦ by
          simp [t₀],
        halt'.map_perm, hcob_alt.map_perm, hequiv',
        show coboundary p B.fn (g • t₀) = wSmul g (coboundary p B.fn t₀) from by
          ext x
          simp only [coboundary_apply, ComparableChain.smul_face, B.equiv, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul],
        map_zsmul, wDiff_wSmul, hcan]
    · rw [halt'.map_not_injective t hinj, map_zero, hcob_alt.map_not_injective t hinj]
  refine ⟨⟨fn', halt', hequiv', fun t₀ ↦ exists_wDiff_succ_eq_of_wDiff_eq_zero k ?_⟩, hdiff_eq⟩
  rw [coboundary_apply, map_sum,
    Finset.sum_congr rfl fun j _ ↦ by rw [addMonoidHom_zmod_smul, hdiff_eq (t₀.face j)],
    ← coboundary_apply p (coboundary p B.fn) t₀,
    ← chainLift_cUnit p (coboundary p (coboundary p B.fn)) t₀,
    chainLift_coboundary, chainLift_coboundary, boundary_boundary, map_zero]

private noncomputable def projBundle (p m : ℕ) [Fact p.Prime] :
    (k : ℕ) → ExactProjection p m k
  | 0 =>
      let fn₀ : ComparableChain (LevelPoset p m) 0 → (Cp p → ZMod p) :=
        fun t ↦ wSmul (t.toFun 0).fst (wUnit p)
      { fn := fn₀
        alt := (isAlt_iff fn₀).mpr
          ⟨fun _ hni ↦ False.elim (hni fun a b _ ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]),
          fun t ρ ↦ by
            rw [show ρ = 1 from Equiv.ext fun i ↦ by rw [Fin.eq_zero (ρ i), Fin.eq_zero i]; rfl]
            simp⟩
        equiv := fun g t ↦ wSmul_mul g (t.toFun 0).fst (wUnit p)
        exact := fun t₀ ↦ by
          have heps : wEps p (coboundary p fn₀ t₀) = 0 := by
            rw [coboundary_apply]
            dsimp only [fn₀]
            rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
              neg_one_smul, map_add, map_neg, wEps_wSmul, wEps_wSmul, wEps_wUnit, add_neg_cancel]
          obtain ⟨b, hb⟩ := exists_wSigma_eq_of_wEps_eq_zero heps
          exact ⟨b, by dsimp only [wDiff]; simpa using hb⟩ }
  | k + 1 => (projStep p m k (projBundle p m k)).1

/-- **Combinatorial Smith chain obstruction**: for a prime `p`, `m < n`, and `r : ℕ`, there is
no `C_p`-equivariant map `IteratedLevelPoset p n r → LevelPoset p m` sending comparable pairs to
comparable pairs. -/
theorem false_of_equivariant_comparable_map {p m n r : ℕ} [Fact p.Prime] (hmn : m < n)
    (Φ : IteratedLevelPoset p n r → LevelPoset p m)
    (hΦ_smul : ∀ (g : Multiplicative (ZMod p)) (u : IteratedLevelPoset p n r),
      Φ (g • u) = g • Φ u)
    (hΦ_comp : ∀ ⦃u v : IteratedLevelPoset p n r⦄,
      u ≤ v ∨ v ≤ u → Φ u ≤ Φ v ∨ Φ v ≤ Φ u) : False := by
  let F : (k : ℕ) → k ≤ n → ((Cp p → ZMod p) →+ (Cp p → ZMod p)) := fun k hk ↦
    (chainLift p (projBundle p m k).fn).comp
      ((mapChain p Φ hΦ_comp k).comp ((sdIter p n r k).comp (iota p n k hk)))
  have h1 : wEps p (F n le_rfl (wUnit p)) = 1 := wEndo_eps_eq_one n F (fun k hk g a ↦ by
      let _ : NeZero p := cp_neZero
      dsimp only [F, AddMonoidHom.comp_apply, iota]
      rw [applyCp_wSmul, sdIter_cSmul, mapChain_cSmul _ hΦ_smul, ← cSmulHom_apply]
      let wHom : (Cp p → ZMod p) →+ (Cp p → ZMod p) := ⟨⟨wSmul g, rfl⟩, fun _ _ ↦ rfl⟩
      change (chainLift p (projBundle p m k).fn).comp (cSmulHom g) _ =
        wHom.comp (chainLift p (projBundle p m k).fn) _
      exact chainHom_ext p (fun t ↦ by
        simp only [AddMonoidHom.comp_apply, cSmulHom_apply, cSmul_cUnit, chainLift_cUnit]
        exact (projBundle p m k).equiv g t) _)
    (by
      dsimp only [F, AddMonoidHom.comp_apply, iota]
      rw [applyCp_wUnit]
      obtain ⟨u₀, hu₀⟩ := sdIter_zero_cUnit p n r
        (ComparableChain.const ⟨1, ⟨0, Nat.succ_pos n⟩⟩ 0)
      change wEps p (chainLift p (projBundle p m 0).fn
        (mapChain p Φ hΦ_comp 0 (sdIter p n r 0 (cUnit p _)))) = 1
      rw [hu₀, mapChain_cUnit, chainLift_cUnit]
      dsimp only [projBundle]
      rw [wEps_wSmul, wEps_wUnit])
    (fun k hk a ↦ by
      dsimp only [F, AddMonoidHom.comp_apply]
      let _ : NeZero p := cp_neZero
      rw [show wDiff p k (chainLift p (projBundle p m (k + 1)).fn _) =
          chainLift p (coboundary p (projBundle p m k).fn) _ from chainHom_ext (f :=
            (wDiff p k).comp (chainLift p (projBundle p m (k + 1)).fn)) p (fun t ↦ by
            simp only [AddMonoidHom.comp_apply, chainLift_cUnit]
            exact (projStep p m k (projBundle p m k)).2 t) _,
        chainLift_coboundary, boundary_mapChain, boundary_sdIter, boundary_iota]) n le_rfl
  have h0 : F n le_rfl (wUnit p) = 0 := by
    dsimp only [F, AddMonoidHom.comp_apply]
    rw [chainLift_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [(projBundle p m n).alt.map_not_injective t (fun hinj ↦ by
        have hle := Fintype.card_le_of_injective _ (snd_inj_of_inj hinj)
        simp at hle
        omega),
      smul_zero]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

end ChainObstruction

end SmithChain
