/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddIntertwine

/-!
# Spinor Uniqueness, Highest-Weight Evaluation, and Rho-Level Triangularity

This file establishes three foundational tools for the $U_q(\mathfrak{so}_{2r+1})$ braiding:
1. **Universal Spinor Uniqueness**: any two intertwiners `M ⊗ S → N` agreeing on
   `(x, spinorBot r)` are equal (`SoOddQHom.ext_tensor_spinor_bot`), and dually any two
   intertwiners `S ⊗ M → N` agreeing on `(spinorTop r, x)` are equal
   (`SoOddQHom.ext_spinor_tensor_top`).
2. **Highest-Weight Evaluation**: `betaMSMat M` acts diagonally with scalar
   `s ^ (soOddWeightDot r w (spinorWt r b))` on `v ⊗ e_b` when `IsSoOddHW M w v`.
3. **Rho-Level Triangularity**: `thetaMS M` and `betaMSMat M` are triangular with respect to
   `soOddRhoLevel`, and diagonal on equal-rho-level blocks.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

/-! ### 1. Universal Spinor Uniqueness, `thetaMS` Evaluation, and `soOddRhoLevel` -/

section SpinorUniqueness

variable {R : Type*} [CommRing R] {s : Rˣ}

/-- Lowest-weight spinor basis vector `(false, …, false)`. -/
def spinorBot (r : ℕ) : Fin r → Bool := fun _ ↦ false

/-- Highest-weight spinor basis vector `(true, …, true)`. -/
def spinorTop (r : ℕ) : Fin r → Bool := fun _ ↦ true

/-- Strictly decreasing height function on spinor basis vectors, vanishing iff `b = spinorBot r`. -/
def spinorHeight (r : ℕ) (b : Fin r → Bool) : ℕ :=
  ∑ i : Fin r, if b i then r - i.1 else 0

@[simp] lemma spinorBot_apply (r : ℕ) (i : Fin r) : spinorBot r i = false := rfl

@[simp] lemma spinorTop_apply (r : ℕ) (i : Fin r) : spinorTop r i = true := rfl

@[simp] lemma spinorNotEquiv_bot (r : ℕ) : spinorNotEquiv r (spinorBot r) = spinorTop r := by
  ext i; simp [spinorBot, spinorTop]

@[simp] lemma spinorNotEquiv_top (r : ℕ) : spinorNotEquiv r (spinorTop r) = spinorBot r := by
  ext i; simp [spinorBot, spinorTop]

lemma spinorHeight_eq_zero_iff (r : ℕ) (b : Fin r → Bool) :
    spinorHeight r b = 0 ↔ b = spinorBot r := by
  unfold spinorHeight
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    cases hbi : b i with
    | false => rfl
    | true =>
      simp only [hbi, ↓reduceIte] at hi
      omega
  · intro h i _
    rw [h, spinorBot_apply]; simp

private lemma spinorHeight_flip_lt {r : ℕ} (j : Fin r) (b : Fin r → Bool) (hb : b j = true) :
    spinorHeight r (spinorFlip r j b) < spinorHeight r b := by
  unfold spinorHeight
  have hterm : ∀ i : Fin r,
      (if spinorFlip r j b i then r - i.1 else 0) + (if i = j then r - j.1 else 0) =
        if b i then r - i.1 else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [spinorFlip_apply, hb]
    · simp [spinorFlip_apply, hij]
  have hsum : spinorHeight r (spinorFlip r j b) + (r - j.1) = spinorHeight r b := by
    unfold spinorHeight
    have hj : r - j.1 = ∑ i : Fin r, if i = j then r - j.1 else 0 := by simp
    rw [hj, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hpos : 0 < r - j.1 := Nat.sub_pos_of_lt j.isLt
  unfold spinorHeight at hsum
  omega

private lemma spinorHeight_swap_lt {r : ℕ} (j : Fin r) (hj : j.1 + 1 < r) (b : Fin r → Bool)
    (hb1 : b j = true) (hb2 : b ⟨j.1 + 1, hj⟩ = false) :
    spinorHeight r (spinorSwap r j hj b) < spinorHeight r b := by
  let j1 : Fin r := ⟨j.1 + 1, hj⟩
  have hne : j ≠ j1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [j1] at this; omega
  have hdiff : ∀ i : Fin r,
      (if spinorSwap r j hj b i then r - i.1 else 0) + (if i = j then 1 else 0) =
        (if b i then r - i.1 else 0) + (if i = j1 then r - (j.1 + 1) else 0) -
          (if i = j then r - (j.1 + 1) else 0) := by
    intro i
    by_cases h1 : i = j
    · subst h1
      have hs : spinorSwap r i hj b i = false := by simp [spinorSwap_apply, hb1]
      simp only [hs, hne, hb1, ↓reduceIte, Bool.false_eq_true, zero_add, add_zero]
      omega
    · by_cases h2 : i = j1
      · subst h2
        have hs : spinorSwap r j hj b j1 = true := by simp [spinorSwap_apply, j1, hb2]
        have hb2' : b j1 = false := hb2
        simp [hs, Ne.symm hne, hb2', j1]
      · have h1' : i.1 ≠ j.1 := fun h ↦ h1 (Fin.ext h)
        have h2' : i.1 ≠ j.1 + 1 := fun h ↦ h2 (Fin.ext h)
        have hs : spinorSwap r j hj b i = b i := by simp [spinorSwap_apply, h1', h2']
        simp [hs, h1, h2]
  have hsum : spinorHeight r (spinorSwap r j hj b) + 1 = spinorHeight r b := by
    have hsplit : ∀ (f : Fin r → ℕ),
        ∑ i : Fin r, f i = f j + f j1 + ∑ i ∈ (Finset.univ.erase j).erase j1, f i := by
      intro f
      have hj1 : j1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ hj1, add_assoc]
    unfold spinorHeight
    rw [hsplit, hsplit (fun i ↦ if b i then r - i.1 else 0)]
    have hrest : ∑ i ∈ (Finset.univ.erase j).erase j1,
          (if spinorSwap r j hj b i then r - i.1 else 0) =
        ∑ i ∈ (Finset.univ.erase j).erase j1, (if b i then r - i.1 else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h2 : i ≠ j1 := (Finset.mem_erase.mp hi).1
      have h1 : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have h1' : i.1 ≠ j.1 := fun h ↦ h1 (Fin.ext h)
      have h2' : i.1 ≠ j.1 + 1 := fun h ↦ h2 (Fin.ext h)
      simp [spinorSwap_apply, h1', h2']
    have hsj : spinorSwap r j hj b j = false := by simp [spinorSwap_apply, hb1]
    have hsj1 : spinorSwap r j hj b j1 = true := by simp [spinorSwap_apply, j1, hb2]
    rw [hrest, hsj, hsj1, hb1, hb2]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, j1]
    omega
  omega

private lemma exists_spinorE_step {r : ℕ} (b : Fin r → Bool) (hb : b ≠ spinorBot r) :
    ∃ (k : Fin r) (b' : Fin r → Bool),
      spinorHeight r b' < spinorHeight r b ∧
      spinorE r R k b b' = 1 ∧
      ∀ c, spinorE r R k c b' ≠ 0 → c = b := by
  have hex : (Finset.univ.filter (fun i : Fin r ↦ b i = true)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hb
    ext i
    have hi : i ∉ Finset.univ.filter (fun i : Fin r ↦ b i = true) := by rw [h]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hbi : b i <;> simp_all
  let j : Fin r := (Finset.univ.filter (fun i : Fin r ↦ b i = true)).max' hex
  have hbj : b j = true := (Finset.mem_filter.mp (Finset.max'_mem _ hex)).2
  by_cases hj : j.1 + 1 < r
  · have hbj1 : b ⟨j.1 + 1, hj⟩ = false := by
      cases h : b ⟨j.1 + 1, hj⟩ with
      | false => rfl
      | true =>
        have hmem : (⟨j.1 + 1, hj⟩ : Fin r) ∈ Finset.univ.filter (fun i : Fin r ↦ b i = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have hle := Finset.le_max' _ _ hmem
        have : j.1 + 1 ≤ j.1 := hle
        omega
    let b' := spinorSwap r j hj b
    refine ⟨j, b', spinorHeight_swap_lt j hj b hbj hbj1, ?_, ?_⟩
    · rw [spinorE_apply_lt r R j hj]
      have h1 : b' j = false := by simp [b', spinorSwap_apply, hbj]
      have h2 : b' ⟨j.1 + 1, hj⟩ = true := by simp [b', spinorSwap_apply, hbj1]
      have h3 : b = spinorSwap r j hj b' := (spinorSwap_invol r j hj b).symm
      simp [h1, h2, h3]
    · intro c hc
      rw [spinorE_apply_lt r R j hj] at hc
      split_ifs at hc with h
      · exact h.2.2.trans (spinorSwap_invol r j hj b)
      · exact (hc rfl).elim
  · let b' := spinorFlip r j b
    refine ⟨j, b', spinorHeight_flip_lt j b hbj, ?_, ?_⟩
    · rw [spinorE_apply_last r R j hj]
      have h1 : b' j = false := by simp [b', spinorFlip_apply, hbj]
      have h2 : b = spinorFlip r j b' := (spinorFlip_invol r j b).symm
      simp [h1, h2]
    · intro c hc
      rw [spinorE_apply_last r R j hj] at hc
      split_ifs at hc with h
      · exact h.2.trans (spinorFlip_invol r j b)
      · exact (hc rfl).elim

/-- Universal uniqueness on $M \otimes S$: two intertwiners $f, g : M \otimes S \to N$ that agree
on all basis vectors $(x, \mathrm{spinorBot}\; r)$ are equal (over any `CommRing R` and `s : Rˣ`).
-/
theorem SoOddQHom.ext_tensor_spinor_bot {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    {f g : SoOddQHom (M.tensor (SoOddQMod.spinor r R s)) N}
    (hbot : ∀ y x, f.toMatrix y (x, spinorBot r) = g.toMatrix y (x, spinorBot r)) : f = g := by
  have hmain : ∀ h : ℕ, ∀ b : Fin r → Bool, spinorHeight r b ≤ h →
      ∀ y x, f.toMatrix y (x, b) = g.toMatrix y (x, b) := by
    intro h
    induction h with
    | zero =>
      intro b hb y x
      rw [(spinorHeight_eq_zero_iff r b).mp (Nat.eq_zero_of_le_zero hb)]
      exact hbot y x
    | succ h ih =>
      intro b hb y x
      by_cases h0 : b = spinorBot r
      · rw [h0]; exact hbot y x
      · obtain ⟨k, b', hlt, he1, he_uniq⟩ := exists_spinorE_step (R := R) b h0
        have hb' : spinorHeight r b' ≤ h := by omega
        have heq_comm : ∀ (φ : SoOddQHom (M.tensor (SoOddQMod.spinor r R s)) N),
            φ.toMatrix y (x, b) =
              (N.eOp k * φ.toMatrix) y (x, b') -
                ∑ z : ι, φ.toMatrix y (z, b') * M.eOp k z x *
                  (SoOddQMod.spinor r R s).kOp k b' b' := by
          intro φ
          have hce := congrArg (fun A : Matrix κ (ι × (Fin r → Bool)) R ↦ A y (x, b'))
            (φ.comm_e k)
          rw [Matrix.mul_apply, Fintype.sum_prod_type] at hce
          have hsum :
              ∑ z : ι, ∑ c : Fin r → Bool,
                  φ.toMatrix y (z, c) * (M.tensor (SoOddQMod.spinor r R s)).eOp k (z, c) (x, b') =
                (∑ z : ι, φ.toMatrix y (z, b') * M.eOp k z x *
                  (SoOddQMod.spinor r R s).kOp k b' b') + φ.toMatrix y (x, b) := by
            have h1 : ∀ z : ι,
                ∑ c : Fin r → Bool,
                    φ.toMatrix y (z, c) *
                      (M.tensor (SoOddQMod.spinor r R s)).eOp k (z, c) (x, b') =
                  φ.toMatrix y (z, b') * M.eOp k z x * (SoOddQMod.spinor r R s).kOp k b' b' +
                    (if z = x then φ.toMatrix y (x, b) else 0) := by
              intro z
              have hsplit : ∀ c : Fin r → Bool,
                  φ.toMatrix y (z, c) *
                      (M.tensor (SoOddQMod.spinor r R s)).eOp k (z, c) (x, b') =
                    φ.toMatrix y (z, c) * (M.eOp k z x * (SoOddQMod.spinor r R s).kOp k c b') +
                    φ.toMatrix y (z, c) * ((if z = x then 1 else 0) * spinorE r R k c b') := by
                intro c
                rw [SoOddQMod.tensor_eOp_apply, SoOddQMod.spinor_eOp, mul_add]
              simp_rw [hsplit, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_eq_single b']
                · ring
                · intro c _ hc; rw [SoOddQMod.kOp_apply]; simp [hc]
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
              · rw [Finset.sum_eq_single b]
                · rw [he1, mul_one]; split_ifs with hzx <;> simp [hzx]
                · intro c _ hc
                  by_cases hec : spinorE r R k c b' = 0
                  · simp [hec]
                  · exact (hc (he_uniq c hec)).elim
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsum] at hce
          exact eq_sub_of_add_eq' hce
        rw [heq_comm f, heq_comm g]
        have hLHS : (N.eOp k * f.toMatrix) y (x, b') = (N.eOp k * g.toMatrix) y (x, b') := by
          simp only [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun z _ ↦ by rw [ih b' hb' z x]
        have hRHS :
            ∑ z : ι, f.toMatrix y (z, b') * M.eOp k z x * (SoOddQMod.spinor r R s).kOp k b' b' =
              ∑ z : ι, g.toMatrix y (z, b') * M.eOp k z x *
                (SoOddQMod.spinor r R s).kOp k b' b' :=
          Finset.sum_congr rfl fun z _ ↦ by rw [ih b' hb' y z]
        rw [hLHS, hRHS]
  ext y ⟨x, b⟩
  exact hmain (spinorHeight r b) b le_rfl y x

/-- Dual universal uniqueness on $S \otimes M$: two intertwiners $f, g : S \otimes M \to N$ that
agree on all basis vectors $(\mathrm{spinorTop}\; r, x)$ are equal. -/
theorem SoOddQHom.ext_spinor_tensor_top {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    {f g : SoOddQHom ((SoOddQMod.spinor r R s).tensor M) N}
    (htop : ∀ y x, f.toMatrix y (spinorTop r, x) = g.toMatrix y (spinorTop r, x)) : f = g := by
  let flip : SoOddQHom ((SoOddQMod.spinor r R s).tensor M) N →
      SoOddQHom (M.neg.tensor (SoOddQMod.spinor r R s)) N.neg := fun φ ↦
    let ψ := φ.comp (tensorNegFlipIso M (SoOddQMod.spinor r R s))
    let ψ' : SoOddQHom (M.neg.tensor (SoOddQMod.spinor r R s).neg) N.neg :=
      { toMatrix := ψ.toMatrix
        wt_eq := fun y x h ↦ by
          have hw := ψ.wt_eq y x h
          simpa [SoOddQMod.neg_wt] using (neg_eq_iff_eq_neg.mp hw.symm).symm
        comm_e := ψ.comm_f
        comm_f := ψ.comm_e }
    ψ'.comp (SoOddQHom.tensorHom (SoOddQHom.id M.neg) (spinorNegIsoInv r R s))
  have hflip_apply : ∀ (φ : SoOddQHom ((SoOddQMod.spinor r R s).tensor M) N)
      (y : κ) (x : ι) (b : Fin r → Bool),
      (flip φ).toMatrix y (x, b) = φ.toMatrix y (spinorNotEquiv r b, x) := by
    intro φ y x b
    change ((φ.toMatrix * (tensorNegFlipIso M (SoOddQMod.spinor r R s)).toMatrix) *
      ((1 : Matrix ι ι R) ⊗ₖ (spinorNegIsoInv r R s).toMatrix)) y (x, b) = _
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single (spinorNotEquiv r b, x)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (x, spinorNotEquiv r b)]
      · simp [Matrix.kroneckerMap_apply, tensorNegFlipIso_toMatrix, spinorNegIsoInv_toMatrix]
      · intro z _ hz
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorNegIsoInv_toMatrix]
        by_cases h1 : z.1 = x
        · have h2 : z.2 ≠ spinorNotEquiv r b := fun h ↦ hz (Prod.ext h1 h)
          simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      have h0 : ∑ w : ι × (Fin r → Bool),
          (tensorNegFlipIso M (SoOddQMod.spinor r R s)).toMatrix z w *
            ((1 : Matrix ι ι R) ⊗ₖ (spinorNegIsoInv r R s).toMatrix) w (x, b) = 0 := by
        rw [Finset.sum_eq_single (x, spinorNotEquiv r b)]
        · simp [tensorNegFlipIso_toMatrix, hz]
        · intro w _ hw
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorNegIsoInv_toMatrix]
          by_cases h1 : w.1 = x
          · have h2 : w.2 ≠ spinorNotEquiv r b := fun h ↦ hw (Prod.ext h1 h)
            simp [h2]
          · simp [h1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Matrix.mul_apply, h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcomp : flip f = flip g := by
    apply SoOddQHom.ext_tensor_spinor_bot
    intro y x
    rw [hflip_apply f, hflip_apply g, spinorNotEquiv_bot]
    exact htop y x
  ext y ⟨b, x⟩
  have h := congrArg (fun φ : SoOddQHom _ _ ↦ φ.toMatrix y (x, spinorNotEquiv r b)) hcomp
  rw [hflip_apply f, hflip_apply g] at h
  have hb : spinorNotEquiv r (spinorNotEquiv r b) = b := by
    ext i; rw [spinorNotEquiv_apply, spinorNotEquiv_apply, Bool.not_not]
  simpa [hb] using h

lemma thetaBlockDiff_apply_bot {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) (y : ι × (Fin r → Bool)) (x : ι) :
    thetaBlockDiff M i y (x, spinorBot r) = 0 := by
  have hB : ∀ (A : Matrix ι ι R) (B : Matrix (Fin r → Bool) (Fin r → Bool) R),
      IsBlockIOp r i B → (A ⊗ₖ B) y (x, spinorBot r) = 0 := by
    intro A B hBi
    by_contra hne
    obtain ⟨hi, htrue, _⟩ := hBi y.2 (spinorBot r)
      (right_ne_zero_of_mul (by simpa [Matrix.kroneckerMap_apply] using hne))
    exact Bool.noConfusion htrue
  rw [thetaBlockDiff_def]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero (fun j _ ↦ by rw [hB _ _ (isBlockIOp_spinorFm r i j s), mul_zero]),
    hB _ _ (isBlockIOp_spinorFs r i s),
    Finset.sum_eq_zero (fun j _ ↦ by rw [hB _ _ (isBlockIOp_spinorFpHat r i j s), mul_zero])]
  ring

lemma thetaMS_apply_bot {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (y : ι × (Fin r → Bool)) (x : ι) :
    thetaMS M y (x, spinorBot r) = if y = (x, spinorBot r) then 1 else 0 := by
  have hprod : ∀ (l : List ℕ) (y : ι × (Fin r → Bool)),
      (l.map (thetaBlock M)).prod y (x, spinorBot r) = if y = (x, spinorBot r) then 1 else 0 := by
    intro l
    induction l with
    | nil => intro y; simp [Matrix.one_apply]
    | cons a t ih =>
      intro y
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      rw [Finset.sum_eq_single (x, spinorBot r)]
      · simp only [ih, ↓reduceIte, mul_one, thetaBlock_def, Matrix.add_apply, Matrix.one_apply,
          thetaBlockDiff_apply_bot, add_zero]
      · intro z _ hz; simp [ih z, hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [thetaMS_def]
  exact hprod (List.range r) y

private lemma betaMSMat_eq {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    betaMSMat M = soOddSwapDiag M (SoOddQMod.spinor r R s) * thetaMS M := rfl

lemma betaMSMat_apply_bot {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (y : (Fin r → Bool) × ι) (x : ι) :
    betaMSMat M y (x, spinorBot r) =
      if y = (spinorBot r, x) then
        ((s ^ soOddWeightDot r (M.wt x) (spinorWt r (spinorBot r)) : Rˣ) : R)
      else 0 := by
  rw [betaMSMat_eq, soOddSwapDiag_mul_apply, thetaMS_apply_bot]
  have hiff : y.swap = (x, spinorBot r) ↔ y = (spinorBot r, x) := by
    rcases y with ⟨b, z⟩; simp [Prod.ext_iff, and_comm]
  simp only [hiff]
  split_ifs with h
  · rw [h]; simp
  · simp

/-- Predicate asserting that `v : ι → R` is a highest-weight vector of doubled weight `w` in `M`. -/
def IsSoOddHW {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (w : Fin r → ℤ) (v : ι → R) : Prop :=
  (∀ x, v x ≠ 0 → M.wt x = w) ∧ ∀ k : Fin r, M.eOp k *ᵥ v = 0

private lemma qComm_mulVec_zero {ι : Type} [Fintype ι] [DecidableEq ι] (u : R)
    (A B : Matrix ι ι R) (v : ι → R) (hA : A *ᵥ v = 0) (hB : B *ᵥ v = 0) :
    qComm u A B *ᵥ v = 0 := by
  rw [qComm_def, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hB, hA, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, sub_zero]

private lemma soOddE_mulVec_hw {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {v : ι → R} (hv : IsSoOddHW M w v) (k : ℕ) :
    soOddE M k *ᵥ v = 0 := by
  by_cases hk : k < r
  · rw [soOddE_of_lt M hk]; exact hv.2 ⟨k, hk⟩
  · have h0 : soOddE M k = 0 := by
      change (if h : k < r then M.eOp ⟨k, h⟩ else 0) = 0; simp [hk]
    rw [h0, Matrix.zero_mulVec]

lemma soOddEm_mulVec_hw {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {v : ι → R} (hv : IsSoOddHW M w v)
    {i j : ℕ} (hij : i < j) (hj : j < r) :
    soOddEm M i j *ᵥ v = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  subst hd
  induction d generalizing i with
  | zero =>
    rw [add_zero, soOddEm_succ M hj]
    exact soOddE_mulVec_hw hv i
  | succ d ih =>
    rw [soOddEm_step M (by omega) hj]
    have h1 : i + (d + 1) + 1 = (i + 1) + d + 1 := by omega
    rw [h1]
    exact qComm_mulVec_zero _ _ _ _ (soOddE_mulVec_hw hv i)
      (ih (i := i + 1) (by omega) (by omega))

lemma soOddEs_mulVec_hw {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {v : ι → R} (hv : IsSoOddHW M w v)
    {i : ℕ} (hi : i < r) :
    soOddEs M i *ᵥ v = 0 := by
  obtain ⟨d, hdr, hd⟩ : ∃ d, d ≤ r - 1 ∧ i = r - 1 - d := ⟨r - 1 - i, by omega, by omega⟩
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEs_last M (by omega)]
    exact soOddE_mulVec_hw hv (r - 1)
  | succ d ih =>
    rw [soOddEs_step M (by omega), show r - 1 - (d + 1) + 1 = r - 1 - d by omega]
    exact qComm_mulVec_zero _ _ _ _ (soOddE_mulVec_hw hv _) (ih (by omega) (by omega))

lemma soOddEp_mulVec_hw {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {v : ι → R} (hv : IsSoOddHW M w v)
    {i j : ℕ} (hij : i < j) (hj : j < r) :
    soOddEp M i j *ᵥ v = 0 := by
  obtain ⟨d, hdr, hd⟩ : ∃ d, d ≤ r - 1 ∧ j = r - 1 - d := ⟨r - 1 - j, by omega, by omega⟩
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEp_last M (by omega)]
    exact qComm_mulVec_zero _ _ _ _ (soOddEs_mulVec_hw hv (by omega)) (soOddE_mulVec_hw hv (r - 1))
  | succ d ih =>
    rw [soOddEp_step M (by omega) (by omega), show r - 1 - (d + 1) + 1 = r - 1 - d by omega]
    exact qComm_mulVec_zero _ _ _ _ (ih (by omega) (by omega) (by omega)) (soOddE_mulVec_hw hv _)

lemma thetaBlockDiff_apply_hw {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {v : ι → R} (hv : IsSoOddHW M w v)
    {i : ℕ} (hi : i < r) (y : ι × (Fin r → Bool)) (b : Fin r → Bool) :
    ∑ x : ι, thetaBlockDiff M i y (x, b) * v x = 0 := by
  have hK : ∀ (A : Matrix ι ι R) (B : Matrix (Fin r → Bool) (Fin r → Bool) R),
      A *ᵥ v = 0 → ∑ x : ι, (A ⊗ₖ B) y (x, b) * v x = 0 := by
    intro A B hA
    have h0 : (A *ᵥ v) y.1 = 0 := by rw [hA]; rfl
    simp only [Matrix.mulVec, dotProduct] at h0
    calc ∑ x : ι, (A ⊗ₖ B) y (x, b) * v x
        = (∑ x : ι, A y.1 x * v x) * B y.2 b := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Matrix.kroneckerMap_apply]; ring
      _ = 0 := by rw [h0, zero_mul]
  rw [thetaBlockDiff_def]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_mul, Finset.sum_add_distrib]
  have hs1 : ∑ x : ι, ∑ j ∈ Finset.Ioo i r,
      soOddCm s * (soOddEm M i j ⊗ₖ spinorFm r R s i j) y (x, b) * v x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    calc ∑ x : ι, soOddCm s * (soOddEm M i j ⊗ₖ spinorFm r R s i j) y (x, b) * v x
        = soOddCm s * ∑ x : ι, (soOddEm M i j ⊗ₖ spinorFm r R s i j) y (x, b) * v x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [hK _ _ (soOddEm_mulVec_hw hv hj.1 hj.2), mul_zero]
  have hs2 : ∑ x : ι, soOddCs s * (soOddEs M i ⊗ₖ spinorFs r R s i) y (x, b) * v x = 0 := by
    calc ∑ x : ι, soOddCs s * (soOddEs M i ⊗ₖ spinorFs r R s i) y (x, b) * v x
        = soOddCs s * ∑ x : ι, (soOddEs M i ⊗ₖ spinorFs r R s i) y (x, b) * v x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [hK _ _ (soOddEs_mulVec_hw hv hi), mul_zero]
  have hs3 : ∑ x : ι, ∑ j ∈ Finset.Ioo i r,
      soOddCp s * (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y (x, b) * v x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    calc ∑ x : ι, soOddCp s * (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y (x, b) * v x
        = soOddCp s * ∑ x : ι, (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y (x, b) * v x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [hK _ _ (soOddEp_mulVec_hw hv hj.1 hj.2), mul_zero]
  rw [hs1, hs2, hs3, add_zero, add_zero]

lemma thetaMS_apply_hw {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {v : ι → R} (hv : IsSoOddHW M w v)
    (y : ι × (Fin r → Bool)) (b : Fin r → Bool) :
    ∑ x : ι, thetaMS M y (x, b) * v x = if y.2 = b then v y.1 else 0 := by
  have hprod : ∀ (l : List ℕ), (∀ i ∈ l, i < r) → ∀ (y : ι × (Fin r → Bool)) (b : Fin r → Bool),
      ∑ x : ι, (l.map (thetaBlock M)).prod y (x, b) * v x = if y.2 = b then v y.1 else 0 := by
    intro l hl
    induction l with
    | nil =>
      intro y b
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
      rw [Finset.sum_eq_single y.1]
      · rcases y with ⟨y1, y2⟩; by_cases h : y2 = b <;> simp [h]
      · intro x _ hx
        have hne : y ≠ (x, b) := fun h ↦ hx (by rw [h])
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | cons a t ih =>
      intro y b
      have ha : a < r := hl a List.mem_cons_self
      have ht : ∀ i ∈ t, i < r := fun i hi ↦ hl i (List.mem_cons_of_mem a hi)
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ z : ι × (Fin r → Bool),
            ∑ x : ι, thetaBlock M a y z * (t.map (thetaBlock M)).prod z (x, b) * v x
          = ∑ z : ι × (Fin r → Bool),
              thetaBlock M a y z * ∑ x : ι, (t.map (thetaBlock M)).prod z (x, b) * v x := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
        _ = ∑ z : ι × (Fin r → Bool), thetaBlock M a y z * (if z.2 = b then v z.1 else 0) := by
            refine Finset.sum_congr rfl fun z _ ↦ by rw [ih ht z b]
        _ = ∑ z1 : ι, thetaBlock M a y (z1, b) * v z1 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun z1 _ ↦ ?_
            rw [Finset.sum_eq_single b]
            · simp
            · intro c _ hc; simp [hc]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = if y.2 = b then v y.1 else 0 := by
            simp only [thetaBlock_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
              thetaBlockDiff_apply_hw hv ha y b, add_zero, Matrix.one_apply]
            rw [Finset.sum_eq_single y.1]
            · rcases y with ⟨y1, y2⟩; by_cases h : y2 = b <;> simp [h]
            · intro z1 _ hz1
              have hne : y ≠ (z1, b) := fun h ↦ hz1 (by rw [h])
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
  rw [thetaMS_def]
  exact hprod (List.range r) (fun _ hi ↦ List.mem_range.mp hi) y b

lemma betaMSMat_apply_hw {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {v : ι → R} (hv : IsSoOddHW M w v)
    (c : Fin r → Bool) (y : ι) (b : Fin r → Bool) :
    ∑ x : ι, betaMSMat M (c, y) (x, b) * v x =
      if c = b then ((s ^ soOddWeightDot r w (spinorWt r b) : Rˣ) : R) * v y else 0 := by
  have h1 : ∑ x : ι, betaMSMat M (c, y) (x, b) * v x =
      ((s ^ soOddWeightDot r (M.wt y) (spinorWt r c) : Rˣ) : R) *
        ∑ x : ι, thetaMS M (y, c) (x, b) * v x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [betaMSMat_eq, soOddSwapDiag_mul_apply, mul_assoc]; rfl
  rw [h1, thetaMS_apply_hw hv (y, c) b]
  by_cases hcb : c = b
  · subst hcb
    simp only [↓reduceIte]
    by_cases hvy : v y = 0
    · simp [hvy]
    · rw [hv.1 y hvy]
  · simp [hcb]

/-- Height along $2\rho$ of a doubled weight $w$: $\langle 2\rho, w \rangle$. -/
def soOddRhoLevel (r : ℕ) (w : Fin r → ℤ) : ℤ :=
  soOddWeightDot r (soOddTwoRho r) w

lemma soOddRhoLevel_add (r : ℕ) (u v : Fin r → ℤ) :
    soOddRhoLevel r (u + v) = soOddRhoLevel r u + soOddRhoLevel r v :=
  soOddWeightDot_add_right r (soOddTwoRho r) u v

private lemma soOddRhoLevel_rootM_pos {r i j : ℕ} (hij : i < j) (hj : j < r) :
    0 < soOddRhoLevel r (soOddRootM r i j) := by
  unfold soOddRhoLevel
  rw [soOddWeightDot_apply]
  have hterm : ∀ a : Fin r,
      soOddTwoRho r a * soOddRootM r i j a =
        (if a = ⟨i, by omega⟩ then 2 * soOddTwoRho r a else 0) +
        (if a = ⟨j, hj⟩ then (-2) * soOddTwoRho r a else 0) := by
    intro a
    rw [soOddRootM_apply]
    by_cases h1 : a.1 = i
    · have ha1 : a = ⟨i, by omega⟩ := Fin.ext h1
      have hij' : i ≠ j := by omega
      simp [ha1, hij']; ring
    · by_cases h2 : a.1 = j
      · have ha2 : a = ⟨j, hj⟩ := Fin.ext h2
        have hji' : j ≠ i := by omega
        simp [ha2, hji']; ring
      · have h1' : a ≠ ⟨i, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h2' : a ≠ ⟨j, hj⟩ := fun h ↦ h2 (congrArg Fin.val h)
        simp [h1, h2, h1', h2']
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change 0 < 2 * (2 * (r : ℤ) - 2 * (i : ℤ) - 1) + (-2) * (2 * (r : ℤ) - 2 * (j : ℤ) - 1)
  omega

private lemma soOddRhoLevel_rootS_pos {r i : ℕ} (hi : i < r) :
    0 < soOddRhoLevel r (soOddRootS r i) := by
  unfold soOddRhoLevel
  rw [soOddWeightDot_apply]
  have hterm : ∀ a : Fin r,
      soOddTwoRho r a * soOddRootS r i a =
        if a = ⟨i, hi⟩ then 2 * soOddTwoRho r a else 0 := by
    intro a
    rw [soOddRootS_apply]
    by_cases h1 : a.1 = i
    · have ha1 : a = ⟨i, hi⟩ := Fin.ext h1
      simp [ha1]; ring
    · have h1' : a ≠ ⟨i, hi⟩ := fun h ↦ h1 (congrArg Fin.val h)
      simp [h1, h1']
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change 0 < 2 * (2 * (r : ℤ) - 2 * (i : ℤ) - 1)
  omega

private lemma soOddRhoLevel_rootP_pos {r i j : ℕ} (hij : i < j) (hj : j < r) :
    0 < soOddRhoLevel r (soOddRootP r i j) := by
  unfold soOddRhoLevel
  rw [soOddWeightDot_apply]
  have hterm : ∀ a : Fin r,
      soOddTwoRho r a * soOddRootP r i j a =
        (if a = ⟨i, by omega⟩ then 2 * soOddTwoRho r a else 0) +
        (if a = ⟨j, hj⟩ then 2 * soOddTwoRho r a else 0) := by
    intro a
    rw [soOddRootP_apply]
    by_cases h1 : a.1 = i
    · have ha1 : a = ⟨i, by omega⟩ := Fin.ext h1
      have hij' : i ≠ j := by omega
      simp [ha1, hij']; ring
    · by_cases h2 : a.1 = j
      · have ha2 : a = ⟨j, hj⟩ := Fin.ext h2
        have hji' : j ≠ i := by omega
        simp [ha2, hji']; ring
      · have h1' : a ≠ ⟨i, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h2' : a ≠ ⟨j, hj⟩ := fun h ↦ h2 (congrArg Fin.val h)
        simp [h1, h2, h1', h2']
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change 0 < 2 * (2 * (r : ℤ) - 2 * (i : ℤ) - 1) + 2 * (2 * (r : ℤ) - 2 * (j : ℤ) - 1)
  omega

lemma thetaBlockDiff_rhoLevel_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {i : ℕ} (hi : i < r) (y x : ι × (Fin r → Bool))
    (hne : thetaBlockDiff M i y x ≠ 0) :
    soOddRhoLevel r (M.wt x.1) < soOddRhoLevel r (M.wt y.1) := by
  have hK : ∀ {w : Fin r → ℤ} {A : Matrix ι ι R}
      {B : Matrix (Fin r → Bool) (Fin r → Bool) R},
      ShiftsWt M w A → 0 < soOddRhoLevel r w → (A ⊗ₖ B) y x ≠ 0 →
      soOddRhoLevel r (M.wt x.1) < soOddRhoLevel r (M.wt y.1) := by
    intro w A B hA hpos h
    have hwt := hA y.1 x.1 (left_ne_zero_of_mul (by simpa [Matrix.kroneckerMap_apply] using h))
    rw [hwt, soOddRhoLevel_add]
    omega
  by_contra hnot
  apply hne
  rw [thetaBlockDiff_def]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hz1 : ∑ j ∈ Finset.Ioo i r,
      soOddCm s * (soOddEm M i j ⊗ₖ spinorFm r R s i j) y x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_Ioo] at hj
      by_cases h0 : (soOddEm M i j ⊗ₖ spinorFm r R s i j) y x = 0
      · rw [h0, mul_zero]
      · exact (hnot (hK (shiftsWt_soOddEm M hj.1 hj.2)
          (soOddRhoLevel_rootM_pos hj.1 hj.2) h0)).elim
  have hz2 : (soOddEs M i ⊗ₖ spinorFs r R s i) y x = 0 := by
    by_contra h0
    exact hnot (hK (shiftsWt_soOddEs M hi) (soOddRhoLevel_rootS_pos hi) h0)
  have hz3 : ∑ j ∈ Finset.Ioo i r,
      soOddCp s * (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_Ioo] at hj
      by_cases h0 : (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y x = 0
      · rw [h0, mul_zero]
      · exact (hnot (hK (shiftsWt_soOddEp M hj.1 hj.2)
          (soOddRhoLevel_rootP_pos hj.1 hj.2) h0)).elim
  rw [hz1, hz2, hz3]; ring

lemma thetaMS_rhoLevel_le {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (y x : ι × (Fin r → Bool)) (hne : thetaMS M y x ≠ 0) :
    soOddRhoLevel r (M.wt x.1) ≤ soOddRhoLevel r (M.wt y.1) := by
  have hprod : ∀ (l : List ℕ), (∀ i ∈ l, i < r) → ∀ y x,
      (l.map (thetaBlock M)).prod y x ≠ 0 →
      soOddRhoLevel r (M.wt x.1) ≤ soOddRhoLevel r (M.wt y.1) := by
    intro l hl
    induction l with
    | nil =>
      intro y x h
      have hyx : y = x := by by_contra hne; apply h; simp [hne]
      rw [hyx]
    | cons a t ih =>
      intro y x h
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at h
      obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 : soOddRhoLevel r (M.wt z.1) ≤ soOddRhoLevel r (M.wt y.1) := by
        by_cases hyz : y = z
        · rw [hyz]
        · refine le_of_lt (thetaBlockDiff_rhoLevel_lt M (hl a List.mem_cons_self) y z ?_)
          intro h0; apply left_ne_zero_of_mul hz
          rw [thetaBlock_def, Matrix.add_apply, Matrix.one_apply, h0]; simp [hyz]
      have h2 := ih (fun i hi ↦ hl i (List.mem_cons_of_mem a hi)) z x (right_ne_zero_of_mul hz)
      omega
  rw [thetaMS_def] at hne
  exact hprod (List.range r) (fun _ hi ↦ List.mem_range.mp hi) y x hne

lemma thetaMS_rhoLevel_eq {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (y x : ι × (Fin r → Bool))
    (hlev : soOddRhoLevel r (M.wt y.1) = soOddRhoLevel r (M.wt x.1)) :
    thetaMS M y x = if y = x then 1 else 0 := by
  have hblock_le : ∀ {i : ℕ} (hi : i < r) (a b : ι × (Fin r → Bool)),
      thetaBlock M i a b ≠ 0 → soOddRhoLevel r (M.wt b.1) ≤ soOddRhoLevel r (M.wt a.1) := by
    intro i hi a b h
    by_cases hab : a = b
    · rw [hab]
    · refine le_of_lt (thetaBlockDiff_rhoLevel_lt M hi a b fun h0 ↦ h ?_)
      rw [thetaBlock_def, Matrix.add_apply, Matrix.one_apply, h0]; simp [hab]
  have hblock_eq : ∀ {i : ℕ} (hi : i < r) (a b : ι × (Fin r → Bool)),
      soOddRhoLevel r (M.wt a.1) = soOddRhoLevel r (M.wt b.1) →
      thetaBlock M i a b = if a = b then 1 else 0 := by
    intro i hi a b h
    have hd : thetaBlockDiff M i a b = 0 := by
      by_contra hne
      have hlt := thetaBlockDiff_rhoLevel_lt M hi a b hne
      omega
    rw [thetaBlock_def, Matrix.add_apply, Matrix.one_apply, hd, add_zero]
  have hprod : ∀ (l : List ℕ), (∀ i ∈ l, i < r) → ∀ a b,
      soOddRhoLevel r (M.wt a.1) = soOddRhoLevel r (M.wt b.1) →
      (l.map (thetaBlock M)).prod a b = if a = b then 1 else 0 := by
    intro l hl
    induction l with
    | nil => intro a b _; simp [Matrix.one_apply]
    | cons i t ih =>
      intro a b h
      have hi : i < r := hl i List.mem_cons_self
      have ht : ∀ j ∈ t, j < r := fun j hj ↦ hl j (List.mem_cons_of_mem i hj)
      have ht_le : ∀ (l : List ℕ), (∀ j ∈ l, j < r) → ∀ z, (l.map (thetaBlock M)).prod z b ≠ 0 →
          soOddRhoLevel r (M.wt b.1) ≤ soOddRhoLevel r (M.wt z.1) := by
        intro l
        induction l with
        | nil =>
          intro _ z hz; have : z = b := by by_contra hne; apply hz; simp [hne]
          rw [this]
        | cons j t' iht' =>
          intro hl' z hz
          simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at hz
          obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
          have h1 := hblock_le (hl' j List.mem_cons_self) z w (left_ne_zero_of_mul hw)
          have h2 := iht' (fun u hu ↦ hl' u (List.mem_cons_of_mem j hu)) w (right_ne_zero_of_mul hw)
          omega
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      rw [Finset.sum_eq_single a]
      · simp only [hblock_eq hi a a rfl, ↓reduceIte, one_mul, ih ht a b h]
      · intro z _ hza
        by_cases h1 : thetaBlock M i a z = 0
        · rw [h1, zero_mul]
        · by_cases h2 : (t.map (thetaBlock M)).prod z b = 0
          · rw [h2, mul_zero]
          · have hle1 := hblock_le hi a z h1
            have hle2 := ht_le t ht z h2
            have heq : soOddRhoLevel r (M.wt a.1) = soOddRhoLevel r (M.wt z.1) := by omega
            simp [hblock_eq hi a z heq, Ne.symm hza]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [thetaMS_def]
  exact hprod (List.range r) (fun _ hi ↦ List.mem_range.mp hi) y x hlev

lemma betaMSMat_rhoLevel_le {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (c : Fin r → Bool) (y : ι) (x : ι) (b : Fin r → Bool)
    (hne : betaMSMat M (c, y) (x, b) ≠ 0) :
    soOddRhoLevel r (M.wt x) ≤ soOddRhoLevel r (M.wt y) := by
  rw [betaMSMat_eq, soOddSwapDiag_mul_apply] at hne
  exact thetaMS_rhoLevel_le M (y, c) (x, b) (right_ne_zero_of_mul hne)

lemma betaMSMat_rhoLevel_eq {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (c : Fin r → Bool) (y : ι) (x : ι) (b : Fin r → Bool)
    (hlev : soOddRhoLevel r (M.wt y) = soOddRhoLevel r (M.wt x)) :
    betaMSMat M (c, y) (x, b) =
      if c = b ∧ y = x then
        ((s ^ soOddWeightDot r (M.wt x) (spinorWt r b) : Rˣ) : R)
      else 0 := by
  rw [betaMSMat_eq, soOddSwapDiag_mul_apply]
  change ((s ^ soOddWeightDot r (M.wt y) (spinorWt r c) : Rˣ) : R) * thetaMS M (y, c) (x, b) = _
  rw [thetaMS_rhoLevel_eq M (y, c) (x, b) hlev]
  have hiff : (y, c) = (x, b) ↔ c = b ∧ y = x := by simp [Prod.ext_iff, and_comm]
  simp only [hiff]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp

end SpinorUniqueness
end CategoryTheory
