/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddSpinor

/-!
# Spinor Tensor Powers and Monoidal Coherence

This file develops:
1. The weight-negation Chevalley involution `SoOddQMod.neg` (swapping $E_i \leftrightarrow F_i$ and
   negating weights), together with the canonical isomorphisms $S^{\mathrm{neg}} \cong S$ and
   $(M^{\mathrm{neg}} \otimes N^{\mathrm{neg}})^{\mathrm{neg}} \cong N \otimes M$.
2. Monoidal coherence intertwiners (`tensorAssoc`, `tensorOneLeft`, `tensorOneRight`).
3. Spinor tensor powers `SoOddQMod.spinorPow r R s n` on `Fin n → Fin r → Bool` with canonical
   multiplication isomorphisms `spinorPowAddIso a b : S^{\otimes a} \otimes S^{\otimes b} \cong
   S^{\otimes(a+b)}`, cast isomorphisms, and base-change compatibility.
-/

@[expose] public section

namespace CategoryTheory

open scoped Kronecker

/-! ### 1. Weight-Negation Involution `SoOddQMod.neg` -/

section NegInvolution

lemma soOddCoroot_neg_of_even (r : ℕ) (i : Fin r) (w : Fin r → ℤ)
    (hw : ∀ h : i.1 + 1 < r, Even (w i - w ⟨i.1 + 1, h⟩)) :
    soOddCoroot r i (-w) = -soOddCoroot r i w := by
  rw [soOddCoroot_apply, soOddCoroot_apply]
  split_ifs with h
  · obtain ⟨a, ha⟩ := hw h
    have hneg : (-w) i - (-w) ⟨i.1 + 1, h⟩ = (-a) + (-a) := by
      simp only [Pi.neg_apply]; omega
    rw [hneg, ha]; omega
  · simp

private lemma ofEquiv_comp_inv {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (e₁ : ι ≃ κ) (e₂ : κ ≃ ι) (hinv : ∀ x, e₁ (e₂ x) = x)
    (hwt : ∀ x, N.wt (e₁ x) = M.wt x)
    (he : ∀ i y x, N.eOp i (e₁ y) (e₁ x) = M.eOp i y x)
    (hf : ∀ i y x, N.fOp i (e₁ y) (e₁ x) = M.fOp i y x)
    (hwt' : ∀ x, M.wt (e₂ x) = N.wt x)
    (he' : ∀ i y x, M.eOp i (e₂ y) (e₂ x) = N.eOp i y x)
    (hf' : ∀ i y x, M.fOp i (e₂ y) (e₂ x) = N.fOp i y x) :
    (SoOddQHom.ofEquiv e₁ hwt he hf).comp (SoOddQHom.ofEquiv e₂ hwt' he' hf') =
      SoOddQHom.id N := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.id_toMatrix, Matrix.mul_apply,
    SoOddQHom.ofEquiv_toMatrix, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e₂ x)]
  · simp [hinv]
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Bitwise complement equivalence on spinor basis vectors. -/
def spinorNotEquiv (r : ℕ) : (Fin r → Bool) ≃ (Fin r → Bool) where
  toFun b a := !(b a)
  invFun b a := !(b a)
  left_inv b := by ext a; simp
  right_inv b := by ext a; simp

@[simp]
lemma spinorNotEquiv_apply (r : ℕ) (b : Fin r → Bool) (a : Fin r) :
    spinorNotEquiv r b a = !(b a) := rfl

@[simp]
lemma spinorNotEquiv_symm (r : ℕ) : (spinorNotEquiv r).symm = spinorNotEquiv r := rfl

lemma spinorWt_not (r : ℕ) (b : Fin r → Bool) :
    spinorWt r (spinorNotEquiv r b) = -spinorWt r b := by
  ext a; rw [Pi.neg_apply, spinorWt_apply, spinorWt_apply, spinorNotEquiv_apply]
  cases b a <;> simp

lemma spinorNot_swap (r : ℕ) (i : Fin r) (hi : i.1 + 1 < r) (b : Fin r → Bool) :
    spinorNotEquiv r (spinorSwap r i hi b) = spinorSwap r i hi (spinorNotEquiv r b) := by
  ext a
  rw [spinorNotEquiv_apply, spinorSwap_apply, spinorSwap_apply, spinorNotEquiv_apply]
  split_ifs <;> rfl

lemma spinorNot_flip (r : ℕ) (i : Fin r) (b : Fin r → Bool) :
    spinorNotEquiv r (spinorFlip r i b) = spinorFlip r i (spinorNotEquiv r b) := by
  ext a
  rw [spinorNotEquiv_apply, spinorFlip_apply, spinorFlip_apply, spinorNotEquiv_apply]
  split_ifs <;> rfl

section ModNeg

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Weight-negation Chevalley involution on $U_q(\mathfrak{so}_{2r+1})$-modules: negates all
doubled weights and swaps $E_i \leftrightarrow F_i$. -/
def SoOddQMod.neg (M : SoOddQMod r R s ι) : SoOddQMod r R s ι where
  wt x := -M.wt x
  wt_even x i h := by
    obtain ⟨a, ha⟩ := M.wt_even x i h
    exact ⟨-a, by simp only [Pi.neg_apply]; omega⟩
  eOp := M.fOp
  fOp := M.eOp
  eOp_wt i y x h := by
    have hwt := M.fOp_wt i y x h
    ext a
    have ha := congrFun hwt a
    simp only [Pi.add_apply, Pi.neg_apply] at ha ⊢
    omega
  fOp_wt i y x h := by
    have hwt := M.eOp_wt i y x h
    ext a
    have ha := congrFun hwt a
    simp only [Pi.add_apply, Pi.neg_apply] at ha ⊢
    omega
  comm_eq i j := by
    have h := congrArg Neg.neg (M.comm_eq j i)
    rw [neg_sub] at h
    rw [h]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      ext y x
      simp only [Matrix.neg_apply, Matrix.diagonal_apply]
      split_ifs with hxy
      · rw [soOddCoroot_neg_of_even r i (M.wt y) (M.wt_even y i), qInt_neg]
      · simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  e_serre0 := M.f_serre0
  f_serre0 := M.e_serre0
  e_serre1 := M.f_serre1
  f_serre1 := M.e_serre1
  e_serre2 := M.f_serre2
  f_serre2 := M.e_serre2

@[simp] lemma SoOddQMod.neg_wt (M : SoOddQMod r R s ι) (x : ι) : M.neg.wt x = -M.wt x := rfl

@[simp] lemma SoOddQMod.neg_eOp (M : SoOddQMod r R s ι) (i : Fin r) : M.neg.eOp i = M.fOp i := rfl

@[simp] lemma SoOddQMod.neg_fOp (M : SoOddQMod r R s ι) (i : Fin r) : M.neg.fOp i = M.eOp i := rfl

@[simp]
lemma SoOddQMod.neg_kOp (M : SoOddQMod r R s ι) (i : Fin r) : M.neg.kOp i = M.kInvOp i := by
  ext y x; rw [SoOddQMod.kOp_apply, SoOddQMod.kInvOp_apply]; simp

@[simp]
lemma SoOddQMod.neg_kInvOp (M : SoOddQMod r R s ι) (i : Fin r) : M.neg.kInvOp i = M.kOp i := by
  ext y x; rw [SoOddQMod.kInvOp_apply, SoOddQMod.kOp_apply]; simp

/-- Functorial action of `SoOddQMod.neg` on intertwiners (same underlying matrix). -/
def SoOddQHom.negMod {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ} (f : SoOddQHom M N) :
    SoOddQHom M.neg N.neg where
  toMatrix := f.toMatrix
  wt_eq y x h := by simp [f.wt_eq y x h]
  comm_e := f.comm_f
  comm_f := f.comm_e

@[simp]
lemma SoOddQHom.negMod_toMatrix {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) : f.negMod.toMatrix = f.toMatrix := rfl

/-- Canonical flip isomorphism $(M^{\mathrm{neg}} \otimes N^{\mathrm{neg}})^{\mathrm{neg}}
\xrightarrow{\sim} N \otimes M$. -/
def tensorNegFlipIso (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    SoOddQHom (M.neg.tensor N.neg).neg (N.tensor M) :=
  SoOddQHom.ofEquiv (Equiv.prodComm ι κ)
    (fun p ↦ by
      simp only [SoOddQMod.tensor_wt, SoOddQMod.neg_wt, Equiv.prodComm_apply,
        Prod.fst_swap, Prod.snd_swap]
      abel)
    (fun i y x ↦ by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, SoOddQMod.neg_eOp,
        SoOddQMod.tensor_eOp_apply, SoOddQMod.tensor_fOp_apply, SoOddQMod.neg_fOp,
        SoOddQMod.neg_kInvOp]
      ring)
    (fun i y x ↦ by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, SoOddQMod.neg_fOp,
        SoOddQMod.tensor_fOp_apply, SoOddQMod.tensor_eOp_apply, SoOddQMod.neg_eOp,
        SoOddQMod.neg_kOp]
      ring)

/-- Inverse flip isomorphism $N \otimes M \xrightarrow{\sim}
(M^{\mathrm{neg}} \otimes N^{\mathrm{neg}})^{\mathrm{neg}}$. -/
def tensorNegFlipIsoInv (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    SoOddQHom (N.tensor M) (M.neg.tensor N.neg).neg :=
  SoOddQHom.ofEquiv (Equiv.prodComm κ ι)
    (fun p ↦ by
      simp only [SoOddQMod.tensor_wt, SoOddQMod.neg_wt, Equiv.prodComm_apply,
        Prod.fst_swap, Prod.snd_swap]
      abel)
    (fun i y x ↦ by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, SoOddQMod.neg_eOp,
        SoOddQMod.tensor_fOp_apply, SoOddQMod.tensor_eOp_apply, SoOddQMod.neg_fOp,
        SoOddQMod.neg_kInvOp]
      ring)
    (fun i y x ↦ by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, SoOddQMod.neg_fOp,
        SoOddQMod.tensor_eOp_apply, SoOddQMod.tensor_fOp_apply, SoOddQMod.neg_eOp,
        SoOddQMod.neg_kOp]
      ring)

@[simp]
lemma tensorNegFlipIso_toMatrix (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ)
    (y : κ × ι) (x : ι × κ) :
    (tensorNegFlipIso M N).toMatrix y x = if y = (x.2, x.1) then 1 else 0 := rfl

@[simp]
lemma tensorNegFlipIsoInv_toMatrix (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ)
    (y : ι × κ) (x : κ × ι) :
    (tensorNegFlipIsoInv M N).toMatrix y x = if y = (x.2, x.1) then 1 else 0 := rfl

@[simp]
lemma tensorNegFlipIso_comp_inv (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    (tensorNegFlipIso M N).comp (tensorNegFlipIsoInv M N) = SoOddQHom.id (N.tensor M) :=
  ofEquiv_comp_inv (Equiv.prodComm ι κ) (Equiv.prodComm κ ι) (fun _ ↦ rfl) _ _ _ _ _ _

@[simp]
lemma tensorNegFlipIsoInv_comp (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    (tensorNegFlipIsoInv M N).comp (tensorNegFlipIso M N) =
      SoOddQHom.id (M.neg.tensor N.neg).neg :=
  ofEquiv_comp_inv (Equiv.prodComm κ ι) (Equiv.prodComm ι κ) (fun _ ↦ rfl) _ _ _ _ _ _

end ModNeg

lemma spinorE_not (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) (y x : Fin r → Bool) :
    spinorE r R i (spinorNotEquiv r y) (spinorNotEquiv r x) = spinorF r R i y x := by
  by_cases hi : i.1 + 1 < r
  · rw [spinorE_apply_lt r R i hi, spinorF_apply_lt r R i hi]
    simp only [spinorNotEquiv_apply, Bool.not_eq_false', Bool.not_eq_true',
      ← spinorNot_swap, (spinorNotEquiv r).injective.eq_iff]
  · rw [spinorE_apply_last r R i hi, spinorF_apply_last r R i hi]
    simp only [spinorNotEquiv_apply, Bool.not_eq_false',
      ← spinorNot_flip, (spinorNotEquiv r).injective.eq_iff]

lemma spinorF_not (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) (y x : Fin r → Bool) :
    spinorF r R i (spinorNotEquiv r y) (spinorNotEquiv r x) = spinorE r R i y x := by
  by_cases hi : i.1 + 1 < r
  · rw [spinorF_apply_lt r R i hi, spinorE_apply_lt r R i hi]
    simp only [spinorNotEquiv_apply, Bool.not_eq_false', Bool.not_eq_true',
      ← spinorNot_swap, (spinorNotEquiv r).injective.eq_iff]
  · rw [spinorF_apply_last r R i hi, spinorE_apply_last r R i hi]
    simp only [spinorNotEquiv_apply, Bool.not_eq_true',
      ← spinorNot_flip, (spinorNotEquiv r).injective.eq_iff]

/-- Canonical isomorphism $S^{\mathrm{neg}} \xrightarrow{\sim} S$
sending $e_b \mapsto e_{\neg b}$. -/
def spinorNegIso (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQHom (SoOddQMod.spinor r R s).neg (SoOddQMod.spinor r R s) :=
  SoOddQHom.ofEquiv (spinorNotEquiv r)
    (fun b ↦ spinorWt_not r b)
    (fun i y x ↦ spinorE_not r R i y x)
    (fun i y x ↦ spinorF_not r R i y x)

/-- Inverse isomorphism $S \xrightarrow{\sim} S^{\mathrm{neg}}$
sending $e_b \mapsto e_{\neg b}$. -/
def spinorNegIsoInv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQHom (SoOddQMod.spinor r R s) (SoOddQMod.spinor r R s).neg :=
  SoOddQHom.ofEquiv (spinorNotEquiv r)
    (fun b ↦ by simp [spinorWt_not])
    (fun i y x ↦ spinorF_not r R i y x)
    (fun i y x ↦ spinorE_not r R i y x)

@[simp]
lemma spinorNegIso_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (y x : Fin r → Bool) :
    (spinorNegIso r R s).toMatrix y x = if y = spinorNotEquiv r x then 1 else 0 := rfl

@[simp]
lemma spinorNegIsoInv_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (y x : Fin r → Bool) :
    (spinorNegIsoInv r R s).toMatrix y x = if y = spinorNotEquiv r x then 1 else 0 := rfl

@[simp]
lemma spinorNegIso_comp_inv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (spinorNegIso r R s).comp (spinorNegIsoInv r R s) =
      SoOddQHom.id (SoOddQMod.spinor r R s) :=
  ofEquiv_comp_inv (spinorNotEquiv r) (spinorNotEquiv r) (spinorNotEquiv r).left_inv _ _ _ _ _ _

@[simp]
lemma spinorNegIsoInv_comp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (spinorNegIsoInv r R s).comp (spinorNegIso r R s) =
      SoOddQHom.id (SoOddQMod.spinor r R s).neg :=
  ofEquiv_comp_inv (spinorNotEquiv r) (spinorNotEquiv r) (spinorNotEquiv r).left_inv _ _ _ _ _ _

end NegInvolution

/-! ### 2. Monoidal Coherence Intertwiners -/

section MonoidalCoherence

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype μ] [DecidableEq μ]

/-- Associator intertwiner $(L \otimes M) \otimes N \xrightarrow{\sim} L \otimes (M \otimes N)$. -/
def SoOddQHom.tensorAssoc (L : SoOddQMod r R s ι) (M : SoOddQMod r R s κ)
    (N : SoOddQMod r R s μ) : SoOddQHom ((L.tensor M).tensor N) (L.tensor (M.tensor N)) :=
  SoOddQHom.ofEquiv (Equiv.prodAssoc ι κ μ)
    (fun p ↦ by simp only [SoOddQMod.tensor_wt, Equiv.prodAssoc_apply]; abel)
    (fun i y x ↦ by
      simp only [Equiv.prodAssoc_apply, SoOddQMod.tensor_eOp_apply, SoOddQMod.tensor_kOp_apply]
      by_cases h1 : y.1.1 = x.1.1 <;> by_cases h2 : y.1.2 = x.1.2 <;>
        simp [Prod.ext_iff, h1, h2] <;> ring)
    (fun i y x ↦ by
      simp only [Equiv.prodAssoc_apply, SoOddQMod.tensor_fOp_apply, SoOddQMod.tensor_kInvOp_apply,
        Prod.mk.injEq]
      by_cases h2 : y.1.2 = x.1.2 <;> by_cases h3 : y.2 = x.2 <;>
        simp [h2, h3] <;> ring)

/-- Inverse associator $L \otimes (M \otimes N) \xrightarrow{\sim} (L \otimes M) \otimes N$. -/
def SoOddQHom.tensorAssocInv (L : SoOddQMod r R s ι) (M : SoOddQMod r R s κ)
    (N : SoOddQMod r R s μ) : SoOddQHom (L.tensor (M.tensor N)) ((L.tensor M).tensor N) :=
  SoOddQHom.ofEquiv (Equiv.prodAssoc ι κ μ).symm
    (fun p ↦ by simp only [SoOddQMod.tensor_wt, Equiv.prodAssoc_symm_apply]; abel)
    (fun i y x ↦ by
      simp only [Equiv.prodAssoc_symm_apply, SoOddQMod.tensor_eOp_apply, SoOddQMod.tensor_kOp_apply,
        Prod.mk.injEq]
      by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2.1 = x.2.1 <;>
        simp [h1, h2] <;> ring)
    (fun i y x ↦ by
      simp only [Equiv.prodAssoc_symm_apply, SoOddQMod.tensor_fOp_apply,
        SoOddQMod.tensor_kInvOp_apply]
      by_cases h2 : y.2.1 = x.2.1 <;> by_cases h3 : y.2.2 = x.2.2 <;>
        simp [Prod.ext_iff, h2, h3] <;> ring)

@[simp]
lemma SoOddQHom.tensorAssoc_toMatrix (L : SoOddQMod r R s ι) (M : SoOddQMod r R s κ)
    (N : SoOddQMod r R s μ) (y : ι × (κ × μ)) (x : (ι × κ) × μ) :
    (tensorAssoc L M N).toMatrix y x = if y = (x.1.1, (x.1.2, x.2)) then 1 else 0 := rfl

@[simp]
lemma SoOddQHom.tensorAssocInv_toMatrix (L : SoOddQMod r R s ι) (M : SoOddQMod r R s κ)
    (N : SoOddQMod r R s μ) (y : (ι × κ) × μ) (x : ι × (κ × μ)) :
    (tensorAssocInv L M N).toMatrix y x = if y = ((x.1, x.2.1), x.2.2) then 1 else 0 := rfl

@[simp]
lemma SoOddQHom.tensorAssoc_comp_inv (L : SoOddQMod r R s ι) (M : SoOddQMod r R s κ)
    (N : SoOddQMod r R s μ) :
    (tensorAssoc L M N).comp (tensorAssocInv L M N) = id (L.tensor (M.tensor N)) :=
  ofEquiv_comp_inv (Equiv.prodAssoc ι κ μ) (Equiv.prodAssoc ι κ μ).symm (fun _ ↦ rfl) _ _ _ _ _ _

@[simp]
lemma SoOddQHom.tensorAssocInv_comp (L : SoOddQMod r R s ι) (M : SoOddQMod r R s κ)
    (N : SoOddQMod r R s μ) :
    (tensorAssocInv L M N).comp (tensorAssoc L M N) = id ((L.tensor M).tensor N) :=
  ofEquiv_comp_inv (Equiv.prodAssoc ι κ μ).symm (Equiv.prodAssoc ι κ μ) (fun _ ↦ rfl) _ _ _ _ _ _

/-- Left unitor $\mathbf{1} \otimes M \xrightarrow{\sim} M$. -/
def SoOddQHom.tensorOneLeft (M : SoOddQMod r R s ι) :
    SoOddQHom ((SoOddQMod.trivial r R s).tensor M) M :=
  SoOddQHom.ofEquiv (Equiv.punitProd ι)
    (fun p ↦ by simp)
    (fun i y x ↦ by
      rw [SoOddQMod.tensor_eOp_apply, SoOddQMod.trivial_eOp]
      simp [Subsingleton.elim y.1 x.1])
    (fun i y x ↦ by
      rw [SoOddQMod.tensor_fOp_apply, SoOddQMod.trivial_fOp, SoOddQMod.trivial_kInvOp]
      simp)

/-- Inverse left unitor $M \xrightarrow{\sim} \mathbf{1} \otimes M$. -/
def SoOddQHom.tensorOneLeftInv (M : SoOddQMod r R s ι) :
    SoOddQHom M ((SoOddQMod.trivial r R s).tensor M) :=
  SoOddQHom.ofEquiv (Equiv.punitProd ι).symm
    (fun x ↦ by simp)
    (fun i y x ↦ by
      rw [SoOddQMod.tensor_eOp_apply, SoOddQMod.trivial_eOp]; simp)
    (fun i y x ↦ by
      rw [SoOddQMod.tensor_fOp_apply, SoOddQMod.trivial_fOp, SoOddQMod.trivial_kInvOp]; simp)

@[simp]
lemma SoOddQHom.tensorOneLeft_toMatrix (M : SoOddQMod r R s ι) (y : ι) (x : PUnit.{1} × ι) :
    (tensorOneLeft M).toMatrix y x = if y = x.2 then 1 else 0 := rfl

@[simp]
lemma SoOddQHom.tensorOneLeftInv_toMatrix (M : SoOddQMod r R s ι) (y : PUnit.{1} × ι) (x : ι) :
    (tensorOneLeftInv M).toMatrix y x = if y = (PUnit.unit, x) then 1 else 0 := rfl

@[simp]
lemma SoOddQHom.tensorOneLeft_comp_inv (M : SoOddQMod r R s ι) :
    (tensorOneLeft M).comp (tensorOneLeftInv M) = id M :=
  ofEquiv_comp_inv (Equiv.punitProd ι) (Equiv.punitProd ι).symm (fun _ ↦ rfl) _ _ _ _ _ _

@[simp]
lemma SoOddQHom.tensorOneLeftInv_comp (M : SoOddQMod r R s ι) :
    (tensorOneLeftInv M).comp (tensorOneLeft M) = id ((SoOddQMod.trivial r R s).tensor M) :=
  ofEquiv_comp_inv (Equiv.punitProd ι).symm (Equiv.punitProd ι)
    (fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl) _ _ _ _ _ _

/-- Right unitor $M \otimes \mathbf{1} \xrightarrow{\sim} M$. -/
def SoOddQHom.tensorOneRight (M : SoOddQMod r R s ι) :
    SoOddQHom (M.tensor (SoOddQMod.trivial r R s)) M :=
  SoOddQHom.ofEquiv (Equiv.prodPUnit ι)
    (fun p ↦ by simp)
    (fun i y x ↦ by
      rw [SoOddQMod.tensor_eOp_apply, SoOddQMod.trivial_eOp, SoOddQMod.trivial_kOp]; simp)
    (fun i y x ↦ by
      rw [SoOddQMod.tensor_fOp_apply, SoOddQMod.trivial_fOp]
      simp [Subsingleton.elim y.2 x.2])

/-- Inverse right unitor $M \xrightarrow{\sim} M \otimes \mathbf{1}$. -/
def SoOddQHom.tensorOneRightInv (M : SoOddQMod r R s ι) :
    SoOddQHom M (M.tensor (SoOddQMod.trivial r R s)) :=
  SoOddQHom.ofEquiv (Equiv.prodPUnit ι).symm
    (fun x ↦ by simp)
    (fun i y x ↦ by
      rw [SoOddQMod.tensor_eOp_apply, SoOddQMod.trivial_eOp, SoOddQMod.trivial_kOp]; simp)
    (fun i y x ↦ by
      rw [SoOddQMod.tensor_fOp_apply, SoOddQMod.trivial_fOp]; simp)

@[simp]
lemma SoOddQHom.tensorOneRight_toMatrix (M : SoOddQMod r R s ι) (y : ι) (x : ι × PUnit.{1}) :
    (tensorOneRight M).toMatrix y x = if y = x.1 then 1 else 0 := rfl

@[simp]
lemma SoOddQHom.tensorOneRightInv_toMatrix (M : SoOddQMod r R s ι) (y : ι × PUnit.{1}) (x : ι) :
    (tensorOneRightInv M).toMatrix y x = if y = (x, PUnit.unit) then 1 else 0 := rfl

@[simp]
lemma SoOddQHom.tensorOneRight_comp_inv (M : SoOddQMod r R s ι) :
    (tensorOneRight M).comp (tensorOneRightInv M) = id M :=
  ofEquiv_comp_inv (Equiv.prodPUnit ι) (Equiv.prodPUnit ι).symm (fun _ ↦ rfl) _ _ _ _ _ _

@[simp]
lemma SoOddQHom.tensorOneRightInv_comp (M : SoOddQMod r R s ι) :
    (tensorOneRightInv M).comp (tensorOneRight M) = id (M.tensor (SoOddQMod.trivial r R s)) :=
  ofEquiv_comp_inv (Equiv.prodPUnit ι).symm (Equiv.prodPUnit ι)
    (fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)) _ _ _ _ _ _

end MonoidalCoherence

/-! ### 3. Spinor Tensor Powers `SoOddQMod.spinorPow` -/

section SpinorPowers

/-- Equivalence splitting `Fin (n + 1) → α` into `(Fin n → α) × α` via the last coordinate. -/
def finSnocEquiv (n : ℕ) (α : Type) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun f := (fun j ↦ f j.castSucc, f (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
  right_inv p := by
    ext j <;> simp

@[simp]
lemma finSnocEquiv_apply (n : ℕ) (α : Type) (f : Fin (n + 1) → α) :
    finSnocEquiv n α f = (fun j ↦ f j.castSucc, f (Fin.last n)) := rfl

@[simp]
lemma finSnocEquiv_symm_apply (n : ℕ) (α : Type) (p : (Fin n → α) × α) :
    (finSnocEquiv n α).symm p = Fin.snoc p.1 p.2 := rfl

/-- Equivalence concatenating `(Fin a → α) × (Fin b → α)` into `Fin (a + b) → α`. -/
def finAppendEquiv (a b : ℕ) (α : Type) : (Fin a → α) × (Fin b → α) ≃ (Fin (a + b) → α) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun j ↦ f (Fin.castAdd b j), fun j ↦ f (Fin.natAdd a j))
  left_inv p := by
    ext j
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv f := by
    ext j
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp [Fin.append_left]
    · simp [Fin.append_right]

@[simp]
lemma finAppendEquiv_apply (a b : ℕ) (α : Type) (p : (Fin a → α) × (Fin b → α)) :
    finAppendEquiv a b α p = Fin.append p.1 p.2 := rfl

@[simp]
lemma finAppendEquiv_symm_apply (a b : ℕ) (α : Type) (f : Fin (a + b) → α) :
    (finAppendEquiv a b α).symm f =
      (fun j ↦ f (Fin.castAdd b j), fun j ↦ f (Fin.natAdd a j)) := rfl

/-- The $n$-th tensor power $S^{\otimes n}$ of the spinor module, with canonical basis
`Fin n → Fin r → Bool`. -/
def SoOddQMod.spinorPow (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (n : ℕ) → SoOddQMod r R s (Fin n → Fin r → Bool)
  | 0 => (SoOddQMod.trivial r R s).ofEquiv (Equiv.equivPUnit (Fin 0 → Fin r → Bool))
  | n + 1 =>
    ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s)).ofEquiv
      (finSnocEquiv n (Fin r → Bool))

lemma SoOddQMod.spinorPow_wt (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    ∀ (n : ℕ) (f : Fin n → Fin r → Bool),
      (SoOddQMod.spinorPow r R s n).wt f = ∑ j : Fin n, spinorWt r (f j)
  | 0, _ => by ext a; rfl
  | n + 1, f => by
    simp only [SoOddQMod.spinorPow, SoOddQMod.ofEquiv_wt, finSnocEquiv_apply,
      SoOddQMod.tensor_wt, SoOddQMod.spinor_wt]
    rw [spinorPow_wt r R s n (fun j ↦ f j.castSucc), Fin.sum_univ_castSucc]

lemma SoOddQMod.spinorPow_zero_eOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : Fin r) :
    (SoOddQMod.spinorPow r R s 0).eOp i = 0 := by
  ext y x; rfl

lemma SoOddQMod.spinorPow_zero_fOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : Fin r) :
    (SoOddQMod.spinorPow r R s 0).fOp i = 0 := by
  ext y x; rfl

lemma SoOddQMod.spinorPow_succ_eOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) (i : Fin r)
    (y x : Fin (n + 1) → Fin r → Bool) :
    (SoOddQMod.spinorPow r R s (n + 1)).eOp i y x =
      (SoOddQMod.spinorPow r R s n).eOp i (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc) *
        (SoOddQMod.spinor r R s).kOp i (y (Fin.last n)) (x (Fin.last n)) +
      (if (fun j : Fin n ↦ y j.castSucc) = (fun j : Fin n ↦ x j.castSucc) then 1 else 0) *
        spinorE r R i (y (Fin.last n)) (x (Fin.last n)) := by
  simp only [SoOddQMod.spinorPow, SoOddQMod.ofEquiv_eOp, Matrix.submatrix_apply,
    finSnocEquiv_apply, SoOddQMod.tensor_eOp_apply, SoOddQMod.spinor_eOp]

lemma SoOddQMod.spinorPow_succ_fOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) (i : Fin r)
    (y x : Fin (n + 1) → Fin r → Bool) :
    (SoOddQMod.spinorPow r R s (n + 1)).fOp i y x =
      (SoOddQMod.spinorPow r R s n).fOp i (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc) *
        (if y (Fin.last n) = x (Fin.last n) then 1 else 0) +
      (SoOddQMod.spinorPow r R s n).kInvOp i (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc) *
        spinorF r R i (y (Fin.last n)) (x (Fin.last n)) := by
  simp only [SoOddQMod.spinorPow, SoOddQMod.ofEquiv_fOp, Matrix.submatrix_apply,
    finSnocEquiv_apply, SoOddQMod.tensor_fOp_apply, SoOddQMod.spinor_fOp]

private lemma finSnoc_append_snoc {a b : ℕ} {α : Type} (u : Fin a → α) (v : Fin b → α) (x : α) :
    finSnocEquiv (a + b) α (finAppendEquiv a (b + 1) α (u, Fin.snoc v x)) =
      (finAppendEquiv a b α (u, v), x) := by
  ext j
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp only [finSnocEquiv_apply, finAppendEquiv_apply]
      have h1 : (Fin.castAdd b k).castSucc = Fin.castAdd (b + 1) k := rfl
      rw [h1, Fin.append_left, Fin.append_left]
    · simp only [finSnocEquiv_apply, finAppendEquiv_apply]
      have h1 : (Fin.natAdd a k).castSucc = Fin.natAdd a k.castSucc := by ext; simp
      rw [h1, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
  · simp only [finSnocEquiv_apply, finAppendEquiv_apply]
    have h1 : Fin.last (a + b) = Fin.natAdd a (Fin.last b) := by ext; simp
    rw [h1, Fin.append_right, Fin.snoc_last]

private lemma finAppend_snoc_castSucc {a b : ℕ} {α : Type} (u : Fin a → α) (v : Fin b → α)
    (x : α) :
    (fun j : Fin (a + b) ↦ finAppendEquiv a (b + 1) α (u, Fin.snoc v x) j.castSucc) =
      finAppendEquiv a b α (u, v) := by
  simpa using congrArg (fun p ↦ p.1) (finSnoc_append_snoc u v x)

private lemma finAppend_snoc_last {a b : ℕ} {α : Type} (u : Fin a → α) (v : Fin b → α) (x : α) :
    finAppendEquiv a (b + 1) α (u, Fin.snoc v x) (Fin.last (a + b)) = x := by
  simpa using congrArg (fun p ↦ p.2) (finSnoc_append_snoc u v x)

lemma spinorPow_append_wt (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ)
    (p : (Fin a → Fin r → Bool) × (Fin b → Fin r → Bool)) :
    (SoOddQMod.spinorPow r R s (a + b)).wt (finAppendEquiv a b _ p) =
      (SoOddQMod.spinorPow r R s a).wt p.1 + (SoOddQMod.spinorPow r R s b).wt p.2 := by
  rw [SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_left]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_right]

private lemma spinorPow_append_zero_eq {a : ℕ} {α : Type} (p : (Fin a → α) × (Fin 0 → α)) :
    finAppendEquiv a 0 α p = p.1 := by
  ext j
  simp only [finAppendEquiv_apply]
  have hj : j = Fin.castAdd 0 j := by ext; rfl
  conv_lhs => rw [hj]
  exact Fin.append_left p.1 p.2 j

lemma spinorPow_append_eOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ) :
    ∀ (b : ℕ) (i : Fin r)
      (y x : (Fin a → Fin r → Bool) × (Fin b → Fin r → Bool)),
      (SoOddQMod.spinorPow r R s (a + b)).eOp i
          (finAppendEquiv a b _ y) (finAppendEquiv a b _ x) =
        ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b)).eOp i y x
  | 0, i, y, x => by
    rw [spinorPow_append_zero_eq, spinorPow_append_zero_eq, SoOddQMod.tensor_eOp_apply,
      SoOddQMod.spinorPow_zero_eOp]
    have h0k : (SoOddQMod.spinorPow r R s 0).kOp i y.2 x.2 = 1 := by
      rw [SoOddQMod.kOp_apply, SoOddQMod.spinorPow_wt]
      simp [Subsingleton.elim y.2 x.2]
    simp [h0k]
  | b + 1, i, ⟨y1, y2⟩, ⟨x1, x2⟩ => by
    obtain ⟨yv, yb, rfl⟩ : ∃ yv yb, y2 = Fin.snoc yv yb :=
      ⟨fun j ↦ y2 j.castSucc, y2 (Fin.last b), ((finSnocEquiv b _).left_inv y2).symm⟩
    obtain ⟨xv, xb, rfl⟩ : ∃ xv xb, x2 = Fin.snoc xv xb :=
      ⟨fun j ↦ x2 j.castSucc, x2 (Fin.last b), ((finSnocEquiv b _).left_inv x2).symm⟩
    refine Eq.trans (SoOddQMod.spinorPow_succ_eOp r R s (a + b) i _ _) ?_
    rw [finAppend_snoc_castSucc, finAppend_snoc_last, finAppend_snoc_castSucc, finAppend_snoc_last,
      spinorPow_append_eOp r R s a b i (y1, yv) (x1, xv),
      SoOddQMod.tensor_eOp_apply, SoOddQMod.tensor_eOp_apply]
    simp only [(finAppendEquiv a b _).injective.eq_iff, Prod.mk.injEq]
    have hsnoc_eq : (Fin.snoc yv yb : Fin (b + 1) → Fin r → Bool) = Fin.snoc xv xb ↔
        yv = xv ∧ yb = xb := by
      simp
    have hke : (SoOddQMod.spinorPow r R s (b + 1)).kOp i (Fin.snoc yv yb) (Fin.snoc xv xb) =
        (SoOddQMod.spinorPow r R s b).kOp i yv xv * (SoOddQMod.spinor r R s).kOp i yb xb := by
      rw [SoOddQMod.kOp_apply, SoOddQMod.kOp_apply, SoOddQMod.kOp_apply]
      simp only [hsnoc_eq]
      by_cases h1 : yv = xv <;> by_cases h2 : yb = xb
      · subst h1; subst h2
        simp only [and_self, ↓reduceIte]
        have hwt : (SoOddQMod.spinorPow r R s (b + 1)).wt (Fin.snoc yv yb) =
            (SoOddQMod.spinorPow r R s b).wt yv + spinorWt r yb := by
          rw [SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt, Fin.sum_univ_castSucc]
          simp
        rw [hwt, SoOddQMod.spinor_wt, soOddKExp_add, zpow_add, Units.val_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have he2 : (SoOddQMod.spinorPow r R s (b + 1)).eOp i (Fin.snoc yv yb) (Fin.snoc xv xb) =
        (SoOddQMod.spinorPow r R s b).eOp i yv xv * (SoOddQMod.spinor r R s).kOp i yb xb +
          (if yv = xv then 1 else 0) * spinorE r R i yb xb := by
      rw [SoOddQMod.spinorPow_succ_eOp]; simp
    rw [hke, he2]
    by_cases h1 : y1 = x1 <;> by_cases h2 : yv = xv <;> simp [h1, h2] <;> ring

lemma spinorPow_append_fOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ) :
    ∀ (b : ℕ) (i : Fin r)
      (y x : (Fin a → Fin r → Bool) × (Fin b → Fin r → Bool)),
      (SoOddQMod.spinorPow r R s (a + b)).fOp i
          (finAppendEquiv a b _ y) (finAppendEquiv a b _ x) =
        ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b)).fOp i y x
  | 0, i, y, x => by
    rw [spinorPow_append_zero_eq, spinorPow_append_zero_eq, SoOddQMod.tensor_fOp_apply,
      SoOddQMod.spinorPow_zero_fOp]
    simp [Subsingleton.elim y.2 x.2]
  | b + 1, i, ⟨y1, y2⟩, ⟨x1, x2⟩ => by
    obtain ⟨yv, yb, rfl⟩ : ∃ yv yb, y2 = Fin.snoc yv yb :=
      ⟨fun j ↦ y2 j.castSucc, y2 (Fin.last b), ((finSnocEquiv b _).left_inv y2).symm⟩
    obtain ⟨xv, xb, rfl⟩ : ∃ xv xb, x2 = Fin.snoc xv xb :=
      ⟨fun j ↦ x2 j.castSucc, x2 (Fin.last b), ((finSnocEquiv b _).left_inv x2).symm⟩
    refine Eq.trans (SoOddQMod.spinorPow_succ_fOp r R s (a + b) i _ _) ?_
    rw [finAppend_snoc_castSucc, finAppend_snoc_last, finAppend_snoc_castSucc, finAppend_snoc_last,
      spinorPow_append_fOp r R s a b i (y1, yv) (x1, xv),
      SoOddQMod.tensor_fOp_apply, SoOddQMod.tensor_fOp_apply]
    have hki : (SoOddQMod.spinorPow r R s (a + b)).kInvOp i
          (finAppendEquiv a b _ (y1, yv)) (finAppendEquiv a b _ (x1, xv)) =
        (SoOddQMod.spinorPow r R s a).kInvOp i y1 x1 *
          (SoOddQMod.spinorPow r R s b).kInvOp i yv xv := by
      rw [SoOddQMod.kInvOp_apply, SoOddQMod.kInvOp_apply, SoOddQMod.kInvOp_apply]
      simp only [(finAppendEquiv a b _).injective.eq_iff, Prod.mk.injEq]
      by_cases h1 : y1 = x1 <;> by_cases h2 : yv = xv
      · subst h1; subst h2
        simp only [and_self, ↓reduceIte]
        rw [spinorPow_append_wt, soOddKExp_add, neg_add, zpow_add, Units.val_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hf2 : (SoOddQMod.spinorPow r R s (b + 1)).fOp i (Fin.snoc yv yb) (Fin.snoc xv xb) =
        (SoOddQMod.spinorPow r R s b).fOp i yv xv * (if yb = xb then 1 else 0) +
          (SoOddQMod.spinorPow r R s b).kInvOp i yv xv * spinorF r R i yb xb := by
      rw [SoOddQMod.spinorPow_succ_fOp]; simp
    have hsnoc_eq : (Fin.snoc yv yb : Fin (b + 1) → Fin r → Bool) = Fin.snoc xv xb ↔
        yv = xv ∧ yb = xb := by
      simp
    rw [hki, hf2]
    simp only [hsnoc_eq]
    by_cases h1 : yv = xv <;> by_cases h2 : yb = xb <;> simp [h1, h2] <;> ring

/-- Canonical multiplication isomorphism $S^{\otimes a} \otimes S^{\otimes b} \xrightarrow{\sim}
S^{\otimes(a+b)}$ given by `Fin.append`. -/
def spinorPowAddIso (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    SoOddQHom ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b))
      (SoOddQMod.spinorPow r R s (a + b)) :=
  SoOddQHom.ofEquiv (finAppendEquiv a b (Fin r → Bool))
    (spinorPow_append_wt r R s a b)
    (spinorPow_append_eOp r R s a b)
    (spinorPow_append_fOp r R s a b)

/-- Inverse multiplication isomorphism $S^{\otimes(a+b)} \xrightarrow{\sim}
S^{\otimes a} \otimes S^{\otimes b}$. -/
def spinorPowAddIsoInv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s (a + b))
      ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b)) :=
  SoOddQHom.ofEquiv (finAppendEquiv a b (Fin r → Bool)).symm
    (fun f ↦ by
      have h := spinorPow_append_wt r R s a b ((finAppendEquiv a b _).symm f)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm)
    (fun i y x ↦ by
      have h := spinorPow_append_eOp r R s a b i
        ((finAppendEquiv a b _).symm y) ((finAppendEquiv a b _).symm x)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h.symm)
    (fun i y x ↦ by
      have h := spinorPow_append_fOp r R s a b i
        ((finAppendEquiv a b _).symm y) ((finAppendEquiv a b _).symm x)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h.symm)

@[simp]
lemma spinorPowAddIso_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ)
    (y : Fin (a + b) → Fin r → Bool)
    (x : (Fin a → Fin r → Bool) × (Fin b → Fin r → Bool)) :
    (spinorPowAddIso r R s a b).toMatrix y x =
      if y = finAppendEquiv a b (Fin r → Bool) x then 1 else 0 := rfl

@[simp]
lemma spinorPowAddIsoInv_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ)
    (y : (Fin a → Fin r → Bool) × (Fin b → Fin r → Bool))
    (x : Fin (a + b) → Fin r → Bool) :
    (spinorPowAddIsoInv r R s a b).toMatrix y x =
      if y = (finAppendEquiv a b (Fin r → Bool)).symm x then 1 else 0 := rfl

@[simp]
lemma spinorPowAddIso_comp_inv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    (spinorPowAddIso r R s a b).comp (spinorPowAddIsoInv r R s a b) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s (a + b)) :=
  ofEquiv_comp_inv (finAppendEquiv a b _) (finAppendEquiv a b _).symm
    (finAppendEquiv a b _).apply_symm_apply _ _ _ _ _ _

@[simp]
lemma spinorPowAddIsoInv_comp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    (spinorPowAddIsoInv r R s a b).comp (spinorPowAddIso r R s a b) =
      SoOddQHom.id ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b)) :=
  ofEquiv_comp_inv (finAppendEquiv a b _).symm (finAppendEquiv a b _)
    (finAppendEquiv a b _).symm_apply_apply _ _ _ _ _ _

/-- Canonical cast isomorphism $S^{\otimes a} \xrightarrow{\sim} S^{\otimes b}$ for $a = b$. -/
def spinorPowCastIso (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) {a b : ℕ} (h : a = b) :
    SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s b) :=
  SoOddQHom.ofEquiv (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr h))
    (by subst h; intro f; rfl)
    (by subst h; intro i y x; rfl)
    (by subst h; intro i y x; rfl)

@[simp]
lemma spinorPowCastIso_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) {a b : ℕ} (h : a = b)
    (y : Fin b → Fin r → Bool) (x : Fin a → Fin r → Bool) :
    (spinorPowCastIso r R s h).toMatrix y x =
      if y = Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr h) x then 1 else 0 := rfl

@[simp]
lemma spinorPowCastIso_comp_symm (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) {a b : ℕ} (h : a = b) :
    (spinorPowCastIso r R s h).comp (spinorPowCastIso r R s h.symm) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s b) := by
  subst h
  ext y x
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Canonical identification $S^{\otimes 0} \xrightarrow{\sim} \mathbf{1}$. -/
def spinorPowZeroIso (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQHom (SoOddQMod.spinorPow r R s 0) (SoOddQMod.trivial r R s) :=
  SoOddQHom.ofEquiv (Equiv.equivPUnit (Fin 0 → Fin r → Bool))
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Inverse identification $\mathbf{1} \xrightarrow{\sim} S^{\otimes 0}$. -/
def spinorPowZeroIsoInv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQHom (SoOddQMod.trivial r R s) (SoOddQMod.spinorPow r R s 0) :=
  SoOddQHom.ofEquiv (Equiv.equivPUnit (Fin 0 → Fin r → Bool)).symm
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp]
lemma spinorPowZeroIso_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (u : PUnit.{1})
    (x : Fin 0 → Fin r → Bool) : (spinorPowZeroIso r R s).toMatrix u x = 1 := by
  change (if u = PUnit.unit then (1 : R) else 0) = 1
  simp

@[simp]
lemma spinorPowZeroIsoInv_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ)
    (y : Fin 0 → Fin r → Bool) (u : PUnit.{1}) :
    (spinorPowZeroIsoInv r R s).toMatrix y u = 1 := by
  have hy : y = (Equiv.equivPUnit (Fin 0 → Fin r → Bool)).symm u := Subsingleton.elim _ _
  change (if y = (Equiv.equivPUnit (Fin 0 → Fin r → Bool)).symm u then (1 : R) else 0) = 1
  simp [hy]

@[simp]
lemma spinorPowZeroIso_comp_inv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (spinorPowZeroIso r R s).comp (spinorPowZeroIsoInv r R s) =
      SoOddQHom.id (SoOddQMod.trivial r R s) :=
  ofEquiv_comp_inv (Equiv.equivPUnit _) (Equiv.equivPUnit _).symm
    (fun _ ↦ Subsingleton.elim _ _) _ _ _ _ _ _

@[simp]
lemma spinorPowZeroIsoInv_comp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (spinorPowZeroIsoInv r R s).comp (spinorPowZeroIso r R s) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s 0) :=
  ofEquiv_comp_inv (Equiv.equivPUnit _).symm (Equiv.equivPUnit _)
    (fun _ ↦ Subsingleton.elim _ _) _ _ _ _ _ _

/-- Canonical identification $S^{\otimes 1} \xrightarrow{\sim} S$. -/
def spinorPowOneIso (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQHom (SoOddQMod.spinorPow r R s 1) (SoOddQMod.spinor r R s) :=
  SoOddQHom.ofEquiv (Equiv.funUnique (Fin 1) (Fin r → Bool))
    (fun f ↦ by rw [SoOddQMod.spinorPow_wt]; simp)
    (fun i y x ↦ by
      rw [SoOddQMod.spinorPow_succ_eOp, SoOddQMod.spinorPow_zero_eOp]
      simp [Subsingleton.elim (fun j : Fin 0 ↦ y j.castSucc) (fun j : Fin 0 ↦ x j.castSucc)])
    (fun i y x ↦ by
      rw [SoOddQMod.spinorPow_succ_fOp, SoOddQMod.spinorPow_zero_fOp, SoOddQMod.kInvOp_apply,
        SoOddQMod.spinorPow_wt]
      simp [Subsingleton.elim (fun j : Fin 0 ↦ y j.castSucc) (fun j : Fin 0 ↦ x j.castSucc)])

/-- Inverse identification $S \xrightarrow{\sim} S^{\otimes 1}$. -/
def spinorPowOneIsoInv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQHom (SoOddQMod.spinor r R s) (SoOddQMod.spinorPow r R s 1) :=
  SoOddQHom.ofEquiv (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm
    (fun b ↦ by rw [SoOddQMod.spinorPow_wt]; simp)
    (fun i y x ↦ by
      rw [SoOddQMod.spinorPow_succ_eOp, SoOddQMod.spinorPow_zero_eOp]
      simp [Subsingleton.elim (fun _ : Fin 0 ↦ y) (fun _ : Fin 0 ↦ x)])
    (fun i y x ↦ by
      rw [SoOddQMod.spinorPow_succ_fOp, SoOddQMod.spinorPow_zero_fOp, SoOddQMod.kInvOp_apply,
        SoOddQMod.spinorPow_wt]
      simp [Subsingleton.elim (fun _ : Fin 0 ↦ y) (fun _ : Fin 0 ↦ x)])

@[simp]
lemma spinorPowOneIso_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (y : Fin r → Bool)
    (x : Fin 1 → Fin r → Bool) :
    (spinorPowOneIso r R s).toMatrix y x = if y = x 0 then 1 else 0 := rfl

@[simp]
lemma spinorPowOneIsoInv_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ)
    (y : Fin 1 → Fin r → Bool) (x : Fin r → Bool) :
    (spinorPowOneIsoInv r R s).toMatrix y x =
      if y = (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm x then 1 else 0 := rfl

@[simp]
lemma spinorPowOneIso_comp_inv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (spinorPowOneIso r R s).comp (spinorPowOneIsoInv r R s) =
      SoOddQHom.id (SoOddQMod.spinor r R s) :=
  ofEquiv_comp_inv (Equiv.funUnique _ _) (Equiv.funUnique _ _).symm (fun _ ↦ rfl) _ _ _ _ _ _

@[simp]
lemma spinorPowOneIsoInv_comp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (spinorPowOneIsoInv r R s).comp (spinorPowOneIso r R s) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s 1) :=
  ofEquiv_comp_inv (Equiv.funUnique _ _).symm (Equiv.funUnique _ _)
    (fun f ↦ by ext j; simp [Subsingleton.elim j 0]) _ _ _ _ _ _

private lemma ringHom_unit_zpow {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (s : Rˣ) (e : ℤ) :
    φ (((s ^ 2) ^ e : Rˣ) : R) = (((Units.map φ.toMonoidHom s ^ 2) ^ e : R'ˣ) : R') := by
  have h := Units.coe_map φ.toMonoidHom ((s ^ 2) ^ e)
  simp only [map_zpow, map_pow] at h
  exact h.symm

lemma spinorPow_eOp_map (r : ℕ) {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (s : Rˣ) : ∀ (n : ℕ) (i : Fin r),
      ((SoOddQMod.spinorPow r R s n).eOp i).map φ =
        (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) n).eOp i
  | 0, i => by
    ext y x
    rw [Matrix.map_apply, SoOddQMod.spinorPow_zero_eOp, SoOddQMod.spinorPow_zero_eOp]
    simp
  | n + 1, i => by
    ext y x
    rw [Matrix.map_apply, SoOddQMod.spinorPow_succ_eOp, SoOddQMod.spinorPow_succ_eOp,
      map_add, map_mul, map_mul]
    have ih := congrArg (fun A : Matrix _ _ R' ↦ A (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc))
      (spinorPow_eOp_map r φ s n i)
    have hse := congrArg (fun A : Matrix _ _ R' ↦ A (y (Fin.last n)) (x (Fin.last n)))
      (spinorE_map r φ i)
    simp only [Matrix.map_apply] at ih hse
    rw [ih, hse]
    congr 1
    · congr 1
      rw [SoOddQMod.kOp_apply, SoOddQMod.kOp_apply]
      split_ifs
      · exact ringHom_unit_zpow φ s _
      · exact map_zero φ
    · congr 1
      split_ifs <;> simp

lemma spinorPow_fOp_map (r : ℕ) {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (s : Rˣ) : ∀ (n : ℕ) (i : Fin r),
      ((SoOddQMod.spinorPow r R s n).fOp i).map φ =
        (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) n).fOp i
  | 0, i => by
    ext y x
    rw [Matrix.map_apply, SoOddQMod.spinorPow_zero_fOp, SoOddQMod.spinorPow_zero_fOp]
    simp
  | n + 1, i => by
    ext y x
    rw [Matrix.map_apply, SoOddQMod.spinorPow_succ_fOp, SoOddQMod.spinorPow_succ_fOp,
      map_add, map_mul, map_mul]
    have ih := congrArg (fun A : Matrix _ _ R' ↦ A (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc))
      (spinorPow_fOp_map r φ s n i)
    have hsf := congrArg (fun A : Matrix _ _ R' ↦ A (y (Fin.last n)) (x (Fin.last n)))
      (spinorF_map r φ i)
    simp only [Matrix.map_apply] at ih hsf
    rw [ih, hsf]
    congr 1
    · congr 1
      split_ifs <;> simp
    · congr 1
      rw [SoOddQMod.kInvOp_apply, SoOddQMod.kInvOp_apply,
        SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt]
      split_ifs
      · exact ringHom_unit_zpow φ s _
      · exact map_zero φ

/-- Base change of an intertwiner between spinor tensor powers along `φ : R →+* R'`. -/
def spinorPowHomMap {r : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {s : Rˣ}
    {m n : ℕ} (f : SoOddQHom (SoOddQMod.spinorPow r R s m) (SoOddQMod.spinorPow r R s n)) :
    SoOddQHom (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) m)
      (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) n) where
  toMatrix := f.toMatrix.map φ
  wt_eq y x h := by
    rw [SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt]
    have h0 : f.toMatrix y x ≠ 0 := fun hz ↦ h (by rw [Matrix.map_apply, hz, map_zero])
    have hw := f.wt_eq y x h0
    rwa [SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt] at hw
  comm_e i := by
    rw [← spinorPow_eOp_map r φ s m i, ← spinorPow_eOp_map r φ s n i,
      ← Matrix.map_mul, ← Matrix.map_mul, f.comm_e i]
  comm_f i := by
    rw [← spinorPow_fOp_map r φ s m i, ← spinorPow_fOp_map r φ s n i,
      ← Matrix.map_mul, ← Matrix.map_mul, f.comm_f i]

@[simp]
lemma spinorPowHomMap_toMatrix {r : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    {s : Rˣ} {m n : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s m) (SoOddQMod.spinorPow r R s n)) :
    (spinorPowHomMap φ f).toMatrix = f.toMatrix.map φ := rfl

end SpinorPowers

end CategoryTheory
