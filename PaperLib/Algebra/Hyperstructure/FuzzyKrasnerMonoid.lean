module

public import PaperLib.Algebra.Hyperstructure.FuzzyKrasnerQuotient

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Transporter Hyperideals, Derived Binary Monoids, and Prime Avoidance

This module constructs transporter $F$-hyperideals, the derived commutative multiplicative monoid
`(R, mul₂ e', e')`, natural-number power formulas, and prime avoidance for commutative Krasner
$F^{(m,n)}$-hyperrings on top of `PaperLib.Algebra.Hyperstructure.FuzzyKrasnerQuotient`:

1. **Transporter/colon $F$-hyperideals (`FHyperideal.colonAt`)**: coordinatewise transporter
   `I.colonAt x i := {z | mulVal (update x i z) ∈ I}`, membership characterization `mem_colonAt`,
   and containment `le_colonAt`.
2. **Derived binary multiplication & power calculus (`IsScalarFId.mul₂`, `IsScalarFId.powF`)**:
   associativity `mul₂_assoc`, commutativity `mul₂_comm`, scalar identity & zero absorption,
   coordinate extraction `mulVal_eq_mul₂_update`, absorption `mul₂_mulVal`, distributivity
   `mulVal_fun_mul₂`, and exact formulas `powF_le_n_eq_mulVal` ($s \le n$) and
   `powF_iterMulVal_eq` ($s = (k + 1)(n - 1) + 1$).
3. **Prime avoidance (`FHyperideal.prime_avoidance_one_nonprime`)**: binary prime extraction
   `IsPrime.mul₂_mem_or_mem` and prime avoidance with at most one non-prime hyperideal.

## Main declarations

- `FuzzyHyperstructure.FHyperideal.colonAt`, `FuzzyHyperstructure.FHyperideal.mem_colonAt`,
  `FuzzyHyperstructure.FHyperideal.le_colonAt`: transporter $F$-hyperideals.
- `FuzzyHyperstructure.IsScalarFId.mul₂`, `FuzzyHyperstructure.IsScalarFId.mul₂_assoc`,
  `FuzzyHyperstructure.IsScalarFId.mul₂_comm`, `FuzzyHyperstructure.IsScalarFId.mulVal_fun_mul₂`:
  derived binary commutative monoid calculus.
- `FuzzyHyperstructure.IsScalarFId.powF`, `FuzzyHyperstructure.IsScalarFId.powF_le_n_eq_mulVal`,
  `FuzzyHyperstructure.IsScalarFId.powF_iterMulVal_eq`: natural-number power laws.
- `FuzzyHyperstructure.FHyperideal.IsPrime.mul₂_mem_or_mem`,
  `FuzzyHyperstructure.FHyperideal.prime_avoidance_one_nonprime`: prime avoidance.
-/

public section

namespace FuzzyHyperstructure

open FuzzySet FuzzySet.LFuzzySet PaperLib.FuzzySet.LFuzzySet

private def cyclePerm (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun r := if hr : r.val + 1 < n then ⟨r.val + 1, hr⟩ else ⟨0, by omega⟩
  invFun r := if hr : r.val = 0 then ⟨n - 1, by omega⟩ else ⟨r.val - 1, by omega⟩
  left_inv r := by
    ext; dsimp
    by_cases h1 : r.val + 1 < n
    · simp [h1]
    · simp [h1]; omega
  right_inv r := by
    ext; dsimp
    by_cases h1 : r.val = 0
    · have hnot : ¬ (n - 1 + 1 < n) := by omega
      simp [h1, hnot]
    · have hlt : r.val - 1 + 1 < n := by have := r.isLt; omega
      simp [h1, hlt]; omega

private lemma cyclePerm_apply_lt {n : ℕ} (hn : 2 ≤ n) {r : Fin n} (hr : r.val < n - 1) :
    (cyclePerm n hn r).val = r.val + 1 := by
  have hlt : r.val + 1 < n := by omega
  simp [cyclePerm, hlt]

private lemma cyclePerm_apply_last {n : ℕ} (hn : 2 ≤ n) {r : Fin n} (hr : r.val = n - 1) :
    cyclePerm n hn r = ⟨0, by omega⟩ := by
  have hnot : ¬ (r.val + 1 < n) := by omega
  simp [cyclePerm, hnot]

namespace FHyperideal

section CommColon

variable {m n : ℕ} {R : Type*} [CommKrasnerFHyperring m n R]

private lemma mulVal_update_mulVal (x y : Fin n → R) (i j : Fin n) :
    FSemigroup.mulVal (Function.update x i (FSemigroup.mulVal y)) =
      FSemigroup.mulVal
        (Function.update y j (FSemigroup.mulVal (Function.update x i (y j)))) := by
  have hn := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  let i₀ : Fin n := ⟨0, by omega⟩
  let im : Fin n := ⟨n - 1, by omega⟩
  let σx : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let σy : Equiv.Perm (Fin n) := Equiv.swap i₀ j
  let x' : Fin n → R := x ∘ σx
  let y' : Fin n → R := y ∘ σy
  let τ : Equiv.Perm (Fin n) := cyclePerm n hn
  let a : Fin (2 * n - 1) → R := fun p ↦
    if hp : p.val < n - 1 then x' ⟨p.val + 1, by omega⟩
    else y' ⟨p.val - (n - 1), by have := p.isLt; omega⟩
  have hy'0 : y' i₀ = y j := by simp [y', σy, i₀]
  have hx'upd : Function.update x' i₀ (y j) = Function.update x i (y j) ∘ σx := by
    ext r
    by_cases hr : r = i₀
    · subst hr; simp [σx]
    · have hne : σx r ≠ i := fun h ↦ hr (σx.injective (by simpa [σx] using h))
      simp [x', Function.update_of_ne hr, Function.update_of_ne hne]
  have hinner0 : innerSlice i₀ a = Function.update x' i₀ (y j) ∘ τ := by
    ext r
    rw [innerSlice_def]
    by_cases hr : r.val < n - 1
    · have hp : i₀.val + r.val < n - 1 := by simpa [i₀] using hr
      have hτval : (τ r).val = r.val + 1 := cyclePerm_apply_lt hn hr
      have hτne : τ r ≠ i₀ := Fin.ne_of_val_ne (by simp [hτval, i₀])
      simp only [Function.comp_apply, Function.update_of_ne hτne, a, hp, ↓reduceDIte]
      have hsub : i₀.val + r.val + 1 = (τ r).val := by simp [i₀, hτval]
      simpa [x'] using congrArg x' (Fin.ext hsub)
    · have hreq : r.val = n - 1 := by have := r.isLt; omega
      have hp : ¬ (i₀.val + r.val < n - 1) := by simp [i₀]; omega
      have hτ0 : τ r = i₀ := cyclePerm_apply_last hn hreq
      have hsub : i₀.val + r.val - (n - 1) = 0 := by simp [i₀, hreq]
      simp only [Function.comp_apply, hτ0, Function.update_self, a, hp, ↓reduceDIte]
      have hyidx : (⟨i₀.val + r.val - (n - 1), by omega⟩ : Fin n) = i₀ := Fin.ext hsub
      rw [hyidx, hy'0]
  have hinnerm : innerSlice im a = y' := by
    ext r
    have hge : ¬ (im.val + r.val < n - 1) := by dsimp [im]; omega
    have hsub : im.val + r.val - (n - 1) = r.val := by dsimp [im]; omega
    simp only [innerSlice_def, a, hge, ↓reduceDIte]
    exact congrArg y' (Fin.ext hsub)
  have hL : (fun k : Fin n ↦
      if k < i₀ then a ⟨k.val, by have := k.isLt; have := i₀.isLt; omega⟩
      else if k = i₀ then FSemigroup.mulVal (innerSlice i₀ a)
      else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩) =
      Function.update y' i₀ (FSemigroup.mulVal (Function.update x i (y j))) := by
    ext k
    by_cases hk0 : k = i₀
    · subst hk0
      have hnot : ¬ i₀ < i₀ := lt_irrefl _
      simp only [hnot, ↓reduceIte, Function.update_self, hinner0,
        CommKrasnerFHyperring.mulVal_perm, hx'upd]
    · have hnot : ¬ k < i₀ := by change ¬ k.val < 0; omega
      have hp : ¬ (n - 1 + k.val < n - 1) := by omega
      have hksub : n - 1 + k.val - (n - 1) = k.val := by omega
      simp only [hnot, hk0, ↓reduceIte, Function.update_of_ne hk0, a, hp, ↓reduceDIte]
      exact congrArg y' (Fin.ext hksub)
  have hR : (fun k : Fin n ↦
      if k < im then a ⟨k.val, by have := k.isLt; have := im.isLt; omega⟩
      else if k = im then FSemigroup.mulVal (innerSlice im a)
      else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩) =
      Function.update x' i₀ (FSemigroup.mulVal y) ∘ τ := by
    ext k
    by_cases hkm : k < im
    · have hkv : k.val < n - 1 := hkm
      have hτval : (τ k).val = k.val + 1 := cyclePerm_apply_lt hn hkv
      have hτne : τ k ≠ i₀ := Fin.ne_of_val_ne (by simp [hτval, i₀])
      simp only [hkm, ↓reduceIte, Function.comp_apply, Function.update_of_ne hτne, a, hkv,
        ↓reduceDIte]
      exact congrArg x' (Fin.ext hτval.symm)
    · have hkeq : k = im :=
        Fin.ext (by change ¬ k.val < n - 1 at hkm; have := k.isLt; dsimp [im]; omega)
      subst hkeq
      have hnot : ¬ im < im := lt_irrefl _
      have hτ0 : τ im = i₀ := cyclePerm_apply_last hn rfl
      simp only [hnot, ↓reduceIte, Function.comp_apply, hτ0, Function.update_self, hinnerm, y']
      rw [CommKrasnerFHyperring.mulVal_perm]
  have hassoc := FSemigroup.mulVal_assoc i₀ im a
  rw [hL, hR, CommKrasnerFHyperring.mulVal_perm] at hassoc
  have hxupd' : Function.update x' i₀ (FSemigroup.mulVal y) =
      Function.update x i (FSemigroup.mulVal y) ∘ σx := by
    ext r
    by_cases hr : r = i₀
    · subst hr; simp [σx]
    · have hne : σx r ≠ i := fun h ↦ hr (σx.injective (by simpa [σx] using h))
      simp [x', Function.update_of_ne hr, Function.update_of_ne hne]
  have hyupd' : Function.update y' i₀ (FSemigroup.mulVal (Function.update x i (y j))) =
      Function.update y j (FSemigroup.mulVal (Function.update x i (y j))) ∘ σy := by
    ext r
    by_cases hr : r = i₀
    · subst hr; simp [σy]
    · have hne : σy r ≠ j := fun h ↦ hr (σy.injective (by simpa [σy] using h))
      simp [y', Function.update_of_ne hr, Function.update_of_ne hne]
  rw [hxupd', hyupd', CommKrasnerFHyperring.mulVal_perm,
    CommKrasnerFHyperring.mulVal_perm] at hassoc
  exact hassoc.symm

/-- Transporter (colon) $F$-hyperideal `I.colonAt x i := {z | mulVal (update x i z) ∈ I}`
in a commutative Krasner $F^{(m,n)}$-hyperring. -/
@[expose] def colonAt (I : FHyperideal m n R) (x : Fin n → R) (i : Fin n) :
    FHyperideal m n R :=
  ofBadd {z : R | FSemigroup.mulVal (Function.update x i z) ∈ I}
    (by simp [KrasnerFHyperring.mulVal_update_zero, I.zero_mem])
    (fun a b ha hb z hz ↦ by
      change FSemigroup.mulVal (Function.update x i z) ∈ I
      have hz' : z ∈ supp (CanonicalFHypergroup.hadd
          (pairVec (m := m) a b (CanonicalFHypergroup.zero m))) := hz
      have heval : FSemigroup.mulVal (Function.update x i z) ∈ supp (eval FSemihypergroup.fhop
          (Function.update (fun j ↦ crisp {x j}) i (CanonicalFHypergroup.hadd
            (pairVec (m := m) a b (CanonicalFHypergroup.zero m))))) := by
        rw [mem_supp_eval_iff]
        refine ⟨Function.update x i z, fun j ↦ ?_, FSemigroup.mulVal_mem_supp _⟩
        by_cases hj : j = i
        · subst hj; simpa using hz'
        · simp [Function.update_of_ne hj]
      rw [KrasnerFHyperring.supp_hmul_hadd_singleton] at heval
      refine I.hadd_subset (fun k ↦ ?_) heval
      simp only [pairVec_def]
      split_ifs
      · exact ha
      · exact hb
      · rw [KrasnerFHyperring.mulVal_update_zero]; exact I.zero_mem)
    (fun a ha ↦ by
      change FSemigroup.mulVal (Function.update x i (CanonicalFHypergroup.inv m a)) ∈ I
      rw [KrasnerFHyperring.mulVal_update_inv]
      exact I.inv_mem ha)
    (fun y j hj ↦ by
      change FSemigroup.mulVal (Function.update x i (FSemigroup.mulVal y)) ∈ I
      rw [mulVal_update_mulVal x y i j]
      exact I.mulVal_mem j (by simpa using hj))

@[simp, grind =] theorem mem_colonAt {I : FHyperideal m n R} {x : Fin n → R} {i : Fin n}
    {z : R} : z ∈ I.colonAt x i ↔ FSemigroup.mulVal (Function.update x i z) ∈ I := Iff.rfl

/-- Every $F$-hyperideal `I` is contained in `I.colonAt x i`. -/
theorem le_colonAt (I : FHyperideal m n R) (x : Fin n → R) (i : Fin n) :
    I ≤ I.colonAt x i := fun _ hz ↦ (mem_colonAt).mpr (I.mulVal_mem i (by simp [hz]))

end CommColon

end FHyperideal

namespace IsScalarFId

section MonoidAndPowF

variable {m n : ℕ} {R : Type*} [CommKrasnerFHyperring m n R]

/-- Derived binary multiplication `mul₂ e' x y := mulVal (pairVec x y e')`. -/
@[expose] noncomputable def mul₂ (e' x y : R) : R :=
  FSemigroup.mulVal (pairVec (m := n) x y e')

/-- Definitional unfolding of `FuzzyHyperstructure.IsScalarFId.mul₂`. -/
lemma mul₂_def (e' x y : R) :
    mul₂ (m := m) (n := n) e' x y = FSemigroup.mulVal (pairVec (m := n) x y e') := rfl

/-- Commutativity of `mul₂` in a `CommKrasnerFHyperring`. -/
theorem mul₂_comm (e' x y : R) : mul₂ (m := m) (n := n) e' x y = mul₂ (m := m) (n := n) e' y x := by
  have hn := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩
  have hvec : pairVec (m := n) y x e' ∘ σ = pairVec (m := n) x y e' := by
    ext k
    by_cases hk0 : k = ⟨0, by omega⟩
    · subst hk0; simp [σ, pairVec_def]
    · by_cases hk1 : k = ⟨1, hn⟩
      · subst hk1
        simp [σ, pairVec_def]
      · have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        have hσ : σ k = k := Equiv.swap_apply_of_ne_of_ne hk0 hk1
        simp [hσ, pairVec_def, hk0v, hk1v]
  rw [mul₂_def, mul₂_def, ← hvec, CommKrasnerFHyperring.mulVal_perm]

/-- Right scalar identity law for `mul₂`. -/
@[simp] theorem mul₂_one {e' : R} (he' : IsScalarFId m n R e') (x : R) :
    mul₂ (m := m) (n := n) e' x e' = x := by
  have hn := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  have hvec : pairVec (m := n) x e' e' = singleVec (m := n) ⟨0, by omega⟩ x e' := by
    ext k
    by_cases hk0 : k = ⟨0, by omega⟩
    · subst hk0; simp [pairVec_def]
    · have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      rw [singleVec_of_ne hk0]
      simp [pairVec_def, hk0v]
  rw [mul₂_def, hvec, he'.mulVal_singleVec_zero]

/-- Left scalar identity law for `mul₂`. -/
@[simp] theorem one_mul₂ {e' : R} (he' : IsScalarFId m n R e') (x : R) :
    mul₂ (m := m) (n := n) e' e' x = x := by
  rw [mul₂_comm, mul₂_one he']

/-- Right zero absorption for `mul₂`. -/
@[simp] theorem mul₂_zero (e' x : R) :
    mul₂ (m := m) (n := n) e' x (CanonicalFHypergroup.zero m) = CanonicalFHypergroup.zero m := by
  have hn := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  exact KrasnerFHyperring.mulVal_of_eq_zero ⟨1, hn⟩ (pairVec_one hn _ _ _)

/-- Left zero absorption for `mul₂`. -/
@[simp] theorem zero_mul₂ (e' x : R) :
    mul₂ (m := m) (n := n) e' (CanonicalFHypergroup.zero m) x = CanonicalFHypergroup.zero m := by
  rw [mul₂_comm, mul₂_zero]

/-- Associativity of `mul₂` for every `n ≥ 2`. -/
theorem mul₂_assoc {e' : R} (he' : IsScalarFId m n R e') (x y z : R) :
    mul₂ (m := m) (n := n) e' (mul₂ (m := m) (n := n) e' x y) z =
      mul₂ (m := m) (n := n) e' x (mul₂ (m := m) (n := n) e' y z) := by
  have _ := he'
  have hn := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  let im : Fin n := ⟨n - 1, by omega⟩
  let a : Fin (2 * n - 1) → R := fun p ↦
    if p.val = 0 then x else if p.val = 1 then y else if p.val = n then z else e'
  have h0 : innerSlice i₀ a = pairVec (m := n) x y e' := by
    ext r
    simp only [innerSlice_def, a, pairVec_def]
    have hr : r.val < n := r.isLt
    by_cases hr0 : r.val = 0
    · simp [i₀, hr0]
    · by_cases hr1 : r.val = 1
      · simp [i₀, hr1]
      · have hrn : r.val ≠ n := by omega
        simp [i₀, hr0, hr1, hrn]
  have h1 : innerSlice i₁ a = pairVec (m := n) y z e' ∘ Equiv.swap i₁ im := by
    ext r
    simp only [innerSlice_def, a, Function.comp_apply]
    by_cases hr0 : r.val = 0
    · have hr1 : r ≠ i₁ := Fin.ne_of_val_ne (by simp [i₁, hr0])
      have hrm : r ≠ im := Fin.ne_of_val_ne (by simp [im]; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hr1 hrm]
      simp [i₁, hr0, pairVec_def]
    · by_cases hrm : r = im
      · subst hrm
        rw [Equiv.swap_apply_right, pairVec_one hn]
        have h1m : i₁.val + im.val = n := by dsimp [i₁, im]; omega
        simp [h1m, show n ≠ 0 by omega, show n ≠ 1 by omega]
      · by_cases hr1 : r = i₁
        · subst hr1
          rw [Equiv.swap_apply_left]
          by_cases hn2 : n = 2
          · exact absurd (Fin.ext (by simp [i₁, im, hn2])) hrm
          · have h2n : 2 ≤ im.val := by simp [im]; omega
            rw [pairVec_of_two_le h2n]
            have h11 : i₁.val + i₁.val = 2 := by simp [i₁]
            have hn2' : 2 ≠ n := by omega
            simp [h11, hn2']
        · rw [Equiv.swap_apply_of_ne_of_ne hr1 hrm]
          have hne1 : i₁.val + r.val ≠ 1 := by dsimp [i₁]; omega
          have hnen : i₁.val + r.val ≠ n := by
            have := r.isLt; have hmr : r.val ≠ n - 1 := fun h ↦ hrm (Fin.ext h)
            dsimp [i₁]; omega
          have hr1v : r.val ≠ 1 := fun h ↦ hr1 (Fin.ext h)
          simp [pairVec_def, hr0, hr1v, hne1, hnen]
  have hL : (fun k : Fin n ↦
      if k < i₀ then a ⟨k.val, by have := k.isLt; have := i₀.isLt; omega⟩
      else if k = i₀ then FSemigroup.mulVal (innerSlice i₀ a)
      else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩) =
      pairVec (m := n) (mul₂ (m := m) (n := n) e' x y) z e' := by
    ext k
    by_cases hk0 : k = i₀
    · subst hk0
      simp [i₀, h0, mul₂_def, pairVec_def]
    · have hnot : ¬ k < i₀ := by change ¬ k.val < 0; omega
      have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      simp only [hnot, hk0, ↓reduceIte]
      dsimp only [a, pairVec_def]
      split_ifs <;> first | rfl | omega
  have hR : (fun k : Fin n ↦
      if k < i₁ then a ⟨k.val, by have := k.isLt; have := i₁.isLt; omega⟩
      else if k = i₁ then FSemigroup.mulVal (innerSlice i₁ a)
      else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩) =
      pairVec (m := n) x (mul₂ (m := m) (n := n) e' y z) e' := by
    ext k
    by_cases hk0 : k.val = 0
    · have hlt : k < i₁ := by change k.val < 1; omega
      simp [hlt, a, hk0, pairVec_def]
    · by_cases hk1 : k = i₁
      · subst hk1
        simp [i₁, h1, CommKrasnerFHyperring.mulVal_perm, mul₂_def, pairVec_def]
      · have hnot : ¬ k < i₁ := by
          change ¬ k.val < 1
          have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
          omega
        have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        simp only [hnot, hk1, ↓reduceIte]
        dsimp only [a, pairVec_def]
        split_ifs <;> first | rfl | omega
  have hassoc := FSemigroup.mulVal_assoc i₀ i₁ a
  rw [hL, hR] at hassoc
  exact hassoc

/-- Extracting coordinate `i` from `FSemigroup.mulVal x` via `mul₂`. -/
theorem mulVal_eq_mul₂_update {e' : R} (he' : IsScalarFId m n R e') (x : Fin n → R) (i : Fin n) :
    FSemigroup.mulVal x =
      mul₂ (m := m) (n := n) e' (x i) (FSemigroup.mulVal (Function.update x i e')) := by
  have hn := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let x' : Fin n → R := x ∘ σ
  let τ : Equiv.Perm (Fin n) := cyclePerm n hn
  let a : Fin (2 * n - 1) → R := fun p ↦ if hp : p.val < n then x' ⟨p.val, hp⟩ else e'
  have hinner0 : innerSlice i₀ a = x' := by
    ext r; simp [innerSlice_def, a, i₀]
  have hinner1 : innerSlice i₁ a = Function.update x' i₀ e' ∘ τ := by
    ext r
    rw [innerSlice_def]
    by_cases hr : r.val < n - 1
    · have hp : i₁.val + r.val < n := by dsimp [i₁]; omega
      have hτval : (τ r).val = r.val + 1 := cyclePerm_apply_lt hn hr
      have hτne : τ r ≠ i₀ := Fin.ne_of_val_ne (by simp [hτval, i₀])
      simp only [Function.comp_apply, Function.update_of_ne hτne, a, hp, ↓reduceDIte]
      have hsub : i₁.val + r.val = (τ r).val := by simp [i₁, hτval]; omega
      exact congrArg x' (Fin.ext hsub)
    · have hreq : r.val = n - 1 := by have := r.isLt; omega
      have hp : ¬ (i₁.val + r.val < n) := by dsimp [i₁]; omega
      have hτ0 : τ r = i₀ := cyclePerm_apply_last hn hreq
      simp [a, hp, hτ0]
  have hx'upd : Function.update x' i₀ e' = Function.update x i e' ∘ σ := by
    ext r
    by_cases hr : r = i₀
    · subst hr; simp [σ]
    · have hne : σ r ≠ i := fun h ↦ hr (σ.injective (by simpa [σ] using h))
      simp [x', Function.update_of_ne hr, Function.update_of_ne hne]
  have hL : (fun k : Fin n ↦
      if k < i₀ then a ⟨k.val, by have := k.isLt; have := i₀.isLt; omega⟩
      else if k = i₀ then FSemigroup.mulVal (innerSlice i₀ a)
      else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩) =
      singleVec (m := n) i₀ (FSemigroup.mulVal x) e' := by
    ext k
    by_cases hk0 : k = i₀
    · subst hk0
      simp [hinner0, x', CommKrasnerFHyperring.mulVal_perm]
    · have hnot : ¬ k < i₀ := by change ¬ k.val < 0; omega
      have hp : ¬ (n - 1 + k.val < n) := by
        have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h); omega
      simp [hnot, hk0, a, hp]
  have hR : (fun k : Fin n ↦
      if k < i₁ then a ⟨k.val, by have := k.isLt; have := i₁.isLt; omega⟩
      else if k = i₁ then FSemigroup.mulVal (innerSlice i₁ a)
      else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩) =
      pairVec (m := n) (x i) (FSemigroup.mulVal (Function.update x i e')) e' := by
    ext k
    by_cases hk0 : k = i₀
    · have hlt : k < i₁ := by subst hk0; change 0 < 1; omega
      have hklt : k.val < n := k.isLt
      subst hk0
      simp [hlt, a, hklt, i₀, x', σ, pairVec_def]
    · by_cases hk1 : k = i₁
      · subst hk1
        simp [i₁, hinner1, CommKrasnerFHyperring.mulVal_perm, hx'upd]
      · have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        have hnot : ¬ k < i₁ := by change ¬ k.val < 1; omega
        have hp : ¬ (n - 1 + k.val < n) := by omega
        simp [hnot, hk1, a, hp, pairVec_def, hk0v, hk1v]
  have hassoc := FSemigroup.mulVal_assoc i₀ i₁ a
  rw [hL, hR, he'.mulVal_singleVec_zero] at hassoc
  exact hassoc

/-- Absorbing `mul₂` into slot `i` of `FSemigroup.mulVal`. -/
theorem mul₂_mulVal {e' : R} (he' : IsScalarFId m n R e') (x : Fin n → R) (i : Fin n) (z : R) :
    mul₂ (m := m) (n := n) e' (FSemigroup.mulVal x) z =
      FSemigroup.mulVal (Function.update x i (mul₂ (m := m) (n := n) e' (x i) z)) := by
  have h1 := mulVal_eq_mul₂_update he' x i
  have h2 := mulVal_eq_mul₂_update he'
    (Function.update x i (mul₂ (m := m) (n := n) e' (x i) z)) i
  have hupd : Function.update (Function.update x i (mul₂ (m := m) (n := n) e' (x i) z)) i e' =
      Function.update x i e' := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [Function.update_self, hupd] at h2
  calc mul₂ (m := m) (n := n) e' (FSemigroup.mulVal x) z
      = mul₂ (m := m) (n := n) e'
          (mul₂ (m := m) (n := n) e' (x i) (FSemigroup.mulVal (Function.update x i e'))) z := by
        rw [h1]
    _ = mul₂ (m := m) (n := n) e' (mul₂ (m := m) (n := n) e' (x i) z)
          (FSemigroup.mulVal (Function.update x i e')) := by
        rw [mul₂_assoc he', mul₂_comm e' (FSemigroup.mulVal (Function.update x i e')) z,
          ← mul₂_assoc he']
    _ = FSemigroup.mulVal (Function.update x i (mul₂ (m := m) (n := n) e' (x i) z)) := h2.symm

/-- Pointwise `mul₂` distributes over `FSemigroup.mulVal`:
`mulVal (fun i ↦ mul₂ e' (x i) (y i)) = mul₂ e' (mulVal x) (mulVal y)`. -/
theorem mulVal_fun_mul₂ {e' : R} (he' : IsScalarFId m n R e') (x y : Fin n → R) :
    FSemigroup.mulVal (fun i ↦ mul₂ (m := m) (n := n) e' (x i) (y i)) =
      mul₂ (m := m) (n := n) e' (FSemigroup.mulVal x) (FSemigroup.mulVal y) := by
  have hprod : ∀ (d : ℕ) (w : Fin n → R),
      (∀ i : Fin n, i.val < d → w i = mul₂ (m := m) (n := n) e' (x i) (y i)) →
      (∀ i : Fin n, d ≤ i.val → w i = x i) →
      FSemigroup.mulVal w = mul₂ (m := m) (n := n) e' (FSemigroup.mulVal x)
        (FSemigroup.mulVal (fun i : Fin n ↦ if i.val < d then y i else e')) := by
    intro d
    induction d with
    | zero =>
      intro w _ hge
      have hwx : w = x := funext fun i ↦ hge i (Nat.zero_le _)
      have he'n : (fun i : Fin n ↦ if i.val < 0 then y i else e') =
          singleVec (m := n) ⟨0, by
            have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ e' e' := by
        ext i
        have h0lt : 0 < n := by
          have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, h0lt⟩ := Fin.ext hi
          rw [hi0, singleVec_self]
          simp
        · have hne : i ≠ ⟨0, h0lt⟩ := Fin.ne_of_val_ne hi
          rw [singleVec_of_ne hne]
          simp
      rw [hwx, he'n, he'.mulVal_singleVec_zero, mul₂_one he']
    | succ d ih =>
      intro w hlt hge
      by_cases hdn : d < n
      · let i₀ : Fin n := ⟨d, hdn⟩
        let w' : Fin n → R := Function.update w i₀ (x i₀)
        have hlt' : ∀ i : Fin n, i.val < d →
            w' i = mul₂ (m := m) (n := n) e' (x i) (y i) := fun i hi ↦ by
          have hne : i ≠ i₀ := Fin.ne_of_val_ne (by simp [i₀]; omega)
          dsimp only [w']; rw [Function.update_of_ne hne]; exact hlt i (by omega)
        have hge' : ∀ i : Fin n, d ≤ i.val → w' i = x i := fun i hi ↦ by
          by_cases heq : i = i₀
          · subst heq; simp [w']
          · have hgt : d + 1 ≤ i.val := Nat.lt_of_le_of_ne hi (fun h ↦ heq (Fin.ext h.symm))
            dsimp only [w']; rw [Function.update_of_ne heq]; exact hge i hgt
        have hstep := ih w' hlt' hge'
        have hupd_w : w =
            Function.update w' i₀ (mul₂ (m := m) (n := n) e' (w' i₀) (y i₀)) := by
          ext i
          by_cases heq : i = i₀
          · subst heq; simp [w', hlt i₀ (by simp [i₀])]
          · simp [w', Function.update_of_ne heq]
        have hupd_y : (fun i : Fin n ↦ if i.val < d + 1 then y i else e') =
            Function.update (fun i : Fin n ↦ if i.val < d then y i else e') i₀
              (mul₂ (m := m) (n := n) e'
                ((fun i : Fin n ↦ if i.val < d then y i else e') i₀) (y i₀)) := by
          ext i
          by_cases heq : i = i₀
          · subst heq
            have hnot : ¬ i₀.val < d := by simp [i₀]
            have hlt1 : i₀.val < d + 1 := by simp [i₀]
            simp [hnot, hlt1, one_mul₂ he']
          · have hne : i.val ≠ d := fun h ↦ heq (Fin.ext h)
            simp only [Function.update_of_ne heq]
            by_cases hi : i.val < d
            · have hi1 : i.val < d + 1 := by omega
              simp [hi, hi1]
            · have hi1 : ¬ i.val < d + 1 := by omega
              simp [hi, hi1]
        rw [hupd_w, ← mul₂_mulVal he' w' i₀ (y i₀), hstep, hupd_y,
          ← mul₂_mulVal he' _ i₀ (y i₀), mul₂_assoc he']
      · have heq : (fun i : Fin n ↦ if i.val < d + 1 then y i else e') =
            fun i : Fin n ↦ if i.val < d then y i else e' := by
          ext i; have := i.isLt
          simp only [show i.val < d + 1 from by omega, show i.val < d from by omega, ↓reduceIte]
        rw [heq]
        exact ih w (fun i hi ↦ hlt i (by omega)) (fun i hi ↦ absurd hi (not_le_of_gt (by omega)))
  have hfin := hprod n (fun i ↦ mul₂ (m := m) (n := n) e' (x i) (y i)) (fun _ _ ↦ rfl)
    (fun i hi ↦ absurd hi (not_le_of_gt i.isLt))
  have hy_eq : (fun i : Fin n ↦ if i.val < n then y i else e') = y := by
    ext i; simp [i.isLt]
  rwa [hy_eq] at hfin

/-- Binary `mul₂` preserves membership in any $F$-hyperideal `I` on the right. -/
theorem mul₂_mem_right (I : FHyperideal m n R) (e' : R) {x y : R} (hy : y ∈ I) :
    mul₂ (m := m) (n := n) e' x y ∈ I := by
  have hn := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  exact I.mulVal_mem ⟨1, hn⟩ (by simpa [pairVec_one hn] using hy)

/-- Binary `mul₂` preserves membership in any $F$-hyperideal `I` on the left. -/
theorem mul₂_mem_left (I : FHyperideal m n R) (e' : R) {x y : R} (hx : x ∈ I) :
    mul₂ (m := m) (n := n) e' x y ∈ I := by
  rw [mul₂_comm]
  exact mul₂_mem_right I e' hx

/-- Natural-number power `powF e' a s` in the derived monoid `(R, mul₂ e', e')`. -/
@[expose] noncomputable def powF (e' a : R) : ℕ → R
  | 0 => e'
  | s + 1 => mul₂ (m := m) (n := n) e' a (powF e' a s)

@[simp] lemma powF_zero (e' a : R) : powF (m := m) (n := n) e' a 0 = e' := rfl

lemma powF_succ (e' a : R) (s : ℕ) :
    powF (m := m) (n := n) e' a (s + 1) =
      mul₂ (m := m) (n := n) e' a (powF (m := m) (n := n) e' a s) := rfl

@[simp] lemma powF_one {e' : R} (he' : IsScalarFId m n R e') (a : R) :
    powF (m := m) (n := n) e' a 1 = a := by
  rw [powF_succ, powF_zero, mul₂_one he']

theorem powF_add {e' : R} (he' : IsScalarFId m n R e') (a : R) :
    ∀ s t : ℕ, powF (m := m) (n := n) e' a (s + t) =
      mul₂ (m := m) (n := n) e' (powF (m := m) (n := n) e' a s)
        (powF (m := m) (n := n) e' a t)
  | 0, t => by rw [Nat.zero_add, powF_zero, one_mul₂ he']
  | s + 1, t => by
    rw [Nat.succ_add, powF_succ, powF_succ, powF_add he' a s t, mul₂_assoc he']

theorem powF_mul {e' : R} (he' : IsScalarFId m n R e') (a : R) :
    ∀ s t : ℕ, powF (m := m) (n := n) e' a (s * t) =
      powF (m := m) (n := n) e' (powF (m := m) (n := n) e' a s) t
  | _, 0 => by simp
  | s, t + 1 => by
    rw [Nat.mul_succ, powF_add he', powF_succ, powF_mul he' a s t, mul₂_comm]

theorem powF_mul₂ {e' : R} (he' : IsScalarFId m n R e') (a b : R) :
    ∀ s : ℕ, powF (m := m) (n := n) e' (mul₂ (m := m) (n := n) e' a b) s =
      mul₂ (m := m) (n := n) e' (powF (m := m) (n := n) e' a s)
        (powF (m := m) (n := n) e' b s)
  | 0 => by simp [mul₂_one he']
  | s + 1 => by
    rw [powF_succ, powF_succ, powF_succ, powF_mul₂ he' a b s]
    rw [mul₂_assoc he', ← mul₂_assoc he' b, mul₂_comm e' b (powF e' a s), mul₂_assoc he',
      ← mul₂_assoc he']

theorem powF_mulVal {e' : R} (he' : IsScalarFId m n R e') (x : Fin n → R) :
    ∀ s : ℕ, powF (m := m) (n := n) e' (FSemigroup.mulVal x) s =
      FSemigroup.mulVal (fun i ↦ powF (m := m) (n := n) e' (x i) s)
  | 0 => by
    have hvec : (fun _ : Fin n ↦ e') =
        singleVec (m := n) ⟨0, by
          have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ e' e' := by
      ext i; by_cases hi : i = ⟨0, by
        have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ <;> simp [hi]
    simp only [powF_zero]
    rw [hvec, he'.mulVal_singleVec_zero]
  | s + 1 => by
    rw [powF_succ, powF_mulVal he' x s, ← mulVal_fun_mul₂ he']
    rfl

theorem powF_mem_of_mem (I : FHyperideal m n R) (e' : R) {a : R} (ha : a ∈ I) :
    ∀ {s : ℕ}, 1 ≤ s → powF (m := m) (n := n) e' a s ∈ I
  | 0, h => absurd h (by omega)
  | s + 1, _ => by
    rw [powF_succ]
    exact mul₂_mem_left I e' ha

theorem powF_mem_of_le (I : FHyperideal m n R) {e' : R} (he' : IsScalarFId m n R e') {a : R}
    {s t : ℕ} (hs : powF (m := m) (n := n) e' a s ∈ I) (hst : s ≤ t) :
    powF (m := m) (n := n) e' a t ∈ I := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [powF_add he']
  exact mul₂_mem_left I e' hs

/-- For `1 ≤ s ≤ n`, `powF e' a s` equals `mulVal (a^{(s)}, e'^{(n-s)})`. -/
theorem powF_le_n_eq_mulVal {e' : R} (he' : IsScalarFId m n R e') (a : R) :
    ∀ s : ℕ, s ≤ n →
      powF (m := m) (n := n) e' a s =
        FSemigroup.mulVal (fun j : Fin n ↦ if j.val < s then a else e')
  | 0, _ => by
    have hvec : (fun _ : Fin n ↦ e') =
        singleVec (m := n) ⟨0, by
          have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ e' e' := by
      ext i; by_cases hi : i = ⟨0, by
        have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ <;> simp [hi]
    rw [powF_zero]
    convert (he'.mulVal_singleVec_zero e').symm using 2
    ext j; by_cases hj : j = ⟨0, by
      have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ <;> simp [hj]
  | s + 1, hs => by
    have hs' : s ≤ n := by omega
    have hlt : s < n := hs
    let j₀ : Fin n := ⟨s, hlt⟩
    rw [powF_succ, powF_le_n_eq_mulVal he' a s hs', mul₂_comm,
      mul₂_mulVal he' _ j₀ a]
    congr 1
    ext j
    by_cases hj : j = j₀
    · subst hj
      have hj1 : j₀.val < s + 1 := by simp [j₀]
      have hj0 : ¬ j₀.val < s := by simp [j₀]
      simp [hj0, hj1, one_mul₂ he']
    · have hne : j.val ≠ s := fun h ↦ hj (Fin.ext h)
      simp only [Function.update_of_ne hj]
      by_cases hjs : j.val < s
      · have hjs1 : j.val < s + 1 := by omega
        simp [hjs, hjs1]
      · have hjs1 : ¬ j.val < s + 1 := by omega
        simp [hjs, hjs1]

/-- For `s = (k + 1) * (n - 1) + 1`, `powF e' a s` equals the iterated composition
`FSemigroup.iterMulVal hn k (fun _ ↦ a)`. -/
theorem powF_iterMulVal_eq {e' : R} (he' : IsScalarFId m n R e') (hn : 1 ≤ n) (a : R) :
    ∀ k : ℕ, powF (m := m) (n := n) e' a ((k + 1) * (n - 1) + 1) =
      FSemigroup.iterMulVal hn k (fun _ ↦ a)
  | 0 => by
    have h1 : 1 * (n - 1) + 1 = n := by
      have hn2 := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega
    rw [FSemigroup.iterMulVal_zero, h1, powF_le_n_eq_mulVal he' a n le_rfl]
    congr 1; ext i; simp [i.isLt]
  | k + 1 => by
    have hn2 := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
    have hmul : (k + 1 + 1) * (n - 1) + 1 = ((k + 1) * (n - 1) + 1) + (n - 1) := by ring
    rw [FSemigroup.iterMulVal_succ, hmul, powF_add he', powF_iterMulVal_eq he' hn a k]
    have hle : n - 1 ≤ n := by omega
    rw [powF_le_n_eq_mulVal he' a (n - 1) hle]
    let i₀ : Fin n := ⟨0, by omega⟩
    let im : Fin n := ⟨n - 1, by omega⟩
    rw [mul₂_comm, mul₂_mulVal he' _ im (FSemigroup.iterMulVal hn k (fun _ ↦ a))]
    have hnot : ¬ (im.val < n - 1) := by simp [im]
    simp only [hnot, ↓reduceIte, one_mul₂ he']
    let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ im
    have hvec : Function.update (fun i : Fin n ↦ if i.val < n - 1 then a else e') im
        (FSemigroup.iterMulVal hn k (fun _ ↦ a)) ∘ σ =
        fun i : Fin n ↦ if i.val = 0 then FSemigroup.iterMulVal hn k (fun _ ↦ a) else a := by
      ext i
      by_cases hi0 : i = i₀
      · subst hi0; simp [σ, i₀]
      · by_cases him : i = im
        · subst him
          have h0ne : i₀ ≠ im := Ne.symm hi0
          have h0lt : i₀.val < n - 1 := by simp [i₀]; omega
          have him0 : im.val ≠ 0 := by dsimp [im]; omega
          rw [Function.comp_apply, Equiv.swap_apply_right, Function.update_of_ne h0ne]
          simp [h0lt, him0]
        · have hσ : σ i = i := Equiv.swap_apply_of_ne_of_ne hi0 him
          have hi0v : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have himv : i.val ≠ n - 1 := fun h ↦ him (Fin.ext h)
          have hilt : i.val < n - 1 := by have := i.isLt; omega
          simp [hσ, Function.update_of_ne him, hilt, hi0v]
    rw [← hvec, CommKrasnerFHyperring.mulVal_perm]

end MonoidAndPowF

end IsScalarFId

namespace FHyperideal

section PrimeAvoidance

variable {m n : ℕ} {R : Type*} [CommKrasnerFHyperring m n R] {e' : R}

/-- In a prime $F$-hyperideal `P`, binary product `mul₂ e' x y ∈ P` implies `x ∈ P ∨ y ∈ P`. -/
theorem IsPrime.mul₂_mem_or_mem (he' : IsScalarFId m n R e') {P : FHyperideal m n R}
    (hP : P.IsPrime) {x y : R} (hxy : IsScalarFId.mul₂ (m := m) (n := n) e' x y ∈ P) :
    x ∈ P ∨ y ∈ P := by
  have hn := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  have hsub : supp (eval (FSemihypergroup.fhop (n := n))
      (fun k ↦ crisp {pairVec (m := n) x y e' k})) ⊆ (P : Set R) := by
    rw [eval_crisp_singleton, FSemigroup.supp_fhop_eq_singleton]
    rintro z hz
    rw [Set.mem_singleton_iff] at hz
    exact hz ▸ hxy
  rcases hP.2 _ (fun _ ↦ by simp) hsub with ⟨k, hk⟩
  have hkmem : pairVec (m := n) x y e' k ∈ P := by
    apply hk; simp
  by_cases hk0 : k.val = 0
  · left; simpa [pairVec_def, hk0] using hkmem
  · by_cases hk1 : k.val = 1
    · right; simpa [pairVec_def, hk0, hk1] using hkmem
    · rw [pairVec_of_two_le (by omega)] at hkmem
      exact absurd ((eq_top_iff_scalarFId_mem he' P).mpr hkmem) hP.ne_top

private lemma prime_avoidance_aux (he' : IsScalarFId m n R e') :
    ∀ (t : ℕ) (_ht : 1 ≤ t) (I : FHyperideal m n R) (K : Fin t → FHyperideal m n R),
      (∀ i : Fin t, i.val ≠ 0 → (K i).IsPrime) →
      (I : Set R) ⊆ ⋃ i : Fin t, (K i : Set R) → ∃ i : Fin t, I ≤ K i
  | 0, h, _, _, _, _ => absurd h (by omega)
  | 1, _, I, K, _, hsub => by
    refine ⟨0, fun x hx ↦ ?_⟩
    have hx' := hsub hx
    rw [Set.mem_iUnion] at hx'
    rcases hx' with ⟨i, hi⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    exact hi0 ▸ hi
  | 2, _, I, K, _, hsub => by
    by_contra hnone
    push Not at hnone
    have h0 : ∃ a ∈ I, a ∉ K 0 := IsConcreteLE.not_le_iff_exists.mp (hnone 0)
    have h1 : ∃ b ∈ I, b ∉ K 1 := IsConcreteLE.not_le_iff_exists.mp (hnone 1)
    rcases h0 with ⟨a, haI, haK⟩
    rcases h1 with ⟨b, hbI, hbK⟩
    by_cases ha1 : a ∈ K 1
    · by_cases hb0 : b ∈ K 0
      · have hne : (CanonicalFHypergroup.badd m a b).Nonempty := by
          rw [CanonicalFHypergroup.badd_def]
          exact supp_nonempty (CanonicalFHypergroup.hadd_ne_bot _)
        rcases hne with ⟨c, hc⟩
        have hcI : c ∈ I := I.badd_subset haI hbI hc
        have hcu := hsub hcI
        rw [Set.mem_iUnion] at hcu
        rcases hcu with ⟨i, hi⟩
        fin_cases i
        · have hrev := (CanonicalFHypergroup.mem_badd_rev hc).1
          exact haK ((K 0).badd_subset hi ((K 0).inv_mem hb0) hrev)
        · have hrev := (CanonicalFHypergroup.mem_badd_rev hc).2
          exact hbK ((K 1).badd_subset ((K 1).inv_mem ha1) hi hrev)
      · have hor : b ∈ K 0 ∨ b ∈ K 1 := by
          have := hsub hbI
          rw [Set.mem_iUnion] at this
          rcases this with ⟨i, hi⟩
          fin_cases i <;> [exact Or.inl hi; exact Or.inr hi]
        exact hor.elim hb0 hbK
    · exact absurd (hsub haI) (by
        rw [Set.mem_iUnion]; rintro ⟨i, hi⟩; fin_cases i <;> [exact haK hi; exact ha1 hi])
  | t + 3, _, I, K, hprime, hsub => by
    by_contra hnone
    push Not at hnone
    let K' : Fin (t + 2) → FHyperideal m n R := fun j ↦ K j.castSucc
    have hprime' : ∀ j : Fin (t + 2), j.val ≠ 0 → (K' j).IsPrime := fun j hj ↦
      hprime j.castSucc (by simpa using hj)
    have hex : ∃ x ∈ I, ∀ j : Fin (t + 2), x ∉ K' j := by
      by_contra hnot
      push Not at hnot
      have hsub' : (I : Set R) ⊆ ⋃ j : Fin (t + 2), (K' j : Set R) := fun x hx ↦
        Set.mem_iUnion.mpr (hnot x hx)
      rcases prime_avoidance_aux he' (t + 2) (by omega) I K' hprime' hsub' with ⟨j, hj⟩
      exact hnone j.castSucc hj
    rcases hex with ⟨x, hxI, hxnot⟩
    have hx_last : x ∈ K (Fin.last (t + 2)) := by
      have hxu := hsub hxI
      rw [Set.mem_iUnion] at hxu
      rcases hxu with ⟨i, hi⟩
      by_cases hil : i = Fin.last (t + 2)
      · exact hil ▸ hi
      · have hilt : i.val < t + 2 := Nat.lt_of_le_of_ne (by omega)
          (fun h ↦ hil (Fin.ext h))
        exact absurd hi (hxnot ⟨i.val, hilt⟩)
    obtain ⟨u, huI, hu_last⟩ := IsConcreteLE.not_le_iff_exists.mp (hnone (Fin.last (t + 2)))
    have hv_ex : ∀ j : Fin (t + 2), ∃ v ∈ K' j, v ∉ K (Fin.last (t + 2)) := fun j ↦ by
      by_contra hle
      push Not at hle
      have hjle : K' j ≤ K (Fin.last (t + 2)) := fun v hv ↦ hle v hv
      let K'' : Fin (t + 2) → FHyperideal m n R := fun s ↦
        if s = j then K (Fin.last (t + 2)) else K s.castSucc
      have hprime'' : ∀ s : Fin (t + 2), s.val ≠ 0 → (K'' s).IsPrime := fun s hs ↦ by
        dsimp only [K'']
        split_ifs
        · exact hprime (Fin.last (t + 2)) (by simp)
        · exact hprime s.castSucc (by simpa using hs)
      have hsub'' : (I : Set R) ⊆ ⋃ s : Fin (t + 2), (K'' s : Set R) := fun y hy ↦ by
        have hyu := hsub hy
        rw [Set.mem_iUnion] at hyu ⊢
        rcases hyu with ⟨i, hi⟩
        by_cases hil : i = Fin.last (t + 2)
        · exact ⟨j, by simpa [K'', hil] using hi⟩
        · have hilt : i.val < t + 2 := Nat.lt_of_le_of_ne (by omega) (fun h ↦ hil (Fin.ext h))
          let s : Fin (t + 2) := ⟨i.val, hilt⟩
          have hsi : s.castSucc = i := Fin.ext rfl
          by_cases hsj : s = j
          · refine ⟨j, ?_⟩
            have hik : i = j.castSucc := hsi.symm.trans (congrArg Fin.castSucc hsj)
            rw [hik] at hi
            simp only [K'', ↓reduceIte]
            exact hjle hi
          · refine ⟨s, ?_⟩
            simp only [K'', hsj, ↓reduceIte]
            rw [hsi]; exact hi
      rcases prime_avoidance_aux he' (t + 2) (by omega) I K'' hprime'' hsub'' with ⟨s, hs⟩
      dsimp only [K''] at hs
      split_ifs at hs
      · exact hnone (Fin.last (t + 2)) hs
      · exact hnone s.castSucc hs
    choose v hvK hv_last using hv_ex
    let step : ℕ → R → R := fun s prev ↦
      if hs : s < t + 2 then IsScalarFId.mul₂ (m := m) (n := n) e' prev (v ⟨s, hs⟩) else prev
    let acc : ℕ → R := fun s ↦ s.rec u step
    have hacc_succ : ∀ s (hs : s < t + 2),
        acc (s + 1) = IsScalarFId.mul₂ (m := m) (n := n) e' (acc s) (v ⟨s, hs⟩) := fun s hs ↦ by
      change step s (acc s) = _
      simp only [step, hs, ↓reduceDIte]
    have haccI : ∀ s, acc s ∈ I := by
      intro s
      induction s with
      | zero => exact huI
      | succ s ih =>
        by_cases hs : s < t + 2
        · rw [hacc_succ s hs]
          exact IsScalarFId.mul₂_mem_left I e' ih
        · change step s (acc s) ∈ I
          simp only [step, hs, ↓reduceDIte]
          exact ih
    have hacc_not : ∀ s, acc s ∉ K (Fin.last (t + 2)) := by
      intro s
      induction s with
      | zero => exact hu_last
      | succ s ih =>
        intro hmem
        by_cases hs : s < t + 2
        · rw [hacc_succ s hs] at hmem
          have hp_last : (K (Fin.last (t + 2))).IsPrime := hprime (Fin.last (t + 2)) (by simp)
          rcases hp_last.mul₂_mem_or_mem he' hmem with h1 | h2
          · exact ih h1
          · exact hv_last ⟨s, hs⟩ h2
        · change step s (acc s) ∈ K (Fin.last (t + 2)) at hmem
          simp only [step, hs, ↓reduceDIte] at hmem
          exact ih hmem
    have hacc_mem : ∀ s (hs : s ≤ t + 2) (j : Fin (t + 2)), j.val < s → acc s ∈ K' j := by
      intro s
      induction s with
      | zero => intro _ _ hj; omega
      | succ s ih =>
        intro hs j hj
        have hslt : s < t + 2 := by omega
        rw [hacc_succ s hslt]
        by_cases hjs : j.val < s
        · exact IsScalarFId.mul₂_mem_left (K' j) e' (ih (by omega) j hjs)
        · have hjeq : j = ⟨s, hslt⟩ := Fin.ext (show j.val = s by omega)
          subst hjeq
          exact IsScalarFId.mul₂_mem_right (K' _) e' (hvK _)
    let y : R := acc (t + 2)
    have hyI : y ∈ I := haccI (t + 2)
    have hy_not : y ∉ K (Fin.last (t + 2)) := hacc_not (t + 2)
    have hy_mem : ∀ j : Fin (t + 2), y ∈ K' j := fun j ↦ hacc_mem (t + 2) le_rfl j j.isLt
    have hne : (CanonicalFHypergroup.badd m x y).Nonempty := by
      rw [CanonicalFHypergroup.badd_def]
      exact supp_nonempty (CanonicalFHypergroup.hadd_ne_bot _)
    rcases hne with ⟨z, hz⟩
    have hzI : z ∈ I := I.badd_subset hxI hyI hz
    have hzu := hsub hzI
    rw [Set.mem_iUnion] at hzu
    rcases hzu with ⟨i, hi⟩
    by_cases hil : i = Fin.last (t + 2)
    · rw [hil] at hi
      have hrev := (CanonicalFHypergroup.mem_badd_rev hz).2
      exact hy_not ((K (Fin.last (t + 2))).badd_subset
        ((K (Fin.last (t + 2))).inv_mem hx_last) hi hrev)
    · have hilt : i.val < t + 2 := Nat.lt_of_le_of_ne (by omega) (fun h ↦ hil (Fin.ext h))
      let j : Fin (t + 2) := ⟨i.val, hilt⟩
      have hij : i = j.castSucc := Fin.ext rfl
      rw [hij] at hi
      have hrev := (CanonicalFHypergroup.mem_badd_rev hz).1
      exact hxnot j ((K' j).badd_subset hi ((K' j).inv_mem (hy_mem j)) hrev)

/-- Prime avoidance with at most one non-prime ideal `K 0`: if `I ⊆ ⋃ i, K i` and `K i` is prime
for all `i ≠ 0`, then `I ≤ K i` for some `i`. -/
theorem prime_avoidance_one_nonprime (he' : IsScalarFId m n R e') {t : ℕ} (ht : 1 ≤ t)
    (I : FHyperideal m n R) (K : Fin t → FHyperideal m n R)
    (hprime : ∀ i : Fin t, i.val ≠ 0 → (K i).IsPrime)
    (hsub : (I : Set R) ⊆ ⋃ i : Fin t, (K i : Set R)) : ∃ i : Fin t, I ≤ K i :=
  prime_avoidance_aux he' t ht I K hprime hsub

end PrimeAvoidance

end FHyperideal

end FuzzyHyperstructure
