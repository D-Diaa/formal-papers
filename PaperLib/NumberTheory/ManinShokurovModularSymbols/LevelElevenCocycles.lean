/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ManinShokurovModularSymbols.BoundaryExactSequence
import PaperLib.NumberTheory.Modular.FreeProduct

/-!
# Level-11 Manin Symbols, `PSL(2, ℤ)` Cocycles, and Rational Independence

This module constructs explicit right coset representatives `cosetRep11 k` (`k : Fin 12`) for
`Γ₀(11) \ SL(2, ℤ)` and proves rational linear independence of `{x₀, x₂, x₃}` in
`𝕄₂(Γ₀(11); ℚ)` by constructing two integer-valued `PSL(2, ℤ)`-cocycles on `ℙ¹(ℤ / 11ℤ)` via the
free-product presentation `PSL(2, ℤ) ≅ (ℤ / 2ℤ) ∗ (ℤ / 3ℤ)` and descending them to `ℚ`-linear
functionals on `𝕄₂(Γ₀(11); ℚ)`.

## Main definitions

* `ModularForm.ModularSymbols.oneFin12`: the canonical unit element `1 ∈ Sym⁰(R²)`.
* `ModularForm.ModularSymbols.cosetRep11`: explicit `12` coset representatives for
  `Γ₀(11) \ SL(2, ℤ)`.

## Main results

* `ModularForm.ModularSymbols.maninSymbol_gamma0_eq_of_cross`,
  `ModularForm.ModularSymbols.maninSymbol_cosetRep11_of_cross`, and
  `ModularForm.ModularSymbols.maninSymbol_gamma0_eleven_mem_cosetRep11`: bottom-row
  proportionality modulo `N` and reduction of every `Γ₀(11)` Manin symbol to `cosetRep11 k`.
* `ModularForm.ModularSymbols.cosetRep11_mem_cuspidal`: `x_k ∈ 𝕊₂(Γ₀(11); R)` for
  `k ∉ {0, 11}`.
* `ModularForm.ModularSymbols.witness_gamma0_eleven_cocycle_evals`: explicit separating
  cocycle functionals on `(x₂, x₃)` with values `(1, 3)` and `(-2, -1)`.
* `ModularForm.ModularSymbols.linearIndependent_x0_x2_x3`: rational linear independence of
  `{x₀, x₂, x₃}` in `𝕄₂(Γ₀(11); ℚ)`.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup MvPolynomial OnePoint
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups TensorProduct

namespace ModularForm.ModularSymbols

section CosetRepresentatives

/-- The canonical unit element `1 ∈ Sym⁰(R²)` used as the trivial weight-`2` coefficient in
level-`11` Manin symbols. -/
noncomputable def oneFin12 (R : Type*) [CommRing R] : homogeneousSubmodule (Fin 2) R 0 :=
  (homogeneousSubmoduleZeroEquiv R).symm 1

/-- Characterization of `oneFin12 R` via `(homogeneousSubmoduleZeroEquiv R).symm 1`. -/
@[simp]
theorem oneFin12_apply (R : Type*) [CommRing R] :
    oneFin12 R = (homogeneousSubmoduleZeroEquiv R).symm 1 := by
  rw [oneFin12]

/-- Evaluation of `oneFin12 R` under `homogeneousSubmoduleZeroEquiv R` is `1`. -/
theorem homogeneousSubmoduleZeroEquiv_oneFin12 (R : Type*) [CommRing R] :
    homogeneousSubmoduleZeroEquiv R (oneFin12 R) = 1 := by
  rw [oneFin12_apply, LinearEquiv.apply_symm_apply]

/-- Explicit `12` right coset representatives `cosetRep11 k ∈ SL(2, ℤ)` for
`Γ₀(11) \ SL(2, ℤ)`: `cosetRep11 11 = 1` and `cosetRep11 k = [[0, -1], [1, k]]` for `k < 11`. -/
def cosetRep11 (k : Fin 12) : SL(2, ℤ) :=
  if k.1 = 11 then 1 else ⟨!![0, -1; 1, (k.1 : ℤ)], by simp⟩

/-- The distinguished coset representative `cosetRep11 11` is the identity matrix. -/
theorem cosetRep11_11 : cosetRep11 11 = 1 := by
  simp [cosetRep11]

/-- Matrix presentation of `cosetRep11 k` when `k ≠ 11`. -/
theorem cosetRep11_lt (k : Fin 12) (hk : k.1 ≠ 11) :
    cosetRep11 k = ⟨!![0, -1; 1, (k.1 : ℤ)], by simp⟩ := by
  ext i j
  simp [cosetRep11, hk]

/-- The coset representative `cosetRep11 0` equals the inversion matrix `S`. -/
theorem cosetRep11_zero : cosetRep11 0 = S := by
  rw [cosetRep11_lt 0 (by decide)]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Two weight-`2` Manin symbols for `Γ₀(N)` with proportional bottom rows modulo `N` are
equal. -/
theorem maninSymbol_gamma0_eq_of_cross {R : Type*} [CommRing R] (N : ℕ)
    {g₁ g₂ : SL(2, ℤ)}
    (hcross : ((g₁ 1 0 : ℤ) : ZMod N) * ((g₂ 1 1 : ℤ) : ZMod N) =
      ((g₁ 1 1 : ℤ) : ZMod N) * ((g₂ 1 0 : ℤ) : ZMod N))
    (P : homogeneousSubmodule (Fin 2) R 0) :
    maninSymbol (Gamma0 N) g₁ P = maninSymbol (Gamma0 N) g₂ P := by
  have hmem : g₁ * g₂⁻¹ ∈ Gamma0 N := by
    rw [mem_Gamma0_iff_dvd]
    have hmul : (g₁ * g₂⁻¹) 1 0 = g₁ 1 0 * g₂ 1 1 - g₁ 1 1 * g₂ 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two]
      ring
    rw [hmul, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hcross
  have h := maninSymbol_mul_of_mem (R := R) (Γ := Gamma0 N) hmem g₂ P
  rw [mul_assoc, inv_mul_cancel, mul_one, binaryFormRep_zero_eq_one, one_apply_eq_self] at h
  exact h

/-- Identification of a `Γ₀(11)` Manin symbol `[g] ⊗ 1` with `[cosetRep11 k] ⊗ 1` from a
cross-product congruence modulo `11`. -/
theorem maninSymbol_cosetRep11_of_cross {R : Type*} [CommRing R] {g : SL(2, ℤ)}
    (k : Fin 12)
    (hcross : ((g 1 0 : ℤ) : ZMod 11) * ((cosetRep11 k 1 1 : ℤ) : ZMod 11) =
      ((g 1 1 : ℤ) : ZMod 11) * ((cosetRep11 k 1 0 : ℤ) : ZMod 11)) :
    maninSymbol (Gamma0 11) g (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 k) (oneFin12 R) :=
  maninSymbol_gamma0_eq_of_cross 11 hcross (oneFin12 R)

/-- Every weight-`2` Manin symbol `[g] ⊗ 1` for `Γ₀(11)` equals `[cosetRep11 k] ⊗ 1` for some
`k : Fin 12`. -/
theorem maninSymbol_gamma0_eleven_mem_cosetRep11 {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    ∃ k : Fin 12, maninSymbol (Gamma0 11) g (oneFin12 R) =
      maninSymbol (Gamma0 11) (cosetRep11 k) (oneFin12 R) := by
  by_cases hc : ((g 1 0 : ℤ) : ZMod 11) = 0
  · refine ⟨11, maninSymbol_cosetRep11_of_cross 11 ?_⟩
    simp [cosetRep11_11, hc]
  · let u : ZMod 11 := ((g 1 1 : ℤ) : ZMod 11) * ((g 1 0 : ℤ) : ZMod 11)⁻¹
    have hu : u.val < 11 := ZMod.val_lt u
    refine ⟨⟨u.val, by omega⟩, maninSymbol_cosetRep11_of_cross ⟨u.val, by omega⟩ ?_⟩
    have hne : (⟨u.val, by omega⟩ : Fin 12).1 ≠ 11 := by simp; omega
    rw [cosetRep11_lt _ hne]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ZMod.natCast_zmod_val,
      Int.cast_natCast, Int.cast_one, mul_one]
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    dsimp [u]
    rw [mul_left_comm, mul_inv_cancel₀ hc, mul_one]

end CosetRepresentatives

section CocycleMachinery

private def inv11Nat : ℕ → ℕ
  | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10
  | _ => 0

private def mod11Fin12 (c d : ZMod 11) : Fin 12 :=
  if c.val = 0 then 11
  else ⟨(d.val * inv11Nat c.val) % 11, by omega⟩

private lemma zmod11_mul_inv11Nat (x : ZMod 11) (hx : x ≠ 0) :
    x * (inv11Nat x.val : ZMod 11) = 1 := by
  fin_cases x <;> first | exact absurd rfl hx | (clear hx; dsimp [inv11Nat]; decide)

private lemma zmod11_inv_eq_inv11Nat (c : ZMod 11) : c⁻¹ = (inv11Nat c.val : ZMod 11) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_cases hc : c = 0
  · subst hc; simp [inv11Nat]
  · apply mul_left_cancel₀ hc
    rw [mul_inv_cancel₀ hc]
    exact (zmod11_mul_inv11Nat c hc).symm

private lemma mod11Fin12_eq_inv (c d : ZMod 11) :
    mod11Fin12 c d =
      if c = 0 then 11
      else ⟨(d * c⁻¹ : ZMod 11).val, by have := ZMod.val_lt (d * c⁻¹); omega⟩ := by
  dsimp [mod11Fin12]
  by_cases hc : c = 0
  · subst hc; simp
  · have hcv : c.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcv, ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    congr 1
    rw [zmod11_inv_eq_inv11Nat, ← ZMod.val_natCast 11 (d.val * inv11Nat c.val)]
    congr 1
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]

private def pLineToFin12 (p : { p : ZMod 11 × ZMod 11 // IsCoprime p.1 p.2 }) : Fin 12 :=
  mod11Fin12 p.1.1 p.1.2

private lemma pLineToFin12_respects
    {p q : { p : ZMod 11 × ZMod 11 // IsCoprime p.1 p.2 }}
    (hpq : projectiveLineSetoid 11 p q) :
    pLineToFin12 p = pLineToFin12 q := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [projectiveLineRel_iff_cross] at hpq
  dsimp [pLineToFin12]
  rw [mod11Fin12_eq_inv, mod11Fin12_eq_inv]
  by_cases hp0 : p.1.1 = 0
  · have hq0 : q.1.1 = 0 := by
      have hp2 : IsUnit p.1.2 := by
        rcases p.2 with ⟨a, b, hab⟩
        rw [hp0, mul_zero, zero_add] at hab
        exact isUnit_iff_ne_zero.mpr fun h ↦ by rw [h, mul_zero] at hab; exact one_ne_zero hab.symm
      have hmul : q.1.1 * p.1.2 = 0 := by simpa [hp0] using hpq
      exact hp2.mul_left_eq_zero.mp hmul
    simp [hp0, hq0]
  · have hq0 : q.1.1 ≠ 0 := by
      intro hq
      have hq2 : IsUnit q.1.2 := by
        rcases q.2 with ⟨a, b, hab⟩
        rw [hq, mul_zero, zero_add] at hab
        exact isUnit_iff_ne_zero.mpr fun h ↦ by rw [h, mul_zero] at hab; exact one_ne_zero hab.symm
      have hmul : q.1.2 * p.1.1 = 0 := by simpa [hq] using hpq.symm
      exact hp0 (hq2.mul_right_eq_zero.mp hmul)
    simp only [hp0, ↓reduceIte, hq0, Fin.mk.injEq, (ZMod.val_injective 11).eq_iff]
    calc
      p.1.2 * p.1.1⁻¹ = (q.1.1 * p.1.2) * (q.1.1 * p.1.1)⁻¹ := by field_simp
      _ = (q.1.2 * p.1.1) * (q.1.1 * p.1.1)⁻¹ := by rw [hpq]
      _ = q.1.2 * q.1.1⁻¹ := by field_simp

private noncomputable def cosetToFin12 (x : RightCosetSpace (Gamma0 11)) : Fin 12 :=
  Quotient.lift pLineToFin12 (fun _ _ h ↦ pLineToFin12_respects h) (gamma0RightCosetEquiv 11 x)

private lemma cosetToFin12_mk (g : SL(2, ℤ)) :
    cosetToFin12 (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) g) =
      mod11Fin12 (g 1 0 : ZMod 11) (g 1 1 : ZMod 11) := by
  simp [cosetToFin12, gamma0RightCosetEquiv_mk, pLineToFin12]

private def rightCosetAct (x : RightCosetSpace (Gamma0 11)) (g : PSL(2, ℤ)) :
    RightCosetSpace (Gamma0 11) :=
  Quotient.liftOn₂ x g
    (fun a b ↦ Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) (a * b))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      refine Quotient.sound ?_
      change (QuotientGroup.rightRel (Gamma0 11)) a₁ a₂ at ha
      change (QuotientGroup.rightRel (Gamma0 11)) (a₁ * b₁) (a₂ * b₂)
      rw [QuotientGroup.rightRel_apply] at ha ⊢
      have hb' : b₁⁻¹ * b₂ ∈ Subgroup.center SL(2, ℤ) := QuotientGroup.leftRel_apply.mp hb
      have hratio : (a₂ * b₂) * (a₁ * b₁)⁻¹ = a₂ * (b₂ * b₁⁻¹) * a₁⁻¹ := by
        rw [_root_.mul_inv_rev]; group
      rw [hratio]
      rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hb' with h1 | hn
      · have h21 : b₂ * b₁⁻¹ = 1 := by
          rw [← inv_mul_eq_one.mp h1, mul_inv_cancel]
        simpa [h21] using ha
      · have hb2 : b₂ = -b₁ := by
          simpa [mul_neg, mul_one] using congrArg (b₁ * ·) hn
        rw [hb2, neg_mul, mul_inv_cancel, mul_neg, mul_one, neg_mul, ← neg_one_mul (a₂ * a₁⁻¹)]
        exact Subgroup.mul_mem (Gamma0 11) neg_one_mem_Gamma0 ha)

private lemma rightCosetAct_one (x : RightCosetSpace (Gamma0 11)) : rightCosetAct x 1 = x :=
  Quotient.inductionOn x fun a ↦ by
    change Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) (a * 1) = _; rw [mul_one]

private lemma rightCosetAct_mul (x : RightCosetSpace (Gamma0 11)) (g₁ g₂ : PSL(2, ℤ)) :
    rightCosetAct x (g₁ * g₂) = rightCosetAct (rightCosetAct x g₁) g₂ :=
  Quotient.inductionOn x fun a ↦ Quotient.inductionOn g₁ fun b₁ ↦
    Quotient.inductionOn g₂ fun b₂ ↦ by
      change Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) (a * (b₁ * b₂)) =
        Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) ((a * b₁) * b₂)
      rw [mul_assoc]

private lemma rightCosetAct_one_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) :
    rightCosetAct (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) 1) (γ : PSL(2, ℤ)) =
      Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) 1 := by
  refine Quotient.sound ?_
  change (QuotientGroup.rightRel (Gamma0 11)) (1 * γ) 1
  rw [QuotientGroup.rightRel_apply]
  simpa using inv_mem hγ

private structure SemiDir11 where
  coc : RightCosetSpace (Gamma0 11) → ℤ
  elt : PSL(2, ℤ)

private instance instMulSemiDir11 : Mul SemiDir11 where
  mul x y := ⟨fun q ↦ x.coc q + y.coc (rightCosetAct q x.elt), x.elt * y.elt⟩

private instance instOneSemiDir11 : One SemiDir11 where
  one := ⟨0, 1⟩

private instance instMonoidSemiDir11 : Monoid SemiDir11 where
  mul_assoc a b c := by
    rcases a with ⟨ac, ae⟩; rcases b with ⟨bc, be⟩; rcases c with ⟨cc, ce⟩
    refine congrArg₂ SemiDir11.mk ?_ (mul_assoc _ _ _)
    ext q
    change _ + _ + cc (rightCosetAct q (ae * be)) = _ + (_ + _)
    rw [rightCosetAct_mul]; ring
  one_mul a := by
    rcases a with ⟨ac, ae⟩
    refine congrArg₂ SemiDir11.mk ?_ (one_mul _)
    ext q
    change (0 : RightCosetSpace (Gamma0 11) → ℤ) q + ac (rightCosetAct q (1 : PSL(2, ℤ))) = ac q
    rw [rightCosetAct_one]; simp
  mul_one a := by
    rcases a with ⟨ac, ae⟩
    refine congrArg₂ SemiDir11.mk ?_ (mul_one _)
    ext q
    change _ + (0 : RightCosetSpace (Gamma0 11) → ℤ) _ = _
    simp

private noncomputable def psl2zSemiDirHom (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0) :
    PSL(2, ℤ) →* SemiDir11 :=
  psl2zLift
    ⟨fun x ↦ f (cosetToFin12 x), (S : PSL(2, ℤ))⟩
    ⟨0, ((T : PSL(2, ℤ)) * S)⟩
    (by
      rw [sq]
      change (⟨fun x ↦ f (cosetToFin12 x) +
          f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))),
        (S : PSL(2, ℤ)) * (S : PSL(2, ℤ))⟩ : SemiDir11) = ⟨0, 1⟩
      refine congrArg₂ SemiDir11.mk (funext hf) ?_
      rw [← sq, TauCeti.ModularGroup.coe_S_sq])
    (by
      rw [pow_three]
      change (⟨fun q ↦ (0 : RightCosetSpace (Gamma0 11) → ℤ) q +
          ((0 : RightCosetSpace (Gamma0 11) → ℤ) _ + (0 : RightCosetSpace (Gamma0 11) → ℤ) _),
        ((T : PSL(2, ℤ)) * S) * (((T : PSL(2, ℤ)) * S) * ((T : PSL(2, ℤ)) * S))⟩ : SemiDir11) =
        ⟨0, 1⟩
      refine congrArg₂ SemiDir11.mk (by ext q; simp) ?_
      rw [← pow_three, TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three])

private lemma psl2zSemiDirHom_elt (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (g : PSL(2, ℤ)) :
    (psl2zSemiDirHom f hf g).elt = g := by
  let proj : SemiDir11 →* PSL(2, ℤ) :=
    { toFun := SemiDir11.elt
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcomp : proj.comp (psl2zSemiDirHom f hf) = MonoidHom.id PSL(2, ℤ) := by
    have huniq := existsUnique_monoidHom_psl2z_of_S_TS (S : PSL(2, ℤ)) ((T : PSL(2, ℤ)) * S)
      TauCeti.ModularGroup.coe_S_sq TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three
    have h1 : (proj.comp (psl2zSemiDirHom f hf)) (S : PSL(2, ℤ)) = (S : PSL(2, ℤ)) ∧
        (proj.comp (psl2zSemiDirHom f hf)) ((T : PSL(2, ℤ)) * S) = (T : PSL(2, ℤ)) * S := by
      simp [proj, psl2zSemiDirHom, psl2zLift_coe_S, psl2zLift_coe_T_mul_coe_S]
    have h2 : (MonoidHom.id PSL(2, ℤ)) (S : PSL(2, ℤ)) = (S : PSL(2, ℤ)) ∧
        (MonoidHom.id PSL(2, ℤ)) ((T : PSL(2, ℤ)) * S) = (T : PSL(2, ℤ)) * S :=
      ⟨rfl, rfl⟩
    exact huniq.unique h1 h2
  exact DFunLike.congr_fun hcomp g

private noncomputable def gamma0ElevenCocHom (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0) :
    Gamma0 11 →* Multiplicative ℤ where
  toFun γ := Multiplicative.ofAdd
    ((psl2zSemiDirHom f hf (γ : SL(2, ℤ))).coc
      (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) 1))
  map_one' := by
    change Multiplicative.ofAdd ((psl2zSemiDirHom f hf (1 : PSL(2, ℤ))).coc _) = 1
    rw [map_one]; rfl
  map_mul' γ₁ γ₂ := by
    change Multiplicative.ofAdd ((psl2zSemiDirHom f hf (((γ₁ : SL(2, ℤ)) *
      (γ₂ : SL(2, ℤ)) : SL(2, ℤ)) : PSL(2, ℤ))).coc _) = _
    have hmul : (((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ)) : SL(2, ℤ)) : PSL(2, ℤ)) =
        ((γ₁ : SL(2, ℤ)) : PSL(2, ℤ)) * ((γ₂ : SL(2, ℤ)) : PSL(2, ℤ)) := by simp
    rw [hmul, map_mul]
    change Multiplicative.ofAdd
      ((psl2zSemiDirHom f hf (γ₁ : SL(2, ℤ))).coc _ +
        (psl2zSemiDirHom f hf (γ₂ : SL(2, ℤ))).coc (rightCosetAct _ _)) = _
    rw [psl2zSemiDirHom_elt, rightCosetAct_one_of_mem γ₁.2]; rfl

private def cocEval (φ : Gamma0 11 →* Multiplicative ℤ) (γ : Gamma0 11) : ℤ :=
  Multiplicative.toAdd (φ γ)

private lemma cocEval_one (φ : Gamma0 11 →* Multiplicative ℤ) : cocEval φ 1 = 0 := by simp [cocEval]

private lemma cocEval_mul (φ : Gamma0 11 →* Multiplicative ℤ) (γ₁ γ₂ : Gamma0 11) :
    cocEval φ (γ₁ * γ₂) = cocEval φ γ₁ + cocEval φ γ₂ := by simp [cocEval]

private lemma cocEval_inv (φ : Gamma0 11 →* Multiplicative ℤ) (γ : Gamma0 11) :
    cocEval φ γ⁻¹ = -cocEval φ γ := by simp [cocEval]

private lemma cocEval_zpow (φ : Gamma0 11 →* Multiplicative ℤ) (γ : Gamma0 11) (n : ℤ) :
    cocEval φ (γ ^ n) = n * cocEval φ γ := by simp [cocEval]

private lemma cocEval_pow (φ : Gamma0 11 →* Multiplicative ℤ) (γ : Gamma0 11) (n : ℕ) :
    cocEval φ (γ ^ n) = n * cocEval φ γ := by simp [cocEval]

private lemma cocEval_gamma0ElevenCocHom (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (γ : Gamma0 11) :
    cocEval (gamma0ElevenCocHom f hf) γ =
      (psl2zSemiDirHom f hf (γ : SL(2, ℤ))).coc
        (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) 1) := rfl

private lemma psl2zSemiDirHom_coc_mul (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (g₁ g₂ : PSL(2, ℤ)) (x : RightCosetSpace (Gamma0 11)) :
    (psl2zSemiDirHom f hf (g₁ * g₂)).coc x =
      (psl2zSemiDirHom f hf g₁).coc x +
        (psl2zSemiDirHom f hf g₂).coc (rightCosetAct x g₁) := by
  rw [map_mul]
  change (psl2zSemiDirHom f hf g₁).coc x +
    (psl2zSemiDirHom f hf g₂).coc (rightCosetAct x (psl2zSemiDirHom f hf g₁).elt) = _
  rw [psl2zSemiDirHom_elt]

private lemma psl2zSemiDirHom_coc_S (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (x : RightCosetSpace (Gamma0 11)) :
    (psl2zSemiDirHom f hf (S : PSL(2, ℤ))).coc x = f (cosetToFin12 x) := by
  dsimp [psl2zSemiDirHom]; rw [psl2zLift_coe_S]

private lemma psl2zSemiDirHom_coc_U (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (x : RightCosetSpace (Gamma0 11)) :
    (psl2zSemiDirHom f hf ((T : PSL(2, ℤ)) * S)).coc x = 0 := by
  dsimp [psl2zSemiDirHom]; rw [psl2zLift_coe_T_mul_coe_S]; rfl

private lemma psl2zSemiDirHom_coc_T (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (x : RightCosetSpace (Gamma0 11)) :
    (psl2zSemiDirHom f hf (T : PSL(2, ℤ))).coc x =
      f (cosetToFin12 (rightCosetAct x ((T : PSL(2, ℤ)) * S))) := by
  have hT : (T : PSL(2, ℤ)) = ((T : PSL(2, ℤ)) * S) * (S : PSL(2, ℤ)) := by
    rw [mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, mul_one]
  conv_lhs =>
    rw [hT, psl2zSemiDirHom_coc_mul, psl2zSemiDirHom_coc_U, zero_add, psl2zSemiDirHom_coc_S]

private lemma psl2zSemiDirHom_coc_T_inv (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (x : RightCosetSpace (Gamma0 11)) :
    (psl2zSemiDirHom f hf (T : PSL(2, ℤ))⁻¹).coc x = f (cosetToFin12 x) := by
  have hTinv : (T : PSL(2, ℤ))⁻¹ = (S : PSL(2, ℤ)) * ((T : PSL(2, ℤ)) * S) ^ 2 := by
    calc
      (T : PSL(2, ℤ))⁻¹ = ((T : PSL(2, ℤ)) * S * S)⁻¹ := by
        rw [mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, mul_one]
      _ = (S : PSL(2, ℤ))⁻¹ * ((T : PSL(2, ℤ)) * S)⁻¹ := mul_inv_rev _ _
      _ = (S : PSL(2, ℤ)) * ((T : PSL(2, ℤ)) * S) ^ 2 := by
        rw [TauCeti.ModularGroup.coe_S_inv, TauCeti.ModularGroup.coe_T_mul_coe_S_inv]
  rw [hTinv, psl2zSemiDirHom_coc_mul, psl2zSemiDirHom_coc_S, sq, psl2zSemiDirHom_coc_mul,
    psl2zSemiDirHom_coc_U, psl2zSemiDirHom_coc_U, add_zero, add_zero]

private lemma coc_T_inv_pow (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (n : ℕ) (x : RightCosetSpace (Gamma0 11)) :
    (psl2zSemiDirHom f hf ((T : PSL(2, ℤ))⁻¹ ^ n)).coc x =
      ∑ j ∈ Finset.range n, f (cosetToFin12 (rightCosetAct x ((T : PSL(2, ℤ))⁻¹ ^ j))) := by
  induction n generalizing x with
  | zero => change (psl2zSemiDirHom f hf (1 : PSL(2, ℤ))).coc x = 0; rw [map_one]; rfl
  | succ n ih =>
    rw [pow_succ', psl2zSemiDirHom_coc_mul, psl2zSemiDirHom_coc_T_inv, ih,
      Finset.sum_range_succ']
    simp only [pow_zero, rightCosetAct_one, pow_succ', ← rightCosetAct_mul]; rw [add_comm]

private inductive PslOp : Type
  | S : PslOp
  | Tinv (n : ℕ) : PslOp

private def pslOpPSL : PslOp → PSL(2, ℤ)
  | .S => (S : PSL(2, ℤ))
  | .Tinv n => (T : PSL(2, ℤ))⁻¹ ^ n

private def pslWordPSL : List PslOp → PSL(2, ℤ)
  | [] => 1
  | op :: rest => pslOpPSL op * pslWordPSL rest

private def cocWordEval (f : Fin 12 → ℤ) (c d : ZMod 11) : List PslOp → ℤ
  | [] => 0
  | .S :: rest => f (mod11Fin12 c d) + cocWordEval f d (-c) rest
  | .Tinv n :: rest =>
    (∑ j ∈ Finset.range n, f (mod11Fin12 c (d - (j : ZMod 11) * c))) +
      cocWordEval f c (d - (n : ZMod 11) * c) rest

private lemma cocWordEval_eq_gen (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (L : List PslOp) (g : SL(2, ℤ)) :
    (psl2zSemiDirHom f hf (pslWordPSL L)).coc
        (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) g) =
      cocWordEval f (g 1 0 : ZMod 11) (g 1 1 : ZMod 11) L := by
  induction L generalizing g with
  | nil =>
    change (psl2zSemiDirHom f hf (1 : PSL(2, ℤ))).coc _ = 0
    rw [map_one]; rfl
  | cons op rest ih =>
    cases op with
    | S =>
      dsimp [pslWordPSL, pslOpPSL, cocWordEval]
      rw [psl2zSemiDirHom_coc_mul, psl2zSemiDirHom_coc_S, cosetToFin12_mk]
      have hact : rightCosetAct (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) g)
          (S : PSL(2, ℤ)) = Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) (g * S) := rfl
      rw [hact, ih (g * S)]
      have h10 : ((g * S : SL(2, ℤ)) 1 0 : ZMod 11) = (g 1 1 : ZMod 11) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S]
      have h11 : ((g * S : SL(2, ℤ)) 1 1 : ZMod 11) = -(g 1 0 : ZMod 11) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S]
      rw [h10, h11]
    | Tinv n =>
      dsimp [pslWordPSL, pslOpPSL, cocWordEval]
      rw [psl2zSemiDirHom_coc_mul, coc_T_inv_pow]
      have hpowSL : ∀ k : ℕ, ((T⁻¹ ^ k : SL(2, ℤ)) : PSL(2, ℤ)) = (T : PSL(2, ℤ))⁻¹ ^ k := by
        intro k
        simp only [QuotientGroup.mk_pow, QuotientGroup.mk_inv]
      have hTinv_row : ∀ k : ℕ,
          ((g * T⁻¹ ^ k) 1 0 : ZMod 11) = (g 1 0 : ZMod 11) ∧
          ((g * T⁻¹ ^ k) 1 1 : ZMod 11) =
            (g 1 1 : ZMod 11) - (k : ZMod 11) * (g 1 0 : ZMod 11) := by
        intro k
        have hpow : (T⁻¹ ^ k : SL(2, ℤ)) = T ^ (-(k : ℤ)) := by
          rw [inv_pow, _root_.zpow_neg, zpow_natCast]
        have hM : ((g * T⁻¹ ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            (g : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -(k : ℤ); 0, 1] := by
          rw [Matrix.SpecialLinearGroup.coe_mul, hpow, coe_T_zpow]
        constructor
        · have h0 : (g * T⁻¹ ^ k) 1 0 = g 1 0 := by
            rw [hM]; simp [Matrix.mul_apply, Fin.sum_univ_two]
          rw [h0]
        · have h1 : (g * T⁻¹ ^ k) 1 1 = g 1 1 - (k : ℤ) * g 1 0 := by
            rw [hM]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
          rw [h1]
          push_cast
          ring
      have hact : rightCosetAct (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) g)
          ((T : PSL(2, ℤ))⁻¹ ^ n) =
          Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) (g * T⁻¹ ^ n) := by rw [← hpowSL n]; rfl
      rw [hact, ih (g * T⁻¹ ^ n), (hTinv_row n).1, (hTinv_row n).2]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hpowSL j]
      change f (cosetToFin12
        (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) (g * T⁻¹ ^ j))) = _
      rw [cosetToFin12_mk, (hTinv_row j).1, (hTinv_row j).2]

private lemma cocWordEval_eq (f : Fin 12 → ℤ)
    (hf : ∀ x : RightCosetSpace (Gamma0 11),
      f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0)
    (L : List PslOp) :
    (psl2zSemiDirHom f hf (pslWordPSL L)).coc
        (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) 1) =
      cocWordEval f 0 1 L := by
  simpa using cocWordEval_eq_gen f hf L 1

private def fbVec : Fin 12 → ℤ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -1
  | 6 => -1 | 7 => 0 | 8 => 1 | 9 => 1 | 10 => 0 | 11 => 0

private def fcVec : Fin 12 → ℤ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 0
  | 6 => 0 | 7 => -1 | 8 => -1 | 9 => 0 | 10 => 0 | 11 => 0

private lemma cosetToFin12_mul_S_eq (g : SL(2, ℤ)) :
    cosetToFin12 (rightCosetAct (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) g)
      (S : PSL(2, ℤ))) =
      mod11Fin12 (g 1 1 : ZMod 11) (-g 1 0 : ZMod 11) := by
  change cosetToFin12 (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) (g * S)) = _
  rw [cosetToFin12_mk]
  congr 1 <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S]

private lemma pLineToFin12_S_act_add_eq_zero (f : Fin 12 → ℤ)
    (hf : ∀ c d : ZMod 11, f (mod11Fin12 c d) + f (mod11Fin12 d (-c)) = 0)
    (x : RightCosetSpace (Gamma0 11)) :
    f (cosetToFin12 x) + f (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0 := by
  induction x using Quotient.inductionOn with
  | h g =>
    rw [cosetToFin12_mk, cosetToFin12_mul_S_eq]
    exact hf _ _

private lemma fbVec_S_aux :
    ∀ c d : ZMod 11, fbVec (mod11Fin12 c d) + fbVec (mod11Fin12 d (-c)) = 0 := by
  intro c d
  fin_cases c <;> fin_cases d <;> (dsimp [mod11Fin12, inv11Nat, fbVec]; decide)

private lemma fcVec_S_aux :
    ∀ c d : ZMod 11, fcVec (mod11Fin12 c d) + fcVec (mod11Fin12 d (-c)) = 0 := by
  intro c d
  fin_cases c <;> fin_cases d <;> (dsimp [mod11Fin12, inv11Nat, fcVec]; decide)

private lemma fbVec_S (x : RightCosetSpace (Gamma0 11)) :
    fbVec (cosetToFin12 x) + fbVec (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0 :=
  pLineToFin12_S_act_add_eq_zero fbVec fbVec_S_aux x

private lemma fcVec_S (x : RightCosetSpace (Gamma0 11)) :
    fcVec (cosetToFin12 x) + fcVec (cosetToFin12 (rightCosetAct x (S : PSL(2, ℤ)))) = 0 :=
  pLineToFin12_S_act_add_eq_zero fcVec fcVec_S_aux x

private def gamma0ElevenT0 : SL(2, ℤ) := ⟨!![1, 0; 11, 1], by decide⟩

private def gamma0ElevenG2 : SL(2, ℤ) := ⟨!![-5, -1; 11, 2], by decide⟩

private def gamma0ElevenG3 : SL(2, ℤ) := ⟨!![4, -1; -11, 3], by decide⟩

private lemma gamma0ElevenT0_mem : gamma0ElevenT0 ∈ Gamma0 11 := by rw [mem_Gamma0_iff_dvd]; decide

private lemma gamma0ElevenG2_mem : gamma0ElevenG2 ∈ Gamma0 11 := by rw [mem_Gamma0_iff_dvd]; decide

private lemma gamma0ElevenG3_mem : gamma0ElevenG3 ∈ Gamma0 11 := by rw [mem_Gamma0_iff_dvd]; decide

private lemma gamma0ElevenT_mem : (T : SL(2, ℤ)) ∈ Gamma0 11 := by
  rw [mem_Gamma0_iff_dvd]; simp [ModularGroup.T]

private lemma gamma0ElevenG2_smul_zero :
    mapGL ℚ gamma0ElevenG2 • ((0 : ℚ) : OnePoint ℚ) = ((-1 / 2 : ℚ) : OnePoint ℚ) := by
  have hM : ((gamma0ElevenG2 * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 5; 2, -11] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  calc
    mapGL ℚ gamma0ElevenG2 • ((0 : ℚ) : OnePoint ℚ)
        = mapGL ℚ (gamma0ElevenG2 * S) • (∞ : OnePoint ℚ) := by
          rw [map_mul, mul_smul, mapGL_S_smul_infty]
    _ = ((-1 / 2 : ℚ) : OnePoint ℚ) := by
          rw [OnePoint.smul_infty_eq_ite, mapGL_coe_matrix,
            Matrix.SpecialLinearGroup.map_apply_coe, hM]
          simp

private lemma gamma0ElevenG3_smul_zero :
    mapGL ℚ gamma0ElevenG3 • ((0 : ℚ) : OnePoint ℚ) = ((-1 / 3 : ℚ) : OnePoint ℚ) := by
  have hM : ((gamma0ElevenG3 * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -4; 3, 11] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  calc
    mapGL ℚ gamma0ElevenG3 • ((0 : ℚ) : OnePoint ℚ)
        = mapGL ℚ (gamma0ElevenG3 * S) • (∞ : OnePoint ℚ) := by
          rw [map_mul, mul_smul, mapGL_S_smul_infty]
    _ = ((-1 / 3 : ℚ) : OnePoint ℚ) := by
          rw [OnePoint.smul_infty_eq_ite, mapGL_coe_matrix,
            Matrix.SpecialLinearGroup.map_apply_coe, hM]
          simp

private lemma cosetToFin12_one_TS :
    cosetToFin12 (rightCosetAct (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) 1)
      ((T : PSL(2, ℤ)) * S)) = 0 := by
  have hTS : ((T : PSL(2, ℤ)) * S) = ((T * S : SL(2, ℤ)) : PSL(2, ℤ)) := by simp
  rw [hTS]
  change cosetToFin12 (Quotient.mk (QuotientGroup.rightRel (Gamma0 11)) (1 * (T * S))) = 0
  rw [one_mul, cosetToFin12_mk]
  have h10 : ((T * S : SL(2, ℤ)) 1 0 : ZMod 11) = 1 := by
    simp [ModularGroup.T, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((T * S : SL(2, ℤ)) 1 1 : ZMod 11) = 0 := by
    simp [ModularGroup.T, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h10, h11]
  dsimp [mod11Fin12, inv11Nat]; decide

private lemma fbVec_T_zero :
    cocEval (gamma0ElevenCocHom fbVec fbVec_S) ⟨T, gamma0ElevenT_mem⟩ = 0 := by
  rw [cocEval_gamma0ElevenCocHom, psl2zSemiDirHom_coc_T, cosetToFin12_one_TS]; rfl

private lemma fcVec_T_zero :
    cocEval (gamma0ElevenCocHom fcVec fcVec_S) ⟨T, gamma0ElevenT_mem⟩ = 0 := by
  rw [cocEval_gamma0ElevenCocHom, psl2zSemiDirHom_coc_T, cosetToFin12_one_TS]; rfl

private lemma coe_neg_psl2z (g : SL(2, ℤ)) :
    ((-g : SL(2, ℤ)) : PSL(2, ℤ)) = (g : PSL(2, ℤ)) := by
  rw [← neg_one_mul g, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff (-1 : SL(2, ℤ))).mpr
      (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)),
    one_mul]

private lemma psl2z_T0_word :
    (gamma0ElevenT0 : PSL(2, ℤ)) = pslWordPSL [.S, .Tinv 11, .S] := by
  have h : -gamma0ElevenT0 = S * (T⁻¹ ^ 11 * (S * 1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  simp only [pslWordPSL, pslOpPSL]
  simpa [coe_neg_psl2z] using congrArg (fun M : SL(2, ℤ) ↦ (M : PSL(2, ℤ))) h

private lemma psl2z_G2_word :
    (gamma0ElevenG2 : PSL(2, ℤ)) =
      pslWordPSL [.Tinv 1, .S, .Tinv 2, .S, .Tinv 6, .S] := by
  have h : -gamma0ElevenG2 =
      T⁻¹ ^ 1 * ((-S) * (T⁻¹ ^ 2 * ((-S) * (T⁻¹ ^ 6 * ((-S) * 1))))) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  simp only [pslWordPSL, pslOpPSL]
  simpa [coe_neg_psl2z] using congrArg (fun M : SL(2, ℤ) ↦ (M : PSL(2, ℤ))) h

private lemma psl2z_G3_word :
    (gamma0ElevenG3 : PSL(2, ℤ)) =
      pslWordPSL [.Tinv 1, .S, .Tinv 2, .S, .Tinv 3, .S, .Tinv 2, .S, .Tinv 2, .S, .Tinv 1] := by
  have h : gamma0ElevenG3 =
      T⁻¹ ^ 1 * ((-S) * (T⁻¹ ^ 2 * ((-S) * (T⁻¹ ^ 3 * ((-S) *
        (T⁻¹ ^ 2 * ((-S) * (T⁻¹ ^ 2 * ((-S) * (T⁻¹ ^ 1 * 1)))))))))) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  simp only [pslWordPSL, pslOpPSL]
  simpa [coe_neg_psl2z] using congrArg (fun M : SL(2, ℤ) ↦ (M : PSL(2, ℤ))) h

private lemma fbVec_T0_zero :
    cocEval (gamma0ElevenCocHom fbVec fbVec_S) ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0 := by
  rw [cocEval_gamma0ElevenCocHom, psl2z_T0_word, cocWordEval_eq]; decide +kernel

private lemma fcVec_T0_zero :
    cocEval (gamma0ElevenCocHom fcVec fcVec_S) ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0 := by
  rw [cocEval_gamma0ElevenCocHom, psl2z_T0_word, cocWordEval_eq]; decide +kernel

private lemma fbVec_G2_eval :
    cocEval (gamma0ElevenCocHom fbVec fbVec_S) ⟨gamma0ElevenG2, gamma0ElevenG2_mem⟩ = -1 := by
  rw [cocEval_gamma0ElevenCocHom, psl2z_G2_word, cocWordEval_eq]; decide +kernel

private lemma fcVec_G2_eval :
    cocEval (gamma0ElevenCocHom fcVec fcVec_S) ⟨gamma0ElevenG2, gamma0ElevenG2_mem⟩ = 2 := by
  rw [cocEval_gamma0ElevenCocHom, psl2z_G2_word, cocWordEval_eq]; decide +kernel

private lemma fbVec_G3_eval :
    cocEval (gamma0ElevenCocHom fbVec fbVec_S) ⟨gamma0ElevenG3, gamma0ElevenG3_mem⟩ = -3 := by
  rw [cocEval_gamma0ElevenCocHom, psl2z_G3_word, cocWordEval_eq]; decide +kernel

private lemma fcVec_G3_eval :
    cocEval (gamma0ElevenCocHom fcVec fcVec_S) ⟨gamma0ElevenG3, gamma0ElevenG3_mem⟩ = 1 := by
  rw [cocEval_gamma0ElevenCocHom, psl2z_G3_word, cocWordEval_eq]; decide +kernel

private lemma eq_neg_one_pow_mul_T_zpow_of_c_eq_zero {m : SL(2, ℤ)} (hm : m 1 0 = 0) :
    ∃ (e : ℕ) (k : ℤ), m = (-1 : SL(2, ℤ)) ^ e * T ^ k := by
  have hdet : m 0 0 * m 1 1 = 1 := by
    have hd := m.det_coe
    rw [Matrix.det_fin_two, hm, mul_zero, sub_zero] at hd
    exact hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · refine ⟨0, m 0 1, Subtype.ext ?_⟩
    have hT : ((T ^ m 0 1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, m 0 1; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T_zpow]
    rw [pow_zero, one_mul, hT]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, hm]
  · refine ⟨1, -m 0 1, Subtype.ext ?_⟩
    have hT : ((T ^ (-m 0 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, -m 0 1; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T_zpow]
    rw [pow_one, Matrix.SpecialLinearGroup.coe_mul, hT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, hm, Matrix.mul_apply, Fin.sum_univ_two]

private lemma S_mul_T_zpow_mul_S_inv (k : ℤ) :
    S * T ^ k * S⁻¹ = ⟨!![1, 0; -k, 1], by simp⟩ := by
  apply Subtype.ext
  have hTk : ((T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T_zpow]
  have hSinv : ((S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hTk, hSinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, coe_S]

private lemma gamma0Eleven_T0_zpow (n : ℤ) :
    (gamma0ElevenT0 ^ n : SL(2, ℤ)) = ⟨!![1, 0; 11 * n, 1], by simp⟩ := by
  have hSconj : S⁻¹ * gamma0ElevenT0 * S = T ^ (-11 : ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hpow : S⁻¹ * (gamma0ElevenT0 ^ n) * S = (S⁻¹ * gamma0ElevenT0 * S) ^ n := by
    simpa using map_zpow (MulAut.conj S⁻¹) gamma0ElevenT0 n
  rw [hSconj, ← _root_.zpow_mul] at hpow
  have hmul := congrArg (fun M : SL(2, ℤ) ↦ S * M * S⁻¹) hpow
  have hleft : S * (S⁻¹ * gamma0ElevenT0 ^ n * S) * S⁻¹ = gamma0ElevenT0 ^ n := by group
  rw [hleft] at hmul
  rw [hmul, S_mul_T_zpow_mul_S_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma cocEval_neg_one_eq_zero (φ : Gamma0 11 →* Multiplicative ℤ) :
    cocEval φ ⟨-1, neg_one_mem_Gamma0⟩ = 0 := by
  have h2 : (2 : ℤ) * cocEval φ ⟨-1, neg_one_mem_Gamma0⟩ = 0 := by
    rw [← Nat.cast_ofNat, ← cocEval_pow]
    have hsq : (⟨-1, neg_one_mem_Gamma0⟩ : Gamma0 11) ^ (2 : ℕ) = 1 := by
      ext i j; simp [sq]
    rw [hsq, cocEval_one]
  omega

private lemma gamma0Eleven_cusp_dichotomy (x : OnePoint ℚ) :
    (∃ γ : Gamma0 11, mapGL ℚ (γ : SL(2, ℤ)) • ∞ = x) ∨
      (∃ γ : Gamma0 11, mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) = x) := by
  let g := ratToSL2Z x
  by_cases hg : g ∈ Gamma0 11
  · exact Or.inl ⟨⟨g, hg⟩, mapGL_ratToSL2Z_smul_infty x⟩
  · right
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hndvd : ¬ (11 : ℤ) ∣ g 1 0 := by rwa [mem_Gamma0_iff_dvd] at hg
    have hgcd_g : Int.gcd (g 1 0) 11 = 1 := by
      have h1 : Int.gcd (g 1 0) 11 ∣ 11 := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      rcases (Nat.dvd_prime Fact.out).mp h1 with h | h
      · exact h
      · exfalso
        have hd : (11 : ℤ) ∣ g 1 0 := by
          have hd0 := Int.gcd_dvd_left (g 1 0) 11
          rwa [h] at hd0
        exact hndvd hd
    have hgcd_S : Int.gcd (S 1 0) 11 = 1 := by decide
    have hlab : gamma0CuspLabel 11 g = gamma0CuspLabel 11 S :=
      (gamma0CuspLabel_eq_iff_gcd_eq_of_squarefree
        (Prime.squarefree (Nat.prime_iff.mp Fact.out)) g S).mpr
        (hgcd_g.trans hgcd_S.symm)
    have horb := (gamma0CuspLabel_eq_iff g S).mp hlab
    obtain ⟨h, hh, hc0⟩ := (Subgroup.cuspOrbitOfSL2Z_eq_iff (H := Gamma0 11) g S).mp horb
    refine ⟨⟨h, hh⟩, ?_⟩
    have hfix : mapGL ℚ (g⁻¹ * h * S) • (∞ : OnePoint ℚ) = ∞ := by
      rw [OnePoint.smul_infty_eq_self_iff, mapGL_coe_matrix,
        Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, algebraMap_int_eq,
        eq_intCast, Int.cast_eq_zero]
      exact hc0
    rw [map_mul, mul_smul, mapGL_S_smul_infty] at hfix
    have hact := congrArg (mapGL ℚ g • ·) hfix
    rw [← mul_smul, ← map_mul, mul_inv_cancel_left, mapGL_ratToSL2Z_smul_infty] at hact
    exact hact

private lemma gamma0Eleven_cusp_disjoint {γ₁ γ₂ : Gamma0 11} :
    mapGL ℚ (γ₁ : SL(2, ℤ)) • (∞ : OnePoint ℚ) ≠
      mapGL ℚ (γ₂ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) := by
  intro heq
  have heq' : mapGL ℚ (((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) * S) • (∞ : OnePoint ℚ) = ∞ := by
    have h0 : mapGL ℚ ((γ₂ : SL(2, ℤ)) * S) • (∞ : OnePoint ℚ) =
        mapGL ℚ (γ₁ : SL(2, ℤ)) • (∞ : OnePoint ℚ) := by
      rw [map_mul, mul_smul, mapGL_S_smul_infty, heq]
    have h1 := congrArg (mapGL ℚ ((γ₁⁻¹ : Gamma0 11) : SL(2, ℤ)) • ·) h0
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, Subgroup.coe_inv, inv_mul_cancel,
      map_one, one_smul] at h1
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
    exact h1
  have hc0 : (((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) * S) 1 0 = 0 := by
    have h10 := OnePoint.smul_infty_eq_self_iff.mp heq'
    rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h10
    exact h10
  have h11 : ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S] using hc0
  have h10 : (11 : ℤ) ∣ ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) 1 0 :=
    (mem_Gamma0_iff_dvd).mp (γ₁⁻¹ * γ₂).2
  have hdet : ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) 0 0 *
      ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) 1 1 -
      ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) 0 1 *
      ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)).det_coe
  rw [h11, mul_zero, zero_sub] at hdet
  have hdvd1 : (11 : ℤ) ∣ 1 := by
    rw [← hdet]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right h10 _)
  norm_num at hdvd1

private lemma cocEval_unique_infty (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    {γ₁ γ₂ : Gamma0 11} (heq : mapGL ℚ (γ₁ : SL(2, ℤ)) • (∞ : OnePoint ℚ) =
      mapGL ℚ (γ₂ : SL(2, ℤ)) • (∞ : OnePoint ℚ)) :
    cocEval φ γ₁ = cocEval φ γ₂ := by
  have hfix : mapGL ℚ ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) • (∞ : OnePoint ℚ) = ∞ := by
    have h0 := congrArg (mapGL ℚ ((γ₁⁻¹ : Gamma0 11) : SL(2, ℤ)) • ·) heq
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, Subgroup.coe_inv, inv_mul_cancel,
      map_one, one_smul] at h0
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    exact h0.symm
  have hc0 : ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) 1 0 = 0 := by
    have h10 := OnePoint.smul_infty_eq_self_iff.mp hfix
    rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h10
    exact h10
  obtain ⟨e, k, hek⟩ := eq_neg_one_pow_mul_T_zpow_of_c_eq_zero hc0
  have hmem : γ₁⁻¹ * γ₂ = (⟨-1, neg_one_mem_Gamma0⟩ : Gamma0 11) ^ e *
      (⟨T, gamma0ElevenT_mem⟩ : Gamma0 11) ^ k := by
    ext i j; simp [hek]
  have h0 : cocEval φ (γ₁⁻¹ * γ₂) = 0 := by
    rw [hmem, cocEval_mul, cocEval_pow, cocEval_zpow, cocEval_neg_one_eq_zero, hT]
    ring
  rw [cocEval_mul, cocEval_inv] at h0
  omega

private lemma cocEval_unique_zero (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0)
    {γ₁ γ₂ : Gamma0 11}
    (heq : mapGL ℚ (γ₁ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
      mapGL ℚ (γ₂ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ)) :
    cocEval φ γ₁ = cocEval φ γ₂ := by
  have hfix : mapGL ℚ (S⁻¹ * ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) * S) • (∞ : OnePoint ℚ) =
      ∞ := by
    have h0 : mapGL ℚ ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
        ((0 : ℚ) : OnePoint ℚ) := by
      have h' := congrArg (mapGL ℚ ((γ₁⁻¹ : Gamma0 11) : SL(2, ℤ)) • ·) heq
      rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, Subgroup.coe_inv, inv_mul_cancel,
        map_one, one_smul] at h'
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      exact h'.symm
    have hSinv : mapGL ℚ S⁻¹ • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
      rw [← mapGL_S_smul_infty (K := ℚ), smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    calc
      mapGL ℚ (S⁻¹ * ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) * S) • (∞ : OnePoint ℚ)
          = mapGL ℚ S⁻¹ • (mapGL ℚ ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) •
              (mapGL ℚ S • (∞ : OnePoint ℚ))) := by
            simp only [map_mul, mul_smul]
      _ = mapGL ℚ S⁻¹ • ((0 : ℚ) : OnePoint ℚ) := by rw [mapGL_S_smul_infty, h0]
      _ = ∞ := hSinv
  have hc0 : (S⁻¹ * ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) * S) 1 0 = 0 := by
    have h10 := OnePoint.smul_infty_eq_self_iff.mp hfix
    rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h10
    exact h10
  obtain ⟨e, k, hek⟩ := eq_neg_one_pow_mul_T_zpow_of_c_eq_zero hc0
  have hconj := congrArg (fun M : SL(2, ℤ) ↦ S * M * S⁻¹) hek
  have hleft : S * (S⁻¹ * ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) * S) * S⁻¹ =
      ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) := by group
  rw [hleft] at hconj
  have hcentral : S * ((-1 : SL(2, ℤ)) ^ e * T ^ k) * S⁻¹ =
      (-1 : SL(2, ℤ)) ^ e * (S * T ^ k * S⁻¹) := by
    rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_succ, pow_mul, mul_neg, neg_mul]
  rw [hcentral] at hconj
  have hST : S * T ^ k * S⁻¹ = ⟨!![1, 0; -k, 1], by simp⟩ :=
    S_mul_T_zpow_mul_S_inv k
  have hdvd : (11 : ℤ) ∣ k := by
    have hmem := (mem_Gamma0_iff_dvd).mp (γ₁⁻¹ * γ₂).2
    rw [hconj] at hmem
    rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
    · have h1 : ((-1 : SL(2, ℤ)) ^ (2 * m)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      rw [h1, one_mul, hST] at hmem
      exact dvd_neg.mp hmem
    · have h1 : ((-1 : SL(2, ℤ)) ^ (2 * m + 1)) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [h1, neg_mul, one_mul, hST] at hmem
      change (11 : ℤ) ∣ -(-k) at hmem
      rwa [neg_neg] at hmem
  rcases hdvd with ⟨q, rfl⟩
  have hSL : ((γ₁⁻¹ * γ₂ : Gamma0 11) : SL(2, ℤ)) =
      (-1 : SL(2, ℤ)) ^ e * gamma0ElevenT0 ^ (-q) := by
    rw [hconj, hST, gamma0Eleven_T0_zpow]
    ext i j
    simp [mul_neg]
  have hmem : γ₁⁻¹ * γ₂ = (⟨-1, neg_one_mem_Gamma0⟩ : Gamma0 11) ^ e *
      (⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ : Gamma0 11) ^ (-q) :=
    Subtype.ext (by simpa [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_zpow] using hSL)
  have h0 : cocEval φ (γ₁⁻¹ * γ₂) = 0 := by
    rw [hmem, cocEval_mul, cocEval_pow, cocEval_zpow, cocEval_neg_one_eq_zero, hT0]
    ring
  rw [cocEval_mul, cocEval_inv] at h0
  omega

private noncomputable def cuspCocycleVal (φ : Gamma0 11 →* Multiplicative ℤ) (x : OnePoint ℚ) :
    ℤ := by
  classical
  exact if h : ∃ γ : Gamma0 11, mapGL ℚ (γ : SL(2, ℤ)) • (∞ : OnePoint ℚ) = x
    then cocEval φ h.choose
    else if h0 : ∃ γ : Gamma0 11, mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) = x
    then cocEval φ h0.choose
    else 0

private lemma cuspCocycleVal_smul (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0)
    (h : Gamma0 11) (x : OnePoint ℚ) :
    cuspCocycleVal φ (mapGL ℚ (h : SL(2, ℤ)) • x) = cocEval φ h + cuspCocycleVal φ x := by
  classical
  dsimp [cuspCocycleVal]
  rcases gamma0Eleven_cusp_dichotomy x with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · have h1 : ∃ γ₁ : Gamma0 11, mapGL ℚ (γ₁ : SL(2, ℤ)) • (∞ : OnePoint ℚ) =
        mapGL ℚ (γ : SL(2, ℤ)) • (∞ : OnePoint ℚ) := ⟨γ, rfl⟩
    have h2 : ∃ γ₂ : Gamma0 11, mapGL ℚ (γ₂ : SL(2, ℤ)) • (∞ : OnePoint ℚ) =
        mapGL ℚ (h : SL(2, ℤ)) • (mapGL ℚ (γ : SL(2, ℤ)) • (∞ : OnePoint ℚ)) :=
      ⟨h * γ, by simp [map_mul, mul_smul]⟩
    simp only [h2, h1, ↓reduceDIte]
    have heq2 : mapGL ℚ (h2.choose : SL(2, ℤ)) • (∞ : OnePoint ℚ) =
        mapGL ℚ ((h * h1.choose : Gamma0 11) : SL(2, ℤ)) • (∞ : OnePoint ℚ) := by
      rw [h2.choose_spec, Subgroup.coe_mul, map_mul, mul_smul, h1.choose_spec]
    rw [cocEval_unique_infty φ hT heq2, cocEval_mul]
  · have h1n : ¬ ∃ γ₁ : Gamma0 11, mapGL ℚ (γ₁ : SL(2, ℤ)) • (∞ : OnePoint ℚ) =
        mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) :=
      fun ⟨_, heq⟩ ↦ gamma0Eleven_cusp_disjoint heq
    have h2n : ¬ ∃ γ₂ : Gamma0 11, mapGL ℚ (γ₂ : SL(2, ℤ)) • (∞ : OnePoint ℚ) =
        mapGL ℚ (h : SL(2, ℤ)) • (mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ)) := by
      rintro ⟨γ₂, heq⟩
      have heq' : mapGL ℚ (γ₂ : SL(2, ℤ)) • (∞ : OnePoint ℚ) =
          mapGL ℚ ((h * γ : Gamma0 11) : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) := by
        simpa [map_mul, mul_smul] using heq
      exact gamma0Eleven_cusp_disjoint heq'
    have h1 : ∃ γ₁ : Gamma0 11, mapGL ℚ (γ₁ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
        mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) := ⟨γ, rfl⟩
    have h2 : ∃ γ₂ : Gamma0 11, mapGL ℚ (γ₂ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
        mapGL ℚ (h : SL(2, ℤ)) • (mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ)) :=
      ⟨h * γ, by simp [map_mul, mul_smul]⟩
    simp only [h2n, h2, h1n, h1, ↓reduceDIte]
    have heq2 : mapGL ℚ (h2.choose : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
        mapGL ℚ ((h * h1.choose : Gamma0 11) : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) := by
      rw [h2.choose_spec, Subgroup.coe_mul, map_mul, mul_smul, h1.choose_spec]
    rw [cocEval_unique_zero φ hT0 heq2, cocEval_mul]

private lemma cuspCocycleVal_smul_zero (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0) (γ : Gamma0 11) :
    cuspCocycleVal φ (mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ)) = cocEval φ γ := by
  classical
  dsimp [cuspCocycleVal]
  have hn : ¬ ∃ γ₁ : Gamma0 11, mapGL ℚ (γ₁ : SL(2, ℤ)) • (∞ : OnePoint ℚ) =
      mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) :=
    fun ⟨_, heq⟩ ↦ gamma0Eleven_cusp_disjoint heq
  have h : ∃ γ₁ : Gamma0 11, mapGL ℚ (γ₁ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
      mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) := ⟨γ, rfl⟩
  simp only [hn, h, ↓reduceDIte]
  exact cocEval_unique_zero φ hT0 h.choose_spec

private noncomputable def divisorCocycleMap (φ : Gamma0 11 →* Multiplicative ℤ) :
    MonoidAlgebra ℚ (OnePoint ℚ) →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ fun x ↦ (cuspCocycleVal φ x : ℚ)).comp
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp]
private lemma divisorCocycleMap_single (φ : Gamma0 11 →* Multiplicative ℤ)
    (x : OnePoint ℚ) (r : ℚ) :
    divisorCocycleMap φ (MonoidAlgebra.single x r) = r * (cuspCocycleVal φ x : ℚ) := by
  simp [divisorCocycleMap, Finsupp.linearCombination_single]

private lemma divisorCocycleMap_divisorRep (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0)
    (γ : Gamma0 11) (D : MonoidAlgebra ℚ (OnePoint ℚ)) :
    divisorCocycleMap φ (divisorRep ℚ (γ : SL(2, ℤ)) D) =
      degree ℚ D * (cocEval φ γ : ℚ) + divisorCocycleMap φ D := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, add_mul, ha, hb]
    ring
  | single x r =>
    rw [divisorRep_single, divisorCocycleMap_single, divisorCocycleMap_single,
      degree_single, cuspCocycleVal_smul φ hT hT0 γ x, Int.cast_add]
    ring

private noncomputable def modularSymbolCocyclePre (φ : Gamma0 11 →* Multiplicative ℤ) :
    degreeZero ℚ ⊗[ℚ] homogeneousSubmodule (Fin 2) ℚ 0 →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun D P ↦ divisorCocycleMap φ D.1 * homogeneousSubmoduleZeroEquiv ℚ P)
    (fun D₁ D₂ P ↦ by simp [map_add, add_mul])
    (fun c D P ↦ by simp [_root_.map_smul]; ring)
    (fun D P₁ P₂ ↦ by simp [map_add, mul_add])
    (fun c D P ↦ by simp [_root_.map_smul]; ring))

private lemma modularSymbolCocyclePre_inv (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0) (γ : Gamma0 11) :
    (modularSymbolCocyclePre φ).comp (((symbolRep ℚ 0).comp (Gamma0 11).subtype) γ) =
      modularSymbolCocyclePre φ := by
  refine TensorProduct.ext' fun D P ↦ ?_
  change modularSymbolCocyclePre φ (((symbolRep ℚ 0) (γ : SL(2, ℤ))) (D ⊗ₜ[ℚ] P)) =
    modularSymbolCocyclePre φ (D ⊗ₜ[ℚ] P)
  rw [symbolRep_tmul, binaryFormSLRep_zero_eq_one, one_apply_eq_self]
  simp only [modularSymbolCocyclePre, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    coe_degreeZeroRep_apply]
  rw [divisorCocycleMap_divisorRep φ hT hT0 γ D.1]
  have hdeg : degree ℚ D.1 = 0 := (mem_degreeZero_iff (R := ℚ)).mp D.2
  rw [hdeg, zero_mul, zero_add]

private noncomputable def modularSymbolCocycleHom (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0) :
    ModularSymbols ℚ (Gamma0 11) 0 →ₗ[ℚ] ℚ :=
  Representation.Coinvariants.lift ((symbolRep ℚ 0).comp (Gamma0 11).subtype)
    (modularSymbolCocyclePre φ) (modularSymbolCocyclePre_inv φ hT hT0)

private lemma modularSymbolCocycleHom_symbol (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0)
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) ℚ 0) :
    modularSymbolCocycleHom φ hT hT0 (symbol (Gamma0 11) α β P) =
      ((cuspCocycleVal φ α : ℚ) - (cuspCocycleVal φ β : ℚ)) *
        homogeneousSubmoduleZeroEquiv ℚ P := by
  rw [symbol_apply, modularSymbolCocycleHom, Representation.Coinvariants.lift_mk]
  simp [modularSymbolCocyclePre, map_sub, sub_mul]

private lemma mapGL_cosetRep11_smul_infty (k : Fin 12) (hk : k.1 ≠ 11) :
    mapGL ℚ (cosetRep11 k) • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  have hM : ((cosetRep11 k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, -1; 1, (k.1 : ℤ)] := by rw [cosetRep11_lt k hk]
  rw [OnePoint.smul_infty_eq_ite, mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, hM]
  simp

private lemma mapGL_cosetRep11_smul_zero (k : Fin 12) (hk0 : k.1 ≠ 0) (hk11 : k.1 ≠ 11) :
    mapGL ℚ (cosetRep11 k) • ((0 : ℚ) : OnePoint ℚ) =
      ((-1 / (k.1 : ℚ) : ℚ) : OnePoint ℚ) := by
  have hM : ((cosetRep11 k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, -1; 1, (k.1 : ℤ)] := by rw [cosetRep11_lt k hk11]
  rw [OnePoint.smul_some_eq_ite, mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, hM]
  have hk0' : (k.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  simp [hk0', div_eq_mul_inv]

private lemma modularSymbolCocycleHom_coset (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0)
    (k : Fin 12) (hk11 : k.1 ≠ 11) {γ : Gamma0 11}
    (hγ : mapGL ℚ (γ : SL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
      mapGL ℚ (cosetRep11 k) • ((0 : ℚ) : OnePoint ℚ)) :
    modularSymbolCocycleHom φ hT hT0
        (maninSymbol (Gamma0 11) (cosetRep11 k) (oneFin12 ℚ)) =
      -(cocEval φ γ : ℚ) := by
  rw [maninSymbol_apply, modularSymbolCocycleHom_symbol]
  have h1 := mapGL_cosetRep11_smul_infty k hk11
  have h0 := cuspCocycleVal_smul_zero φ hT0 1
  have hm := cuspCocycleVal_smul_zero φ hT0 γ
  simp only [Subgroup.coe_one, map_one, one_smul, cocEval_one] at h0
  rw [hγ] at hm
  simp [h1, h0, hm]

private lemma modularSymbolCocycleHom_x2 (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0) :
    modularSymbolCocycleHom φ hT hT0
        (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ)) =
      -(cocEval φ ⟨gamma0ElevenG2, gamma0ElevenG2_mem⟩ : ℚ) :=
  modularSymbolCocycleHom_coset φ hT hT0 2 (by decide) <| by
    rw [gamma0ElevenG2_smul_zero]
    simpa using (mapGL_cosetRep11_smul_zero 2 (by decide) (by decide)).symm

private lemma modularSymbolCocycleHom_x3 (φ : Gamma0 11 →* Multiplicative ℤ)
    (hT : cocEval φ ⟨T, gamma0ElevenT_mem⟩ = 0)
    (hT0 : cocEval φ ⟨gamma0ElevenT0, gamma0ElevenT0_mem⟩ = 0) :
    modularSymbolCocycleHom φ hT hT0
        (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)) =
      -(cocEval φ ⟨gamma0ElevenG3, gamma0ElevenG3_mem⟩ : ℚ) :=
  modularSymbolCocycleHom_coset φ hT hT0 3 (by decide) <| by
    rw [gamma0ElevenG3_smul_zero]
    simpa using (mapGL_cosetRep11_smul_zero 3 (by decide) (by decide)).symm

end CocycleMachinery

section PublicLevelElevenResults

/-- Every coset Manin symbol `[cosetRep11 k] ⊗ 1` with `k ≠ 0` and `k ≠ 11` lies in the
cuspidal submodule `𝕊₂(Γ₀(11); R)`. -/
theorem cosetRep11_mem_cuspidal {R : Type*} [CommRing R] (k : Fin 12) (hk0 : k ≠ 0)
    (hk11 : k ≠ 11) :
    maninSymbol (Gamma0 11) (cosetRep11 k) (oneFin12 R) ∈
      CuspidalModularSymbols R (Gamma0 11) 0 := by
  rw [mem_cuspidalModularSymbols_iff, boundaryMap_maninSymbol]
  have hk_ne11 : k.1 ≠ 11 := fun h ↦ hk11 (Fin.ext h)
  have hk_ne0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
  have h1 := mapGL_cosetRep11_smul_infty k hk_ne11
  have h2 := mapGL_cosetRep11_smul_zero k hk_ne0 hk_ne11
  have horb : cuspOrbitMk (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) =
      cuspOrbitMk (Gamma0 11) ((-1 / (k.1 : ℚ) : ℚ) : OnePoint ℚ) := by
    have hk_cop : Int.gcd (k.1 : ℤ) 11 = 1 := by
      fin_cases k <;> first | contradiction | decide
    have hab := Int.gcd_eq_gcd_ab (k.1 : ℤ) 11
    rw [hk_cop, Nat.cast_one] at hab
    let a := Int.gcdA (k.1 : ℤ) 11
    let b := Int.gcdB (k.1 : ℤ) 11
    let γ : SL(2, ℤ) := ⟨!![a, -1; 11 * b, (k.1 : ℤ)], by
      simp [Matrix.det_fin_two]; linarith⟩
    have hγ : γ ∈ Gamma0 11 := by rw [mem_Gamma0_iff_dvd]; simp [γ]
    rw [cuspOrbitMk_eq_iff]
    refine ⟨γ, hγ, ?_⟩
    rw [OnePoint.smul_some_eq_ite, mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
    have hq : (k.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne0
    simp [γ, hq, div_eq_mul_inv]
  rw [h1, h2]
  have h00 : boundaryCusp (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) (oneFin12 R) =
      boundaryCusp (Gamma0 11) ((-1 / (k.1 : ℚ) : ℚ) : OnePoint ℚ) (oneFin12 R) := by
    apply (boundarySymbolsZeroEquiv R (Gamma0 11)).injective
    simp [boundarySymbolsZeroEquiv_boundaryCusp, horb]
  rw [h00, sub_self]

/-- **Explicit cocycle separation witness on `𝕄₂(Γ₀(11); ℚ)`**: there exist `ℚ`-linear
functionals `φb, φc : 𝕄₂(Γ₀(11); ℚ) →ₗ[ℚ] ℚ` constructed from integer `PSL(2, ℤ)`-cocycles
satisfying `(φb(x₂), φb(x₃)) = (1, 3)` and `(φc(x₂), φc(x₃)) = (-2, -1)`. -/
theorem witness_gamma0_eleven_cocycle_evals :
    ∃ φb φc : ModularSymbols ℚ (Gamma0 11) 0 →ₗ[ℚ] ℚ,
      φb (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ)) = 1 ∧
      φb (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)) = 3 ∧
      φc (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ)) = -2 ∧
      φc (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)) = -1 := by
  refine ⟨modularSymbolCocycleHom (gamma0ElevenCocHom fbVec fbVec_S) fbVec_T_zero fbVec_T0_zero,
    modularSymbolCocycleHom (gamma0ElevenCocHom fcVec fcVec_S) fcVec_T_zero fcVec_T0_zero,
    ?_, ?_, ?_, ?_⟩
  · rw [modularSymbolCocycleHom_x2, fbVec_G2_eval]; norm_num
  · rw [modularSymbolCocycleHom_x3, fbVec_G3_eval]; norm_num
  · rw [modularSymbolCocycleHom_x2, fcVec_G2_eval]; norm_num
  · rw [modularSymbolCocycleHom_x3, fcVec_G3_eval]; norm_num

/-- **Rational linear independence of `{x₀, x₂, x₃}` at level `11`**: the three Manin symbols
`[cosetRep11 0] ⊗ 1`, `[cosetRep11 2] ⊗ 1`, and `[cosetRep11 3] ⊗ 1` are linearly independent
over `ℚ` in `𝕄₂(Γ₀(11); ℚ)`. -/
theorem linearIndependent_x0_x2_x3 :
    LinearIndependent ℚ ![
      maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ),
      maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
      maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v := ![
    maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ),
    maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ),
    maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)]
  have hv0 : v 0 = maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ) := rfl
  have hv1 : v 1 = maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ) := rfl
  have hv2 : v 2 = maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ) := rfl
  have hb := congrArg (boundaryMap ℚ (Gamma0 11) 0) hc
  have hx2b : boundaryMap ℚ (Gamma0 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 2) (oneFin12 ℚ)) = 0 :=
    mem_cuspidalModularSymbols_iff.mp (cosetRep11_mem_cuspidal 2 (by decide) (by decide))
  have hx3b : boundaryMap ℚ (Gamma0 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 3) (oneFin12 ℚ)) = 0 :=
    mem_cuspidalModularSymbols_iff.mp (cosetRep11_mem_cuspidal 3 (by decide) (by decide))
  have hb' : c 0 • boundaryMap ℚ (Gamma0 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ)) = 0 := by
    change (boundaryMap ℚ (Gamma0 11) 0) (∑ i, c i • v i) = _ at hb
    simp only [Fin.sum_univ_three, _root_.map_add, _root_.map_smul, _root_.map_zero,
      hv0, hv1, hv2, hx2b, hx3b, smul_zero, add_zero] at hb
    exact hb
  have hx0_ne : boundaryMap ℚ (Gamma0 11) 0
      (maninSymbol (Gamma0 11) (cosetRep11 0) (oneFin12 ℚ)) ≠ 0 := by
    rw [maninSymbol_apply, cosetRep11_zero, mapGL_S_smul_infty, mapGL_S_smul_zero, oneFin12_apply]
    exact witness_boundaryMap_gamma0_eleven_nontrivial
  have hc0 : c 0 = 0 := by
    by_contra hne
    have h0 := congrArg ((c 0)⁻¹ • ·) hb'
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h0
    exact hx0_ne h0
  obtain ⟨φb, φc, hb2, hb3, hc2, hc3⟩ := witness_gamma0_eleven_cocycle_evals
  have hfb := congrArg φb hc
  have hfc := congrArg φc hc
  change φb (∑ i, c i • v i) = φb 0 at hfb
  change φc (∑ i, c i • v i) = φc 0 at hfc
  simp only [Fin.sum_univ_three, _root_.map_add, _root_.map_smul, _root_.map_zero,
    hv0, hv1, hv2, hc0, zero_smul, zero_add, hb2, hb3, smul_eq_mul] at hfb
  simp only [Fin.sum_univ_three, _root_.map_add, _root_.map_smul, _root_.map_zero,
    hv0, hv1, hv2, hc0, zero_smul, zero_add, hc2, hc3, smul_eq_mul] at hfc
  have hc1 : c 1 = 0 := by linarith
  have hc2' : c 2 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

end PublicLevelElevenResults

end ModularForm.ModularSymbols
