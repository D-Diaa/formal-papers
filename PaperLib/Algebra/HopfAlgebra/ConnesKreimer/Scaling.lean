module

public import PaperLib.Algebra.HopfAlgebra.ConnesKreimer.Characters

import PaperLib.Algebra.HopfAlgebra.ConnesKreimer.ExpLog

/-!
# Dynkin Scaling Bijection for Connected Graded Hopf Algebras

This module constructs the Dynkin/scaling bijection `PaperLib.ConnesKreimer.tildeREquiv` between
the character group `PaperLib.ConnesKreimer.CharacterGroup R H A` and the infinitesimal character
Lie algebra `PaperLib.ConnesKreimer.InfinitesimalChar R H A` of a connected `ℕ`-graded commutative
`R`-Hopf algebra `(H, ℬ)` over a `ℚ`-algebra `A`.

## Main definitions

* `PaperLib.ConnesKreimer.tildeR`: the forward Dynkin scaling operator `φ ↦ φ⁻¹ ⋆ (φ ∘ Y)`.
* `PaperLib.ConnesKreimer.tildeRInvPrefix`: weight-`n` prefix approximation to the inverse operator.
* `PaperLib.ConnesKreimer.tildeRInvLinear`: underlying `R`-linear map of the recursive inverse.
* `PaperLib.ConnesKreimer.tildeRInv`: recursive weight-graded inverse sending an infinitesimal
  character to a character in `PaperLib.ConnesKreimer.CharacterGroup R H A`.
* `PaperLib.ConnesKreimer.tildeREquiv`: the Dynkin bijection between characters and infinitesimal
  characters.

## Main results

* `PaperLib.ConnesKreimer.convMul_infCharEval_tildeR`: convolution scaling identity
  `φ ⋆ infCharEval (tildeR ℬ φ) = φ ∘ Y`.
* `PaperLib.ConnesKreimer.convMul_infCharEval_of_tildeRInv`: convolution scaling identity for
  `tildeRInv ℬ Z`.
* `PaperLib.ConnesKreimer.eq_tildeRInv_of_convMul_eq`: uniqueness of character solutions to the
  convolution scaling equation `φ ⋆ infCharEval Z = φ ∘ Y`.
* `PaperLib.ConnesKreimer.tildeRInv_tildeR` and `PaperLib.ConnesKreimer.tildeR_tildeRInv`: mutual
  inverse laws for `tildeR` and `tildeRInv`.

## References

* A. Connes and D. Kreimer, *Hopf Algebras, Renormalization and Noncommutative Geometry*,
  Communications in Mathematical Physics **199** (1998), 203–242,
  DOI `10.1007/s002200050499`.
* A. Connes and D. Kreimer, *Renormalization in Quantum Field Theory and the Riemann-Hilbert
  Problem I: The Hopf Algebra Structure of Graphs and the Main Theorem*,
  Communications in Mathematical Physics **210** (2000), 249–273,
  DOI `10.1007/s002200050779`.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, DOI `10.1007/978-1-4612-0783-2`.
-/

public section

open scoped TensorProduct Nat
open WithConv

namespace PaperLib.ConnesKreimer

section DynkinScaling

variable {R H A : Type*} [CommRing R] [CommRing H] [CommRing A] [Algebra R A]

section TildeR

variable [HopfAlgebra R H] (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ]

/-- The Dynkin/scaling operator `tildeR ℬ φ` realizing `φ⁻¹ ⋆ (φ ∘ Y)` as a genuine
infinitesimal character `InfinitesimalChar R H A`. -/
noncomputable def tildeR (φ : CharacterGroup R H A) : InfinitesimalChar R H A :=
  mkInfinitesimalChar
    (toConv (φ⁻¹).ofConv.toLinearMap *
      toConv (φ.ofConv.toLinearMap ∘ₗ (Bialgebra.gradingDer ℬ).toLinearMap)).ofConv
    fun x y ↦ by
      let Y := (Bialgebra.gradingDer ℬ).toLinearMap
      let P := toConv φ.ofConv.toLinearMap; let Pinv := toConv (φ⁻¹).ofConv.toLinearMap
      let PY := toConv (φ.ofConv.toLinearMap ∘ₗ Y)
      let Φ : WithConv (H →ₗ[R] A) →ₐ[R] WithConv (H ⊗[R] H →ₗ[R] A) :=
        (_root_.Bialgebra.mulCoalgHom R H).convPrecomp
      have hPinv : Φ Pinv = mulTensor Pinv Pinv := by
        have h1 : Φ Pinv = toConv ((φ⁻¹).ofConv.toLinearMap ∘ₗ LinearMap.mul' R H) := rfl
        rw [h1, AlgHom.toConv_toLinearMap_comp_mul']
      have hPY : Φ PY = mulTensor P PY + mulTensor PY P := by
        refine ofConv_injective (_root_.TensorProduct.ext' fun a b ↦ ?_)
        change φ.ofConv (Bialgebra.gradingDer ℬ (a * b)) = _
        rw [(Bialgebra.gradingDer ℬ).leibniz, map_add, Algebra.smul_def, Algebra.smul_def,
          map_mul, map_mul]
        simp [P, PY, Y, mul_comm (φ.ofConv b)]
      have hprod : Φ (Pinv * PY) = mulTensor 1 (Pinv * PY) + mulTensor (Pinv * PY) 1 := by
        rw [map_mul, hPinv, hPY, mul_add, mulTensor_convMul, mulTensor_convMul,
          show Pinv * P = 1 from by rw [← AlgHom.toLinearMap_convMul, inv_mul_cancel,
            AlgHom.toLinearMap_convOne]]
      have hev := congrArg (fun g : WithConv (H ⊗[R] H →ₗ[R] A) ↦ g.ofConv (x ⊗ₜ[R] y)) hprod
      change (Pinv * PY).ofConv (x * y) = _ at hev
      rw [ofConv_add, LinearMap.add_apply, mulTensor_apply_tmul, mulTensor_apply_tmul,
        LinearMap.convOne_apply, LinearMap.convOne_apply] at hev
      dsimp only [Pinv, PY, Y] at hev; rw [hev]; ring

/-- Convolution identity `φ ⋆ infCharEval (tildeR ℬ φ) = φ ∘ Y`. -/
theorem convMul_infCharEval_tildeR (φ : CharacterGroup R H A) :
    toConv φ.ofConv.toLinearMap * toConv (infCharEval (tildeR ℬ φ)) =
      toConv (φ.ofConv.toLinearMap ∘ₗ (Bialgebra.gradingDer ℬ).toLinearMap) := by
  rw [tildeR, infCharEval_mkInfinitesimalChar, toConv_ofConv, ← mul_assoc,
    ← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne, one_mul]

end TildeR

section TildeRInv

variable [_root_.Bialgebra R H] (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ]
  [_root_.Bialgebra.IsConnectedGraded R ℬ] [Algebra ℚ A]

/-- Weight-`n` prefix approximation to `PaperLib.ConnesKreimer.tildeRInv`. -/
noncomputable def tildeRInvPrefix (Z : InfinitesimalChar R H A) : ℕ → (H →ₗ[R] A)
  | 0 => (1 : WithConv (H →ₗ[R] A)).ofConv ∘ₗ GradedAlgebra.proj ℬ 0
  | n + 1 => tildeRInvPrefix Z n + (algebraMap ℚ A ((n + 1 : ℚ)⁻¹)) •
      ((toConv (tildeRInvPrefix Z n) * toConv (infCharEval Z)).ofConv ∘ₗ
        GradedAlgebra.proj ℬ (n + 1))

omit [_root_.Bialgebra.IsConnectedGraded R ℬ] in
private lemma tildeRInvPrefix_apply_mem_lt {Z : InfinitesimalChar R H A} {n d : ℕ} {h : H}
    (hh : h ∈ ℬ d) (hnd : n < d) : tildeRInvPrefix ℬ Z n h = 0 := by
  induction n with
  | zero =>
    simp [tildeRInvPrefix, DirectSum.decompose_of_mem_ne ℬ hh (Nat.ne_of_gt hnd)]
  | succ n ih =>
    simp [tildeRInvPrefix, DirectSum.decompose_of_mem_ne ℬ hh (by omega : d ≠ n + 1),
      ih (by omega)]

omit [_root_.Bialgebra.IsConnectedGraded R ℬ] in
private lemma tildeRInvPrefix_apply_mem_le {Z : InfinitesimalChar R H A} {d m : ℕ} {h : H}
    (hh : h ∈ ℬ d) (hdm : d ≤ m) : tildeRInvPrefix ℬ Z m h = tildeRInvPrefix ℬ Z d h := by
  induction m with
  | zero => rw [Nat.le_zero.mp hdm]
  | succ m ih =>
    rcases eq_or_lt_of_le hdm with rfl | hlt
    · rfl
    · simp [tildeRInvPrefix, DirectSum.decompose_of_mem_ne ℬ hh (by omega : d ≠ m + 1),
        ih (by omega)]

/-- Underlying `R`-linear map of `PaperLib.ConnesKreimer.tildeRInv`. -/
noncomputable def tildeRInvLinear (Z : InfinitesimalChar R H A) : H →ₗ[R] A :=
  (DirectSum.toModule R ℕ A (fun n ↦ tildeRInvPrefix ℬ Z n ∘ₗ (ℬ n).subtype)) ∘ₗ
    (DirectSum.decomposeAlgEquiv ℬ).toAlgHom.toLinearMap

omit [_root_.Bialgebra.IsConnectedGraded R ℬ] in
private lemma tildeRInvLinear_apply_mem {Z : InfinitesimalChar R H A} {n : ℕ} {h : H}
    (hh : h ∈ ℬ n) : tildeRInvLinear ℬ Z h = tildeRInvPrefix ℬ Z n h := by
  rw [tildeRInvLinear, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
    DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem ℬ hh, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.coe_subtype]

private lemma tildeRInvLinear_scaling (Z : InfinitesimalChar R H A) :
    toConv (tildeRInvLinear ℬ Z ∘ₗ (Bialgebra.gradingDer ℬ).toLinearMap) =
      toConv (tildeRInvLinear ℬ Z) * toConv (infCharEval Z) := by
  apply WithConv.ext; refine Bialgebra.linearMap_eq_of_mem_grade (ℬ := ℬ) fun n y hy ↦ ?_
  change tildeRInvLinear ℬ Z (Bialgebra.gradingDer ℬ y) =
    (toConv (tildeRInvLinear ℬ Z) * toConv (infCharEval Z)).ofConv y
  rw [Bialgebra.gradingDer_of_mem_grade ℬ hy, map_smul, Algebra.smul_def, map_natCast]
  cases n with
  | zero =>
    obtain ⟨r, hr⟩ := _root_.Bialgebra.IsConnectedGraded.grade_zero_le_range (ℬ := ℬ) hy
    rw [Nat.cast_zero, zero_mul, ← hr, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
      map_smul, LinearMap.convMul_apply, _root_.Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, _root_.TensorProduct.map_tmul, infCharEval_one,
      _root_.TensorProduct.tmul_zero, map_zero, smul_zero]
  | succ n' =>
    have hrec : tildeRInvLinear ℬ Z y = (algebraMap ℚ A ((n' + 1 : ℚ)⁻¹)) •
        (toConv (tildeRInvPrefix ℬ Z n') * toConv (infCharEval Z)).ofConv y := by
      rw [tildeRInvLinear_apply_mem ℬ hy, tildeRInvPrefix, LinearMap.add_apply,
        tildeRInvPrefix_apply_mem_lt ℬ hy (Nat.lt_succ_self n'), zero_add, LinearMap.smul_apply,
        LinearMap.comp_apply, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same ℬ hy]
    have hcancel : ((n' + 1 : ℕ) : A) * (algebraMap ℚ A ((n' + 1 : ℚ)⁻¹) •
        (toConv (tildeRInvPrefix ℬ Z n') * toConv (infCharEval Z)).ofConv y) =
        (toConv (tildeRInvPrefix ℬ Z n') * toConv (infCharEval Z)).ofConv y := by
      rw [smul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add_one,
        mul_inv_cancel₀ (by positivity), map_one, one_mul]
    rw [hrec, hcancel]
    have h0 := Bialgebra.comul_tmul_zero hy
      (LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map (tildeRInvPrefix ℬ Z n') (infCharEval Z) -
        LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map (tildeRInvLinear ℬ Z) (infCharEval Z))
      fun p q hpq u hu v hv ↦ by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        by_cases hq : q = 0
        · rw [Bialgebra.apply_mem_grade_zero_of_map_one (ℬ := ℬ) (infCharEval_one Z) (hq ▸ hv),
            mul_zero, mul_zero, sub_self]
        · rw [tildeRInvPrefix_apply_mem_le ℬ hu (by omega), ← tildeRInvLinear_apply_mem ℬ hu,
            sub_self]
    simpa [LinearMap.convMul_apply] using sub_eq_zero.mp h0

private lemma tildeRInvLinear_mul (Z : InfinitesimalChar R H A) :
    ∀ n : ℕ, ∀ p q : ℕ, p + q = n → ∀ x ∈ ℬ p, ∀ y ∈ ℬ q,
      tildeRInvLinear ℬ Z (x * y) = tildeRInvLinear ℬ Z x * tildeRInvLinear ℬ Z y := by
  let φ := tildeRInvLinear ℬ Z; let g := infCharEval Z
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hpq x hx y hy; cases n with
    | zero =>
      obtain ⟨rx, rfl⟩ := _root_.Bialgebra.IsConnectedGraded.grade_zero_le_range (ℬ := ℬ)
        ((by omega : p = 0) ▸ hx)
      obtain ⟨ry, rfl⟩ := _root_.Bialgebra.IsConnectedGraded.grade_zero_le_range (ℬ := ℬ)
        ((by omega : q = 0) ▸ hy)
      have hone : tildeRInvLinear ℬ Z 1 = 1 := by
        rw [tildeRInvLinear_apply_mem ℬ SetLike.GradedOne.one_mem, tildeRInvPrefix,
          LinearMap.comp_apply, GradedAlgebra.proj_apply,
          DirectSum.decompose_of_mem_same ℬ SetLike.GradedOne.one_mem]; simp
      simp only [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm,
        mul_one, map_smul, hone]
    | succ n' =>
      have hxy : x * y ∈ ℬ (n' + 1) := hpq ▸ SetLike.GradedMul.mul_mem hx hy
      have h1 : ((n' + 1 : ℕ) : A) * φ (x * y) = (toConv φ * toConv g).ofConv (x * y) := by
        have hs := LinearMap.congr_fun (congrArg ofConv (tildeRInvLinear_scaling ℬ Z)) (x * y)
        simp only [LinearMap.comp_apply, Derivation.coeFn_coe,
          Bialgebra.gradingDer_of_mem_grade ℬ hxy, map_smul] at hs
        rwa [Algebra.smul_def, map_natCast] at hs
      let Φ₁ := (_root_.Bialgebra.mulCoalgHom R H).convPrecomp (toConv φ)
      let Φ₂ := mulTensor (toConv φ) (toConv φ)
      let G := mulTensor (1 : WithConv (H →ₗ[R] A)) (toConv g) + mulTensor (toConv g) 1
      let diff : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] A :=
        LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map Φ₁.ofConv G.ofConv -
          LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map Φ₂.ofConv G.ofConv
      have hdiff_eval : diff (Coalgebra.comul (R := R) (x ⊗ₜ[R] y)) = 0 := by
        rw [_root_.TensorProduct.comul_tmul]
        let Ly : H ⊗[R] H →ₗ[R] A := {
          toFun := fun t₁ ↦ diff (_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
            R R R R H H H H (t₁ ⊗ₜ[R] Coalgebra.comul (R := R) y))
          map_add' := fun a b ↦ by rw [_root_.TensorProduct.add_tmul, map_add, map_add]
          map_smul' := fun r a ↦ by
            rw [← _root_.TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
        change Ly (Coalgebra.comul (R := R) x) = 0
        refine Bialgebra.comul_tmul_zero hx Ly fun p₁ p₂ hp₁₂ x₁ hx₁ x₂ hx₂ ↦ ?_
        let Mx : H ⊗[R] H →ₗ[R] A := {
          toFun := fun t₂ ↦ diff (_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
            R R R R H H H H ((x₁ ⊗ₜ[R] x₂) ⊗ₜ[R] t₂))
          map_add' := fun a b ↦ by rw [_root_.TensorProduct.tmul_add, map_add, map_add]
          map_smul' := fun r a ↦ by rw [_root_.TensorProduct.tmul_smul, map_smul, map_smul]; rfl }
        change Mx (Coalgebra.comul (R := R) y) = 0
        refine Bialgebra.comul_tmul_zero hy Mx fun q₁ q₂ hq₁₂ y₁ hy₁ y₂ hy₂ ↦ ?_
        simp only [Mx, LinearMap.coe_mk, AddHom.coe_mk,
          _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, diff,
          LinearMap.sub_apply, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        by_cases hzero : p₂ = 0 ∧ q₂ = 0
        · have hG0 : G.ofConv (x₂ ⊗ₜ[R] y₂) = 0 := by
            simp only [G, ofConv_add, LinearMap.add_apply, mulTensor_apply_tmul,
              LinearMap.convOne_apply]
            have hx0 := Bialgebra.apply_mem_grade_zero_of_map_one (ℬ := ℬ)
              (infCharEval_one Z) (hzero.1 ▸ hx₂)
            have hy0 := Bialgebra.apply_mem_grade_zero_of_map_one (ℬ := ℬ)
              (infCharEval_one Z) (hzero.2 ▸ hy₂)
            change algebraMap R A (Coalgebra.counit (R := R) x₂) * g y₂ +
              g x₂ * algebraMap R A (Coalgebra.counit (R := R) y₂) = 0
            rw [hx0, hy0, mul_zero, zero_mul, add_zero]
          rw [hG0, mul_zero, mul_zero, sub_self]
        · have hagree : Φ₁.ofConv (x₁ ⊗ₜ[R] y₁) = Φ₂.ofConv (x₁ ⊗ₜ[R] y₁) := by
            rw [show Φ₁.ofConv (x₁ ⊗ₜ[R] y₁) = φ (x₁ * y₁) from rfl,
              show Φ₂.ofConv (x₁ ⊗ₜ[R] y₁) = φ x₁ * φ y₁ from mulTensor_apply_tmul _ _ _ _]
            exact ih (p₁ + q₁) (by omega) p₁ q₁ rfl x₁ hx₁ y₁ hy₁
          rw [hagree, sub_self]
      have hG : (Φ₁ * G).ofConv (x ⊗ₜ[R] y) = (Φ₂ * G).ofConv (x ⊗ₜ[R] y) := by
        simpa [diff, LinearMap.convMul_apply] using sub_eq_zero.mp hdiff_eval
      have hLHS' : (toConv φ * toConv g).ofConv (x * y) = (Φ₁ * G).ofConv (x ⊗ₜ[R] y) := by
        have hcomp : (_root_.Bialgebra.mulCoalgHom R H).convPrecomp (toConv g) = G := by
          have h1' : (_root_.Bialgebra.mulCoalgHom R H).convPrecomp (toConv g) =
              toConv (g ∘ₗ LinearMap.mul' R H) := rfl
          rw [h1', toConv_infCharEval_comp_mul']
        have hm := congrArg (fun k : WithConv (H ⊗[R] H →ₗ[R] A) ↦ k.ofConv (x ⊗ₜ[R] y))
          (map_mul (_root_.Bialgebra.mulCoalgHom R H).convPrecomp (toConv φ) (toConv g))
        rw [hcomp] at hm; exact hm
      have hRHS' : (Φ₂ * G).ofConv (x ⊗ₜ[R] y) = ((n' + 1 : ℕ) : A) * (φ x * φ y) := by
        have hΦG : Φ₂ * G = mulTensor (toConv φ * 1) (toConv φ * toConv g) +
            mulTensor (toConv φ * toConv g) (toConv φ * 1) := by
          dsimp [Φ₂, G]; rw [mul_add, mulTensor_convMul, mulTensor_convMul]
        rw [hΦG, ofConv_add, LinearMap.add_apply, mul_one, mulTensor_apply_tmul,
          mulTensor_apply_tmul, ← tildeRInvLinear_scaling ℬ Z]
        simp only [LinearMap.comp_apply, Derivation.coeFn_coe,
          Bialgebra.gradingDer_of_mem_grade ℬ hx, Bialgebra.gradingDer_of_mem_grade ℬ hy, map_smul]
        rw [Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast,
          show ((n' + 1 : ℕ) : A) = (p : A) + (q : A) by rw [← Nat.cast_add, hpq]]
        ring
      have htot := h1.trans (hLHS'.trans (hG.trans hRHS'))
      have hinv := congrArg (algebraMap ℚ A ((n' + 1 : ℚ)⁻¹) * ·) htot
      have hcancel : algebraMap ℚ A ((n' + 1 : ℚ)⁻¹) * ((n' + 1 : ℕ) : A) = 1 := by
        rw [← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add_one,
          inv_mul_cancel₀ (by positivity), map_one]
      simpa only [← mul_assoc, hcancel, one_mul] using hinv

/-- Inverse of `PaperLib.ConnesKreimer.tildeR` over a `ℚ`-algebra `A`, solving `n • φ(h) =
∑ φ(h_{(1)}) Z(h_{(2)})` recursively by weight and returning a genuine character
`CharacterGroup R H A`. -/
noncomputable def tildeRInv (Z : InfinitesimalChar R H A) : CharacterGroup R H A :=
  toConv <| AlgHom.ofLinearMap (tildeRInvLinear ℬ Z)
    (by
      rw [tildeRInvLinear_apply_mem ℬ SetLike.GradedOne.one_mem, tildeRInvPrefix,
        LinearMap.comp_apply, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same ℬ SetLike.GradedOne.one_mem]; simp)
    fun x y ↦ by
      classical
      rw [← DirectSum.sum_support_decompose ℬ x, ← DirectSum.sum_support_decompose ℬ y]
      conv_lhs => rw [Finset.sum_mul_sum, map_sum]
      conv_rhs => rw [map_sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact tildeRInvLinear_mul ℬ Z (p + q) p q rfl _ (DirectSum.decompose ℬ x p).2 _
        (DirectSum.decompose ℬ y q).2

/-- Scaling identity `tildeRInv ℬ Z ⋆ infCharEval Z = tildeRInv ℬ Z ∘ Y`. -/
theorem convMul_infCharEval_of_tildeRInv (Z : InfinitesimalChar R H A) :
    toConv (tildeRInv ℬ Z).ofConv.toLinearMap * toConv (infCharEval Z) =
      toConv ((tildeRInv ℬ Z).ofConv.toLinearMap ∘ₗ (Bialgebra.gradingDer ℬ).toLinearMap) :=
  (tildeRInvLinear_scaling ℬ Z).symm

/-- Uniqueness of solutions to the scaling equation `φ ⋆ infCharEval Z = φ ∘ Y` with `φ 1 = 1`. -/
theorem eq_tildeRInv_of_convMul_eq {Z : InfinitesimalChar R H A} (φ : CharacterGroup R H A)
    (hφ : toConv φ.ofConv.toLinearMap * toConv (infCharEval Z) =
      toConv (φ.ofConv.toLinearMap ∘ₗ (Bialgebra.gradingDer ℬ).toLinearMap)) :
    φ = tildeRInv ℬ Z := by
  refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective
    (Bialgebra.linearMap_eq_of_mem_grade (ℬ := ℬ) fun n ↦ ?_))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h hh; cases n with
    | zero =>
      obtain ⟨r, rfl⟩ := _root_.Bialgebra.IsConnectedGraded.grade_zero_le_range (ℬ := ℬ) hh; simp
    | succ n' =>
      have hlhs : ((n' + 1 : ℕ) : A) * φ.ofConv h =
          (toConv φ.ofConv.toLinearMap * toConv (infCharEval Z)).ofConv h := by
        have hs := LinearMap.congr_fun (congrArg ofConv hφ) h
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
          Bialgebra.gradingDer_of_mem_grade ℬ hh, map_smul] at hs
        rw [Algebra.smul_def, map_natCast] at hs; exact hs.symm
      have hrhs : ((n' + 1 : ℕ) : A) * (tildeRInv ℬ Z).ofConv h =
          (toConv (tildeRInv ℬ Z).ofConv.toLinearMap * toConv (infCharEval Z)).ofConv h := by
        have hs := LinearMap.congr_fun (congrArg ofConv (convMul_infCharEval_of_tildeRInv ℬ Z)) h
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
          Bialgebra.gradingDer_of_mem_grade ℬ hh, map_smul] at hs
        rw [Algebra.smul_def, map_natCast] at hs; exact hs.symm
      have h0 := Bialgebra.comul_tmul_zero hh
        (LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map φ.ofConv.toLinearMap (infCharEval Z) -
          LinearMap.mul' R A ∘ₗ _root_.TensorProduct.map
            (tildeRInv ℬ Z).ofConv.toLinearMap (infCharEval Z))
        fun p q hpq u hu v hv ↦ by
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
            LinearMap.mul'_apply]
          by_cases hq : q = 0
          · rw [Bialgebra.apply_mem_grade_zero_of_map_one (ℬ := ℬ) (infCharEval_one Z)
              (hq ▸ hv), mul_zero, mul_zero, sub_self]
          · rw [ih p (by omega) u hu, sub_self]
      have hconv : (toConv φ.ofConv.toLinearMap * toConv (infCharEval Z)).ofConv h =
          (toConv (tildeRInv ℬ Z).ofConv.toLinearMap * toConv (infCharEval Z)).ofConv h := by
        simpa [LinearMap.convMul_apply] using sub_eq_zero.mp h0
      have hmul := hlhs.trans (hconv.trans hrhs.symm)
      have hcancel := congrArg (algebraMap ℚ A ((n' + 1 : ℚ)⁻¹) * ·) hmul
      have h1 : algebraMap ℚ A ((n' + 1 : ℚ)⁻¹) * ((n' + 1 : ℕ) : A) = 1 := by
        rw [← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add_one,
          inv_mul_cancel₀ (by positivity), map_one]
      simpa only [← mul_assoc, h1, one_mul, AlgHom.toLinearMap_apply] using hcancel

end TildeRInv

section TildeREquiv

variable [HopfAlgebra R H] (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ]
  [_root_.Bialgebra.IsConnectedGraded R ℬ] [Algebra ℚ A]

/-- Left inverse law `tildeRInv ℬ (tildeR ℬ φ) = φ`. -/
theorem tildeRInv_tildeR (φ : CharacterGroup R H A) : tildeRInv ℬ (tildeR ℬ φ) = φ :=
  (eq_tildeRInv_of_convMul_eq ℬ φ (convMul_infCharEval_tildeR ℬ φ)).symm

/-- Right inverse law `tildeR ℬ (tildeRInv ℬ Z) = Z`. -/
theorem tildeR_tildeRInv (Z : InfinitesimalChar R H A) : tildeR ℬ (tildeRInv ℬ Z) = Z := by
  apply infCharEval_injective; apply WithConv.toConv_injective
  have heq := (convMul_infCharEval_tildeR ℬ (tildeRInv ℬ Z)).trans
    (convMul_infCharEval_of_tildeRInv ℬ Z).symm
  have hmul := congrArg (toConv (tildeRInv ℬ Z)⁻¹.ofConv.toLinearMap * ·) heq
  simpa only [← mul_assoc, ← AlgHom.toLinearMap_convMul, inv_mul_cancel,
    AlgHom.toLinearMap_convOne, one_mul] using hmul

/-- The Dynkin bijection `tildeREquiv ℬ : CharacterGroup R H A ≃ InfinitesimalChar R H A`. -/
noncomputable def tildeREquiv : CharacterGroup R H A ≃ InfinitesimalChar R H A where
  toFun := tildeR ℬ
  invFun := tildeRInv ℬ
  left_inv := tildeRInv_tildeR ℬ
  right_inv := tildeR_tildeRInv ℬ

@[simp] theorem tildeREquiv_apply (φ : CharacterGroup R H A) :
    tildeREquiv ℬ φ = tildeR ℬ φ := by rfl

@[simp] theorem tildeREquiv_symm_apply (Z : InfinitesimalChar R H A) :
    (tildeREquiv ℬ).symm Z = tildeRInv ℬ Z := by rfl

end TildeREquiv

end DynkinScaling

section Witnesses

private lemma polynomial_rat_counit_eq_coeff_zero (p : Polynomial ℚ) :
    Coalgebra.counit (R := ℚ) p = p.coeff 0 := by
  rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.counit_monomial,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]

/-- Positive non-vacuity witness on `Polynomial ℚ`: nontrivial `Z`, `expConv ℬ Z ≠ 1`,
`logConv ℬ (expConv ℬ Z) = Z`, and `tildeR ℬ (expConv ℬ Z) = Z`. -/
private theorem polynomial_rat_characters_witness :
    let ℬ : ℕ → Submodule ℚ (Polynomial ℚ) := Polynomial.monomialSubmodule ℚ
    let _ : HopfAlgebra ℚ (Polynomial ℚ) := _root_.Bialgebra.hopfAlgebraOfConnectedGraded ℬ
    ∃ Z : InfinitesimalChar ℚ (Polynomial ℚ) ℚ,
      Nontrivial (Polynomial ℚ) ∧
      infCharEval Z Polynomial.X = 1 ∧
      expConv ℬ Z ≠ 1 ∧
      expConv ℬ Z Polynomial.X = 1 ∧
      logConv ℬ (expConv ℬ Z) = Z ∧
      tildeR ℬ (expConv ℬ Z) = Z := by
  let ℬ : ℕ → Submodule ℚ (Polynomial ℚ) := Polynomial.monomialSubmodule ℚ
  let _ : HopfAlgebra ℚ (Polynomial ℚ) := _root_.Bialgebra.hopfAlgebraOfConnectedGraded ℬ
  let Z : InfinitesimalChar ℚ (Polynomial ℚ) ℚ :=
    mkInfinitesimalChar (Polynomial.lcoeff ℚ 1) fun p q ↦ by
      simp only [Polynomial.lcoeff_apply, Polynomial.mul_coeff_one,
        polynomial_rat_counit_eq_coeff_zero, Algebra.algebraMap_self, RingHom.id_apply]; ring
  have hZX : infCharEval Z Polynomial.X = 1 := by simp [Z]
  have hexpX : (expConv (A := ℚ) ℬ Z).ofConv (Polynomial.X : Polynomial ℚ) = 1 := by
    rw [expConv_apply_eq_sum_range_of_mem_grade ℬ Z
      (Polynomial.X_mem_monomialSubmodule ℚ : (Polynomial.X : Polynomial ℚ) ∈ ℬ 1)
      (n := 1) (M := 2) (by decide), Finset.sum_range_succ, Finset.sum_range_one]; simp [hZX]
  have hne : expConv (A := ℚ) ℬ Z ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun φ : CharacterGroup ℚ (Polynomial ℚ) ℚ ↦ φ.ofConv Polynomial.X) h
    rw [hexpX, AlgHom.convOne_apply, Polynomial.counit_X, map_zero] at h1; exact one_ne_zero h1
  have htilde : tildeR (A := ℚ) ℬ (expConv (A := ℚ) ℬ Z) = Z := by
    rw [← tildeREquiv_apply (A := ℚ) ℬ]
    have hinv_eq : expConv (A := ℚ) ℬ Z = tildeRInv (A := ℚ) ℬ Z := by
      have hchar : (expConv (A := ℚ) ℬ Z).ofConv = Polynomial.aeval 1 :=
        Polynomial.algHom_ext (by simpa using hexpX)
      refine eq_tildeRInv_of_convMul_eq ℬ (expConv (A := ℚ) ℬ Z) ?_
      refine WithConv.ext (LinearMap.ext fun p ↦ ?_)
      rw [p.as_sum_range_C_mul_X_pow, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_X_eq_monomial]
      simp only [LinearMap.map_smul_of_tower]; congr 1
      have hL : (toConv (expConv (A := ℚ) ℬ Z).ofConv.toLinearMap * toConv (infCharEval Z)).ofConv
          (Polynomial.X ^ n) = (n : ℚ) := by
        rw [LinearMap.convMul_apply, Polynomial.comul_X_pow, map_sum, map_sum]
        simp only [map_nsmul, _root_.TensorProduct.map_tmul, AlgHom.toLinearMap_apply, hchar,
          Polynomial.aeval_X_pow, one_pow, Z, infCharEval_mkInfinitesimalChar,
          Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, LinearMap.mul'_apply, one_mul]
        cases n with
        | zero => simp
        | succ n' =>
          rw [Finset.sum_eq_single (n', 1)]
          · simp [Nat.choose_succ_self_right]
          · intro ab hab hne'; rw [Finset.mem_antidiagonal] at hab
            have hab2 : ab.2 ≠ 1 := fun h2 ↦ hne' (Prod.ext (by omega) h2)
            simp [Ne.symm hab2]
          · intro hn1; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hn1
      have hR : (toConv ((expConv (A := ℚ) ℬ Z).ofConv.toLinearMap ∘ₗ
          (Bialgebra.gradingDer ℬ).toLinearMap)).ofConv (Polynomial.X ^ n) = (n : ℚ) := by
        simp [Bialgebra.gradingDer_of_mem_grade ℬ (Polynomial.X_pow_mem_monomialSubmodule ℚ n),
          hchar]
      exact hL.trans hR.symm
    conv_lhs => rw [hinv_eq]
    exact (tildeREquiv (A := ℚ) ℬ).apply_symm_apply Z
  exact ⟨Z, inferInstance, hZX, hne, hexpX, logConv_expConv ℬ Z, htilde⟩

end Witnesses

end PaperLib.ConnesKreimer
