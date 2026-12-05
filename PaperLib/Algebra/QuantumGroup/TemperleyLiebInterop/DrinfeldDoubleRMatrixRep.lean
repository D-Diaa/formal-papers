module

public import PaperLib.Algebra.QuantumGroup.BraidedModule
public import PaperLib.Algebra.QuantumGroup.DrinfeldDouble
public import PaperLib.Algebra.QuantumGroup.DrinfeldDoubleHopf
public import PaperLib.Algebra.QuantumGroup.TemperleyLiebInterop.JonesWenzlMarkovTraceBridge
public import PaperLib.RepresentationTheory.QuantumGroup.UniversalRMatrix
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.QuantumGroups.UqSl2.Pivotal
public import TauCeti.QuantumGroups.UqSl2.TensorProduct

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kauffman-Bracket Braids, Drinfeld-Double Yang–Baxter Braiding, and `U_q(sl₂)` Bridges

This module bridges `JonesWenzlMarkovTraceBridge` with
`PaperLib.Algebra.QuantumGroup.{BraidedModule,DrinfeldDouble,DrinfeldDoubleHopf}`,
`PaperLib.RepresentationTheory.QuantumGroup.UniversalRMatrix`, and `TauCeti.QuantumGroups.UqSl2`:

1. **Kauffman-bracket braid representation** (`\label{thm:kauffman-tl-rep}`): for `a : Rˣ` and
   `δ = -(a² + a⁻²)`, `kauffmanBracket_temperleyLieb_rep : BraidGroup n →* (TemperleyLieb R δ n)ˣ`
   obeys the quadratic Hecke relation and Markov Type II stabilization writhe law (`-a^{±3}`).
2. **Drinfeld-double Yang–Baxter braiding** (`\label{thm:drinfeld-double-yb}`): any universal
   $R$-matrix `𝓡` on `HopfAlgebra.DrinfeldDouble P hSH` satisfies the Yang–Baxter braid identity
   `drinfeldDouble_braidedModule_yangBaxter` and induces `drinfeldDoubleBraidGroup3Hom`.
3. **Fundamental `U_q(sl₂)` rep of `TL_n(-(q + q⁻¹))`** (`\label{thm:uqsl2-fund-tl-hom}`): on
   `fundTensorPowerObj q n`, the spin-model Temperley–Lieb generators commute with `UqSl2 q`,
   yielding `quantumSl2_fundamental_temperleyLieb_hom`; on two strands this recovers
   `PaperLib.UqSl2.fundamentalCheckRMatrix hq hs - q • 1` and
   `PaperLib.UqSl2.ladderBraiding hq hs 1 1`.
4. **Ribbon and quantum-trace Markov compatibility** (`\label{thm:ribbon-trace-markov}`): the
   spherical quantum trace on `FiniteHopfModuleCat ℂ (UqSl2 q)` matches `(-1)^n * markovTrace`,
   reproducing `normalizedMarkovTrace` and `quantumDim (L_n^+)` on `jonesWenzl δ n`, and lifts to
   general ribbon Hopf algebras via `ribbonTrace_markov_compatibility_of_ribbonElement`.
-/

public noncomputable section

namespace QuantumAlgebra.TemperleyLiebInterop

open CategoryTheory MonoidalCategory
open TauCeti TauCeti.TemperleyLieb TauCeti.BialgebraModule

/-! ### Section 1: Kauffman-Bracket Braid-Group Representation in `TemperleyLieb` -/

section KauffmanBraidRep

variable {R : Type*} [CommRing R]

/-- The invertible Kauffman crossing `a • 1 + a⁻¹ • e δ i` as a unit in `TemperleyLieb R δ n`
when `δ = -(a² + a⁻²)`. -/
def kauffmanCrossingUnit {δ : R} (a : Rˣ)
    (hδ : δ = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) {n : ℕ} (i : Fin (n - 1)) :
    (TemperleyLieb R δ n)ˣ where
  val := crossing δ (a : R) ((a⁻¹ : Rˣ) : R) i
  inv := crossing δ ((a⁻¹ : Rˣ) : R) (a : R) i
  val_inv := crossing_mul_crossing_swap_eq_one a.mul_inv hδ i
  inv_val := crossing_mul_crossing_swap_eq_one a.inv_mul (by rw [hδ]; ring) i

/-- Underlying Temperley–Lieb element of `kauffmanCrossingUnit`. -/
@[simp]
theorem val_kauffmanCrossingUnit {δ : R} (a : Rˣ)
    (hδ : δ = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) {n : ℕ} (i : Fin (n - 1)) :
    (kauffmanCrossingUnit a hδ i : TemperleyLieb R δ n) =
      crossing δ (a : R) ((a⁻¹ : Rˣ) : R) i := by rfl

/-- Underlying Temperley–Lieb element of `(kauffmanCrossingUnit a hδ i)⁻¹`. -/
@[simp]
theorem val_inv_kauffmanCrossingUnit {δ : R} (a : Rˣ)
    (hδ : δ = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) {n : ℕ} (i : Fin (n - 1)) :
    (((kauffmanCrossingUnit a hδ i)⁻¹ : (TemperleyLieb R δ n)ˣ) : TemperleyLieb R δ n) =
      crossing δ ((a⁻¹ : Rˣ) : R) (a : R) i := by rfl

/-- **Kauffman-bracket representation of `BraidGroup n` into `(TemperleyLieb R δ n)ˣ`.**
Each Artin generator `σ_i` maps to the Kauffman crossing unit `a • 1 + a⁻¹ • e δ i`, obeying
distant commutation and the adjacent Artin braid relation when `δ = -(a² + a⁻²)`. -/
@[nolint defsWithUnderscore]
def kauffmanBracket_temperleyLieb_rep {δ : R} (a : Rˣ)
    (hδ : δ = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) (n : ℕ) :
    BraidGroup n →* (TemperleyLieb R δ n)ˣ :=
  BraidGroup.lift (kauffmanCrossingUnit a hδ)
    (fun h ↦ Units.ext (crossing_mul_crossing_comm _ _ _ _ h))
    (fun h ↦ Units.ext <| by
      simp only [Units.val_mul, val_kauffmanCrossingUnit]
      refine crossing_braid ?_ h; rw [hδ, a.mul_inv]; ring)

/-- Evaluation of `kauffmanBracket_temperleyLieb_rep` on an Artin generator `σ_i`. -/
@[simp]
theorem kauffmanBracket_temperleyLieb_rep_sigma {δ : R} (a : Rˣ)
    (hδ : δ = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) (n : ℕ) (i : Fin (n - 1)) :
    kauffmanBracket_temperleyLieb_rep a hδ n (BraidGroup.sigma i) =
      kauffmanCrossingUnit a hδ i := by simp [kauffmanBracket_temperleyLieb_rep]

/-- Evaluation of `kauffmanBracket_temperleyLieb_rep` on an inverse Artin generator `σ_i⁻¹`. -/
@[simp]
theorem kauffmanBracket_temperleyLieb_rep_sigma_inv {δ : R} (a : Rˣ)
    (hδ : δ = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) (n : ℕ) (i : Fin (n - 1)) :
    kauffmanBracket_temperleyLieb_rep a hδ n (BraidGroup.sigma i)⁻¹ =
      (kauffmanCrossingUnit a hδ i)⁻¹ := by simp [kauffmanBracket_temperleyLieb_rep]

/-- **Quadratic Hecke relation** for the Kauffman crossing generators:
`(ρ(σ_i) - a • 1) * (ρ(σ_i) + a⁻³ • 1) = 0`. -/
theorem kauffmanBracket_temperleyLieb_rep_quadratic {δ : R} (a : Rˣ)
    (hδ : δ = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) (n : ℕ) (i : Fin (n - 1)) :
    ((kauffmanBracket_temperleyLieb_rep a hδ n (BraidGroup.sigma i) : TemperleyLieb R δ n) -
        (a : R) • 1) *
      ((kauffmanBracket_temperleyLieb_rep a hδ n (BraidGroup.sigma i) : TemperleyLieb R δ n) +
        (((a⁻¹ : Rˣ) : R) ^ 3) • 1) = 0 := by
  rw [kauffmanBracket_temperleyLieb_rep_sigma, val_kauffmanCrossingUnit, crossing_def]
  have hleft : ((a : R) • (1 : TemperleyLieb R δ n) + ((a⁻¹ : Rˣ) : R) • e δ i) - (a : R) • 1 =
      ((a⁻¹ : Rˣ) : R) • e δ i := by abel
  rw [hleft, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc,
    e_mul_self, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
  rw [show (a : R) * ((a⁻¹ : Rˣ) : R) + ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) * δ +
      ((a⁻¹ : Rˣ) : R) ^ 3 * ((a⁻¹ : Rˣ) : R) = 0 by
    rw [hδ]; linear_combination -((a : R) * ((a⁻¹ : Rˣ) : R)) * a.mul_inv, zero_smul]

/-- **Markov Type II stabilization writhe law**: multiplying an included tangle `ι(x)` by the last
positive (resp. negative) Kauffman crossing multiplies any Markov trace by `-a³` (resp. `-a⁻³`). -/
theorem kauffmanBracket_temperleyLieb_rep_markov_stabilize {δ : R} (a : Rˣ)
    (hδ : δ = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2))
    {tr : ∀ k : ℕ, TemperleyLieb R δ k →ₗ[R] R} (htr : IsMarkovTrace R δ tr) {n : ℕ}
    (x : TemperleyLieb R δ (n + 1)) :
    tr (n + 2) (strandIncl x *
        (kauffmanBracket_temperleyLieb_rep a hδ (n + 2) (BraidGroup.sigma (Fin.last n)) :
          TemperleyLieb R δ (n + 2))) = -((a : R) ^ 3) * tr (n + 1) x ∧
    tr (n + 2) (strandIncl x *
        (kauffmanBracket_temperleyLieb_rep a hδ (n + 2) (BraidGroup.sigma (Fin.last n))⁻¹ :
          TemperleyLieb R δ (n + 2))) = -(((a⁻¹ : Rˣ) : R) ^ 3) * tr (n + 1) x := by
  have hstep (u v : R) : tr (n + 2) (strandIncl x * crossing δ u v (Fin.last n)) =
      (u * δ + v) * tr (n + 1) x := by
    rw [crossing_def, mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add, map_smul, map_smul,
      htr.map_strandIncl, htr.map_strandIncl_mul_e_last, smul_eq_mul, smul_eq_mul]; ring
  have hc₁ : (a : R) * δ + ((a⁻¹ : Rˣ) : R) = -((a : R) ^ 3) := by
    rw [hδ]; linear_combination -((a⁻¹ : Rˣ) : R) * a.mul_inv
  have hc₂ : ((a⁻¹ : Rˣ) : R) * δ + (a : R) = -(((a⁻¹ : Rˣ) : R) ^ 3) := by
    rw [hδ]; linear_combination -(a : R) * a.inv_mul
  exact ⟨by rw [kauffmanBracket_temperleyLieb_rep_sigma, val_kauffmanCrossingUnit, hstep, hc₁],
         by rw [kauffmanBracket_temperleyLieb_rep_sigma_inv, val_inv_kauffmanCrossingUnit, hstep,
           hc₂]⟩

end KauffmanBraidRep

/-! ### Section 2: Yang–Baxter Braiding Compatibility on Drinfeld Quantum Doubles -/

section DrinfeldDoubleYangBaxter

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [Semiring K] [Bialgebra R K]
variable {P : HopfAlgebra.HopfPairing R H K}
  {hSH : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}

/-- **Quantum Yang–Baxter braiding equation on Drinfeld-double modules.**
For any universal $R$-matrix `𝓡` on Drinfeld's quantum double
`D = HopfAlgebra.DrinfeldDouble P hSH` and any three `D`-modules `M, N, Q`, the module-level
braiding equivalences `BialgebraModule.braidEquiv 𝓡` satisfy the Yang–Baxter braid identity
`β₁₂ ∘ β₂₃ ∘ β₁₂ = β₂₃ ∘ β₁₂ ∘ β₂₃` on `(M ⊗ N) ⊗ Q ≃ₗ[D] (Q ⊗ N) ⊗ M`. -/
theorem drinfeldDouble_braidedModule_yangBaxter
    (𝓡 : Bialgebra.UniversalRMatrix R (HopfAlgebra.DrinfeldDouble P hSH)) (M N Q : Type*)
    [AddCommMonoid M] [Module R M] [Module (HopfAlgebra.DrinfeldDouble P hSH) M]
    [IsScalarTower R (HopfAlgebra.DrinfeldDouble P hSH) M]
    [AddCommMonoid N] [Module R N] [Module (HopfAlgebra.DrinfeldDouble P hSH) N]
    [IsScalarTower R (HopfAlgebra.DrinfeldDouble P hSH) N]
    [AddCommMonoid Q] [Module R Q] [Module (HopfAlgebra.DrinfeldDouble P hSH) Q]
    [IsScalarTower R (HopfAlgebra.DrinfeldDouble P hSH) Q] :
    let D := HopfAlgebra.DrinfeldDouble P hSH
    ((((tensorCongr R D (braidEquiv 𝓡 M N) (LinearEquiv.refl D Q)).trans (assoc R D N M Q)).trans
      (tensorCongr R D (LinearEquiv.refl D N) (braidEquiv 𝓡 M Q))).trans
        (assoc R D N Q M).symm).trans
      (tensorCongr R D (braidEquiv 𝓡 N Q) (LinearEquiv.refl D M)) =
    ((((((assoc R D M N Q).trans
        (tensorCongr R D (LinearEquiv.refl D M) (braidEquiv 𝓡 N Q))).trans
      (assoc R D M Q N).symm).trans
        (tensorCongr R D (braidEquiv 𝓡 M Q) (LinearEquiv.refl D N))).trans (assoc R D Q M N)).trans
      (tensorCongr R D (LinearEquiv.refl D Q)
        (braidEquiv 𝓡 M N))).trans (assoc R D Q N M).symm := by
  intro D
  have hnat : (braidEquiv 𝓡 M (Tensor R D N Q)).trans
      (tensorCongr R D (braidEquiv 𝓡 N Q) (LinearEquiv.refl D M)) =
      (tensorCongr R D (LinearEquiv.refl D M) (braidEquiv 𝓡 N Q)).trans
        (braidEquiv 𝓡 M (Tensor R D Q N)) := LinearEquiv.ext fun z ↦ by
    simp only [LinearEquiv.trans_apply, tensorCongr_apply, LinearEquiv.refl_toLinearMap]
    exact (braidEquiv_tensorMap 𝓡 LinearMap.id (braidEquiv 𝓡 N Q).toLinearMap z).symm
  refine LinearEquiv.ext fun z ↦ ?_
  have h1 := LinearEquiv.congr_fun (braidEquiv_hexagon_forward 𝓡 M N Q).symm z
  have h2 := LinearEquiv.congr_fun hnat ((assoc R D M N Q) z)
  have h3 := LinearEquiv.congr_fun (braidEquiv_hexagon_forward 𝓡 M Q N).symm
    ((assoc R D M Q N).symm
      ((tensorCongr R D (LinearEquiv.refl D M) (braidEquiv 𝓡 N Q)) ((assoc R D M N Q) z)))
  simp only [LinearEquiv.trans_apply, D] at h1 h2 h3 ⊢
  rw [LinearEquiv.apply_symm_apply] at h3
  rw [h1, LinearEquiv.symm_apply_apply, h2]
  exact (LinearEquiv.eq_symm_apply (assoc R (HopfAlgebra.DrinfeldDouble P hSH) Q N M)).mpr h3.symm

/-- Pointwise evaluation form of `drinfeldDouble_braidedModule_yangBaxter`. -/
theorem drinfeldDouble_braidedModule_yangBaxter_apply
    (𝓡 : Bialgebra.UniversalRMatrix R (HopfAlgebra.DrinfeldDouble P hSH)) (M N Q : Type*)
    [AddCommMonoid M] [Module R M] [Module (HopfAlgebra.DrinfeldDouble P hSH) M]
    [IsScalarTower R (HopfAlgebra.DrinfeldDouble P hSH) M]
    [AddCommMonoid N] [Module R N] [Module (HopfAlgebra.DrinfeldDouble P hSH) N]
    [IsScalarTower R (HopfAlgebra.DrinfeldDouble P hSH) N]
    [AddCommMonoid Q] [Module R Q] [Module (HopfAlgebra.DrinfeldDouble P hSH) Q]
    [IsScalarTower R (HopfAlgebra.DrinfeldDouble P hSH) Q]
    (z : Tensor R (HopfAlgebra.DrinfeldDouble P hSH)
      (Tensor R (HopfAlgebra.DrinfeldDouble P hSH) M N) Q) :
    let D := HopfAlgebra.DrinfeldDouble P hSH
    tensorCongr R D (braidEquiv 𝓡 N Q) (LinearEquiv.refl D M)
      ((assoc R D N Q M).symm (tensorCongr R D (LinearEquiv.refl D N) (braidEquiv 𝓡 M Q)
        (assoc R D N M Q (tensorCongr R D (braidEquiv 𝓡 M N) (LinearEquiv.refl D Q) z)))) =
    (assoc R D Q N M).symm (tensorCongr R D (LinearEquiv.refl D Q) (braidEquiv 𝓡 M N)
      (assoc R D Q M N (tensorCongr R D (braidEquiv 𝓡 M Q) (LinearEquiv.refl D N)
        ((assoc R D M Q N).symm (tensorCongr R D (LinearEquiv.refl D M) (braidEquiv 𝓡 N Q)
          (assoc R D M N Q z)))))) :=
  LinearEquiv.congr_fun (drinfeldDouble_braidedModule_yangBaxter 𝓡 M N Q) z

/-- Induced 3-strand Artin braid group representation on `Tensor R D (Tensor R D M M) M` for any
universal $R$-matrix `𝓡` on `D = HopfAlgebra.DrinfeldDouble P hSH`, sending `σ₀` to `β₁₂` and
`σ₁` to `α⁻¹ ∘ β₂₃ ∘ α`. -/
def drinfeldDoubleBraidGroup3Hom
    (𝓡 : Bialgebra.UniversalRMatrix R (HopfAlgebra.DrinfeldDouble P hSH)) (M : Type*)
    [AddCommMonoid M] [Module R M] [Module (HopfAlgebra.DrinfeldDouble P hSH) M]
    [IsScalarTower R (HopfAlgebra.DrinfeldDouble P hSH) M] :
    let D := HopfAlgebra.DrinfeldDouble P hSH
    BraidGroup 3 →* (Tensor R D (Tensor R D M M) M ≃ₗ[D] Tensor R D (Tensor R D M M) M) :=
  let D := HopfAlgebra.DrinfeldDouble P hSH
  let s0 : Tensor R D (Tensor R D M M) M ≃ₗ[D] Tensor R D (Tensor R D M M) M :=
    tensorCongr R D (braidEquiv 𝓡 M M) (LinearEquiv.refl D M)
  let s1 : Tensor R D (Tensor R D M M) M ≃ₗ[D] Tensor R D (Tensor R D M M) M :=
    ((assoc R D M M M).trans (tensorCongr R D (LinearEquiv.refl D M) (braidEquiv 𝓡 M M))).trans
      (assoc R D M M M).symm
  BraidGroup.lift (fun i : Fin 2 ↦ if i = 0 then s0 else s1) (fun {i j} h ↦ by omega)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j <;> try omega
      · exact LinearEquiv.ext fun z ↦ by
          simpa only [Fin.mk_zero, ↓reduceIte, Fin.mk_one, one_ne_zero, mul_apply_eq_comp,
            LinearEquiv.trans_apply, s0, s1, D] using
            drinfeldDouble_braidedModule_yangBaxter_apply 𝓡 M M M z
      · exact LinearEquiv.ext fun z ↦ by
          simpa only [Fin.mk_zero, ↓reduceIte, Fin.mk_one, one_ne_zero, mul_apply_eq_comp,
            LinearEquiv.trans_apply, s0, s1, D] using
            (drinfeldDouble_braidedModule_yangBaxter_apply 𝓡 M M M z).symm)

end DrinfeldDoubleYangBaxter

private lemma mul_counit_smul_comul {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [Coalgebra R A] (c₁ c₂ : R) (a : A) :
    LinearMap.mul' R R (_root_.TensorProduct.map
      (c₁ • Coalgebra.counit (R := R) (A := A)) (c₂ • Coalgebra.counit (R := R) (A := A))
      (Coalgebra.comul (R := R) a)) = c₁ * c₂ * Coalgebra.counit (R := R) a := by
  have h1 : Coalgebra.counit (R := R) (_root_.TensorProduct.lid R A
      ((Coalgebra.counit (R := R)).rTensor A (Coalgebra.comul (R := R) a))) =
      Coalgebra.counit (R := R) a := by
    simpa only [Function.comp_apply, _root_.TensorProduct.lid_tmul, one_smul] using
      congrArg (Coalgebra.counit (R := R) ∘ (_root_.TensorProduct.lid R A))
        (Coalgebra.rTensor_counit_comul (R := R) a)
  have h2 : LinearMap.mul' R R ∘ₗ _root_.TensorProduct.map
      (c₁ • Coalgebra.counit (R := R) (A := A)) (c₂ • Coalgebra.counit (R := R) (A := A)) =
      (c₁ * c₂) • (Coalgebra.counit (R := R) ∘ₗ (_root_.TensorProduct.lid R A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R)).rTensor A) :=
    _root_.TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.smul_apply,
        LinearMap.mul'_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
        _root_.TensorProduct.lid_tmul, map_smul, smul_eq_mul]; ring
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    smul_eq_mul, h1] using LinearMap.congr_fun h2 (Coalgebra.comul (R := R) a)

private def counitPairingMap (R H K : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring K] [Bialgebra R K] : H →ₗ[R] K →ₗ[R] R where
  toFun a := Coalgebra.counit (R := R) a • Coalgebra.counit (R := R)
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp [mul_assoc]

/-- The trivial skew-Hopf pairing `P(a, b) = ε(a) * ε(b)` between any two `R`-bialgebras. -/
def trivialHopfPairing (R H K : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring K] [Bialgebra R K] : HopfAlgebra.HopfPairing R H K where
  toLinearMap := counitPairingMap R H K
  pair_mul_right' a b₁ b₂ := by
    change Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) (b₁ * b₂) = _
    have hflip (b : K) : LinearMap.flip (counitPairingMap R H K) b =
        Coalgebra.counit (R := R) b • Coalgebra.counit (R := R) (A := H) := by
      ext; simp [counitPairingMap, mul_comm]
    rw [Bialgebra.counit_mul, hflip b₁, hflip b₂, mul_counit_smul_comul]; ring
  pair_one_right' a := by
    change Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) (1 : K) = _
    rw [Bialgebra.counit_one, mul_one]
  pair_mul_left' a₁ a₂ b := by
    change Coalgebra.counit (R := R) (a₁ * a₂) * Coalgebra.counit (R := R) b = _
    have hev (a : H) : counitPairingMap R H K a =
        Coalgebra.counit (R := R) a • Coalgebra.counit (R := R) := rfl
    rw [Bialgebra.counit_mul, hev a₁, hev a₂, mul_counit_smul_comul]; ring
  pair_one_left' b := by
    change Coalgebra.counit (R := R) (1 : H) * Coalgebra.counit (R := R) b = _
    rw [Bialgebra.counit_one, one_mul]

/-- Evaluation formula for `trivialHopfPairing`. -/
@[simp]
theorem trivialHopfPairing_apply (R H K : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring K] [Bialgebra R K] (a : H) (b : K) :
    trivialHopfPairing R H K a b = Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) b := by
  rfl

/-- Concrete non-vacuity witness for `drinfeldDouble_braidedModule_yangBaxter`: on the Drinfeld
double of `MonoidAlgebra ℚ Bialgebra.KleinFourGroup` with itself under `trivialHopfPairing`,
lifting `Bialgebra.UniversalRMatrix.kleinFourRMatrix ℚ` yields a genuine non-triangular universal
$R$-matrix whose braiding is non-symmetric yet satisfies the Yang–Baxter equation. -/
theorem exists_nontrivial_drinfeldDouble_yangBaxter_witness :
    let H := MonoidAlgebra ℚ Bialgebra.KleinFourGroup
    have hSH : Function.Bijective (HopfAlgebra.antipode ℚ : H →ₗ[ℚ] H) :=
      (Bialgebra.UniversalRMatrix.trivialOfCocomm ℚ H).antipode_bijective
    ∃ 𝓡 : Bialgebra.UniversalRMatrix ℚ
        (HopfAlgebra.DrinfeldDouble (trivialHopfPairing ℚ H H) hSH),
      ¬ 𝓡.IsTriangular := by
  intro H hSH
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let P := trivialHopfPairing ℚ H H
  let D := HopfAlgebra.DrinfeldDouble P hSH
  let eD := HopfAlgebra.DrinfeldDouble.toTensorCoalgEquiv P hSH
  let eDlin : D ≃ₗ[ℚ] _root_.TensorProduct ℚ H H :=
    { toFun := eD, invFun := eD.symm, left_inv := eD.left_inv, right_inv := eD.right_inv,
      map_add' := eD.map_add, map_smul' := eD.map_smul }
  have hD_cocomm : Coalgebra.IsCocomm ℚ D := ⟨LinearMap.ext fun x ↦
    (_root_.TensorProduct.congr eDlin eDlin).injective <| by
      have h1 : _root_.TensorProduct.map eD.toLinearMap eD.toLinearMap
          (Coalgebra.comul (R := ℚ) x) = Coalgebra.comul (R := ℚ) (eD x) :=
        LinearMap.congr_fun eD.map_comp_comul x
      have h2 := LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
        _root_.TensorProduct.map eD.toLinearMap eD.toLinearMap ∘ₗ
          (_root_.TensorProduct.comm ℚ D D).toLinearMap =
        (_root_.TensorProduct.comm ℚ (_root_.TensorProduct ℚ H H)
          (_root_.TensorProduct ℚ H H)).toLinearMap ∘ₗ
          _root_.TensorProduct.map eD.toLinearMap eD.toLinearMap) (Coalgebra.comul (R := ℚ) x)
      change _root_.TensorProduct.map eD.toLinearMap eD.toLinearMap _ =
        _root_.TensorProduct.map eD.toLinearMap eD.toLinearMap _
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, Coalgebra.comm_comul]
        using h2⟩
  let g : D := HopfAlgebra.DrinfeldDouble.inlBialgHom P hSH (Bialgebra.kleinFourGenLeft ℚ)
  let h : D := HopfAlgebra.DrinfeldDouble.inlBialgHom P hSH (Bialgebra.kleinFourGenRight ℚ)
  have hgl_g : IsGroupLikeElem ℚ g :=
    IsGroupLikeElem.map (HopfAlgebra.DrinfeldDouble.inlBialgHom P hSH)
      (Bialgebra.kleinFourGenLeft_def ℚ ▸ MonoidAlgebra.isGroupLikeElem_single_one _)
  have hgl_h : IsGroupLikeElem ℚ h :=
    IsGroupLikeElem.map (HopfAlgebra.DrinfeldDouble.inlBialgHom P hSH)
      (Bialgebra.kleinFourGenRight_def ℚ ▸ MonoidAlgebra.isGroupLikeElem_single_one _)
  have hg_sq : g ^ 2 = 1 := by rw [← map_pow, Bialgebra.kleinFourGenLeft_sq, map_one]
  have hh_sq : h ^ 2 = 1 := by rw [← map_pow, Bialgebra.kleinFourGenRight_sq, map_one]
  have hswap (b a : H) : HopfAlgebra.DrinfeldDouble.swapMul P hSH b a = a ⊗ₜ[ℚ] b := by
    let ra₁ := Coalgebra.Repr.arbitrary ℚ a
    let rb₁ := Coalgebra.Repr.arbitrary ℚ b
    let ra₂ i := Coalgebra.Repr.arbitrary ℚ (ra₁.left i)
    let rb₂ j := Coalgebra.Repr.arbitrary ℚ (rb₁.left j)
    have hcu_Sinv (x : H) : Coalgebra.counit (R := ℚ) (TauCeti.HopfAlgebra.inverseAntipode hSH x) =
        Coalgebra.counit (R := ℚ) x := by
      conv_rhs => rw [← TauCeti.HopfAlgebra.antipode_inverseAntipode hSH x]
      exact (HopfAlgebra.counit_antipode (R := ℚ) _).symm
    have hrec {x : H} (r₁ : Coalgebra.Repr ℚ x (H × H))
        (r₂ : ∀ i, Coalgebra.Repr ℚ (r₁.left i) (H × H)) :
        ∑ i ∈ r₁.index, ∑ i' ∈ (r₂ i).index,
          (Coalgebra.counit (R := ℚ) ((r₂ i).left i') * Coalgebra.counit (R := ℚ) (r₁.right i)) •
            (r₂ i).right i' = x := by
      have hstep (i : H × H) : ∑ i' ∈ (r₂ i).index,
          (Coalgebra.counit (R := ℚ) ((r₂ i).left i') * Coalgebra.counit (R := ℚ) (r₁.right i)) •
            (r₂ i).right i' = Coalgebra.counit (R := ℚ) (r₁.right i) • r₁.left i := by
        have h1 := congrArg (_root_.TensorProduct.lid ℚ H)
          (Coalgebra.rTensor_counit_comul (r₁.left i))
        rw [← (r₂ i).eq, map_sum] at h1
        have h2 : ∑ i' ∈ (r₂ i).index,
            Coalgebra.counit (R := ℚ) ((r₂ i).left i') • (r₂ i).right i' = r₁.left i := by
          simpa only [map_sum, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul,
            one_smul] using h1
        exact (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, ← smul_smul]).trans
          ((Finset.smul_sum).symm.trans (congrArg _ h2))
      simp_rw [hstep]
      have h1 := congrArg (_root_.TensorProduct.rid ℚ H) (Coalgebra.lTensor_counit_comul x)
      rw [← r₁.eq, map_sum] at h1
      simpa only [map_sum, LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, one_smul] using h1
    have ha := hrec ra₁ ra₂; have hb := hrec rb₁ rb₂
    rw [HopfAlgebra.DrinfeldDouble.swapMul_repr P hSH ra₁ ra₂ rb₁ rb₂]
    conv_rhs => rw [← ha, ← hb]
    simp only [_root_.TensorProduct.sum_tmul]
    simp only [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.smul_tmul',
      _root_.TensorProduct.tmul_smul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [P, trivialHopfPairing_apply, hcu_Sinv, smul_smul]; congr 1; ring_nf
  have hD_comm : ∀ x y : D, Commute x y := fun x y ↦ by
    induction x using HopfAlgebra.DrinfeldDouble.induction_on with
    | add _ _ hx₁ hx₂ => exact hx₁.add_left hx₂
    | tmul a₁ b₁ =>
      induction y using HopfAlgebra.DrinfeldDouble.induction_on with
      | add _ _ hy₁ hy₂ => exact hy₁.add_right hy₂
      | tmul a₂ b₂ =>
        rw [commute_iff_eq, HopfAlgebra.DrinfeldDouble.tmul_mul_tmul,
          HopfAlgebra.DrinfeldDouble.tmul_mul_tmul, hswap, hswap]
        simp only [HopfAlgebra.DrinfeldDouble.mulRightK_tmul,
          HopfAlgebra.DrinfeldDouble.mulLeftH_tmul]
        congr 1; rw [mul_comm a₁ a₂, mul_comm b₁ b₂]
  refine ⟨Bialgebra.UniversalRMatrix.ofGroupLikeInvolutions g h hgl_g hgl_h hg_sq hh_sq
    (hD_comm g) (hD_comm h), ?_⟩
  rw [Bialgebra.UniversalRMatrix.isTriangular_ofGroupLikeInvolutions_iff]
  intro heq
  let proj : D →ₗ[ℚ] H :=
    (_root_.TensorProduct.rid ℚ H).toLinearMap ∘ₗ (Coalgebra.counit (R := ℚ)).lTensor H ∘ₗ
      (HopfAlgebra.DrinfeldDouble.toTensorLinearEquiv P hSH).toLinearMap
  have hproj_inl (a : H) : proj (HopfAlgebra.DrinfeldDouble.inlBialgHom P hSH a) = a := by
    dsimp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [HopfAlgebra.DrinfeldDouble.inlBialgHom_apply,
      HopfAlgebra.DrinfeldDouble.toTensorLinearEquiv_apply,
      HopfAlgebra.DrinfeldDouble.toTensor_tmul]
    simp [Bialgebra.counit_one]
  have hproj_one : proj 1 = 1 := by simpa [map_one] using hproj_inl 1
  exact Bialgebra.UniversalRMatrix.not_isTriangular_kleinFourRMatrix (R := ℚ)
    ((Bialgebra.UniversalRMatrix.isTriangular_ofGroupLikeInvolutions_iff _ _ _ _ _ _ _ _).mpr <| by
      simpa only [Bialgebra.bicharInvolutionElem_def, map_smul, map_add, map_sub,
        _root_.TensorProduct.map_tmul, hproj_one, g, h,
        hproj_inl (Bialgebra.kleinFourGenLeft ℚ),
        hproj_inl (Bialgebra.kleinFourGenRight ℚ)] using
        congrArg (_root_.TensorProduct.map proj proj) heq)

/-! ### Section 3: Fundamental `U_q(sl₂)` Tensor-Power Representation of `TL_n(-(q + q⁻¹))` -/

section UqSl2FundamentalRep

/-- The unit in `ℂˣ` associated to a nonzero complex parameter `q` with `[Fact (q ≠ 0)]`. -/
def uqSl2Unit (q : ℂ) [Fact (q ≠ 0)] : ℂˣ := Units.mk0 q (Fact.out : q ≠ 0)

/-- Coercion of `uqSl2Unit q` to `ℂ` is `q`. -/
@[simp]
theorem val_uqSl2Unit (q : ℂ) [Fact (q ≠ 0)] : (uqSl2Unit q : ℂ) = q := by rfl

/-- Coercion of `(uqSl2Unit q)⁻¹` to `ℂ` is `q⁻¹`. -/
theorem val_inv_uqSl2Unit (q : ℂ) [Fact (q ≠ 0)] :
    (((uqSl2Unit q)⁻¹ : ℂˣ) : ℂ) = q⁻¹ := by simp [uqSl2Unit]

private def fundMod (q : ℂ) [Fact (q ≠ 0)] : FiniteHopfModuleCat ℂ (UqSl2 q) :=
  FiniteHopfModuleCat.of (UqSl2.LadderModule q 1 1)

/-- The `n`-fold monoidal tensor power `V^{⊗ n}` of the two-dimensional fundamental representation
`V = L_1^+ = UqSl2.LadderModule q 1 1` in `FiniteHopfModuleCat ℂ (UqSl2 q)`. -/
def fundTensorPowerObj (q : ℂ) [Fact (q ≠ 0)] : ℕ → FiniteHopfModuleCat ℂ (UqSl2 q)
  | 0 => 𝟙_ (FiniteHopfModuleCat ℂ (UqSl2 q))
  | n + 1 => fundTensorPowerObj q n ⊗ fundMod q

/-- Single-strand basis vector of the fundamental representation `L_1^+`:
`false ↦ v₀` (highest weight `+1`) and `true ↦ v₁` (lowest weight `-1`). -/
def fundSpinVec (q : ℂ) (b : Bool) : UqSl2.LadderModule q 1 1 :=
  if b then UqSl2.LadderModule.vec q 1 1 1 else UqSl2.LadderModule.vec q 1 1 0

private def fundSpinVecCat (q : ℂ) [Fact (q ≠ 0)] (b : Bool) : fundMod q := fundSpinVec q b

private def trivialEquivCat (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    (𝟙_ (FiniteHopfModuleCat k H) : FiniteHopfModuleCat k H) ≃ₗ[k] k := trivialEquiv k H

section CatTmulHelpers
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {X Y : FiniteHopfModuleCat k H}
private def catTmul (x : X) (y : Y) : (X ⊗ Y : FiniteHopfModuleCat k H) := tmul k H x y

private def tensorEquivCat (X Y : FiniteHopfModuleCat k H) :
    (X ⊗ Y : FiniteHopfModuleCat k H) ≃ₗ[k] _root_.TensorProduct k X Y := tensorEquiv k H X Y

private theorem tensorEquivCat_symm_tmul (x : X) (y : Y) :
    (tensorEquivCat X Y).symm (x ⊗ₜ[k] y) = catTmul x y := tensorEquiv_symm_tmul k H x y

private theorem smul_catTmul (c : k) (x : X) (y : Y) :
    catTmul (c • x) y = c • catTmul x y := (smul_tmul' k H c x y).symm

private theorem catTmul_smul (c : k) (x : X) (y : Y) :
    catTmul x (c • y) = c • catTmul x y := tmul_smul k H c x y

private theorem sum_catTmul {ι : Type*} (s : Finset ι) (f : ι → X) (y : Y) :
    catTmul (∑ i ∈ s, f i) y = ∑ i ∈ s, catTmul (f i) y := sum_tmul k H s f y

private theorem catTmul_zero (x : X) : catTmul x (0 : Y) = 0 := tmul_zero k H x

private theorem zero_catTmul (y : Y) : catTmul (0 : X) y = 0 := zero_tmul k H y

private theorem leftUnitor_catTmul (x : X) :
    FiniteHopfModuleCat.isoToLinearEquiv (λ_ X) (catTmul ((trivialEquivCat k H).symm 1) x) = x := by
  rw [FiniteHopfModuleCat.isoToLinearEquiv_apply]
  exact (FiniteHopfModuleCat.leftUnitor_hom_tmul ((trivialEquiv k H).symm 1) x).trans
    (by rw [LinearEquiv.apply_symm_apply, one_smul])
variable {q : ℂ} [Fact (q ≠ 0)] {U V : FiniteHopfModuleCat ℂ (UqSl2 q)}
private theorem catTmul_k (x : U) (y : V) :
    UqSl2.k q • catTmul x y = catTmul (UqSl2.k q • x) (UqSl2.k q • y) := UqSl2.k_smul_tmul q x y

private theorem catTmul_kInv (x : U) (y : V) : UqSl2.kInv q • catTmul x y =
    catTmul (UqSl2.kInv q • x) (UqSl2.kInv q • y) := UqSl2.kInv_smul_tmul q x y

private theorem catTmul_e (x : U) (y : V) :
    UqSl2.e q • catTmul x y = catTmul (UqSl2.e q • x) y + catTmul (UqSl2.k q • x) (UqSl2.e q • y) :=
  UqSl2.e_smul_tmul q x y

private theorem catTmul_f (x : U) (y : V) :
    UqSl2.f q • catTmul x y =
      catTmul (UqSl2.f q • x) (UqSl2.kInv q • y) + catTmul x (UqSl2.f q • y) :=
  UqSl2.f_smul_tmul q x y
end CatTmulHelpers

/-- Spin basis `v_s` (`s : Fin n → Bool`) of `fundTensorPowerObj q n`. -/
def spinBasisVec (q : ℂ) [Fact (q ≠ 0)] :
    (n : ℕ) → (Fin n → Bool) → fundTensorPowerObj q n
  | 0, _ => (trivialEquivCat ℂ (UqSl2 q)).symm 1
  | n + 1, s => catTmul (spinBasisVec q n (Fin.init s)) (fundSpinVecCat q (s (Fin.last n)))

private def boolEquivFin2 : Bool ≃ Fin 2 :=
  ⟨fun b ↦ if b then 1 else 0, fun i ↦ i == 1, fun b ↦ by cases b <;> decide,
    fun i ↦ by fin_cases i <;> decide⟩

private def ladderCatUqEquiv (q : ℂ) [Fact (q ≠ 0)] :
    UqSl2.LadderModule q 1 1 ≃ₗ[UqSl2 q] fundMod q := LinearEquiv.refl (UqSl2 q) _

private def ladderCatEquiv (q : ℂ) [Fact (q ≠ 0)] : UqSl2.LadderModule q 1 1 ≃ₗ[ℂ] fundMod q :=
  (ladderCatUqEquiv q).restrictScalars ℂ

private def fundSpinBasis (q : ℂ) [Fact (q ≠ 0)] : Module.Basis Bool ℂ (fundMod q) :=
  ((UqSl2.LadderModule.basis q 1 1).reindex boolEquivFin2.symm).map (ladderCatEquiv q)

private theorem fundSpinBasis_apply (q : ℂ) [Fact (q ≠ 0)] (b : Bool) :
    fundSpinBasis q b = fundSpinVecCat q b := by
  cases b <;>
    simp only [fundSpinBasis, Module.Basis.map_apply, Module.Basis.reindex_apply, boolEquivFin2,
      Equiv.symm_symm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, ladderCatEquiv,
      fundSpinVecCat, fundSpinVec]
  · exact (UqSl2.LadderModule.vec_coe (q := q) (m := 1) (ε := 1) (0 : Fin 2)).symm
  · exact (UqSl2.LadderModule.vec_coe (q := q) (m := 1) (ε := 1) (1 : Fin 2)).symm

/-- The `ℂ`-basis of `fundTensorPowerObj q n` indexed by spin configurations `s : Fin n → Bool`. -/
def spinBasis (q : ℂ) [Fact (q ≠ 0)] :
    (n : ℕ) → Module.Basis (Fin n → Bool) ℂ (fundTensorPowerObj q n)
  | 0 => (Module.Basis.singleton (Fin 0 → Bool) ℂ).map (trivialEquivCat ℂ (UqSl2 q)).symm
  | n + 1 =>
    (((spinBasis q n).tensorProduct (fundSpinBasis q)).map
      (tensorEquivCat (fundTensorPowerObj q n) (fundMod q)).symm).reindex
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ Bool))

/-- The basis vector `spinBasis q n s` coincides with `spinBasisVec q n s`. -/
@[simp]
theorem spinBasis_apply (q : ℂ) [Fact (q ≠ 0)] (n : ℕ) (s : Fin n → Bool) :
    spinBasis q n s = spinBasisVec q n s := by
  induction n with
  | zero =>
    exact (Module.Basis.map_apply (Module.Basis.singleton (Fin 0 → Bool) ℂ)
      (trivialEquivCat ℂ (UqSl2 q)).symm s).trans (by simp [Module.Basis.singleton_apply]; rfl)
  | succ n ih =>
    have hstep :
        ((((spinBasis q n).tensorProduct (fundSpinBasis q)).map
            (tensorEquivCat (fundTensorPowerObj q n) (fundMod q)).symm).reindex
          ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ Bool))) s =
        catTmul (spinBasisVec q n (Fin.init s)) (fundSpinVecCat q (s (Fin.last n))) := by
      simp only [Module.Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Module.Basis.map_apply]
      have hsnoc : ((Fin.snocEquiv fun _ : Fin (n + 1) ↦ Bool).symm s) =
          (s (Fin.last n), Fin.init s) := rfl
      rw [hsnoc, Prod.swap_prod_mk, Module.Basis.tensorProduct_apply, ih, fundSpinBasis_apply,
        tensorEquivCat_symm_tmul]
    exact hstep

/-- Single-strand eigenvalue of `K` on `L_1^+`: `q` on `false` (`v₀`), `q⁻¹` on `true` (`v₁`). -/
def kWeight (q : ℂ) (b : Bool) : ℂ := if b then q⁻¹ else q

/-- Single-strand eigenvalue of `K⁻¹` on `L_1^+`: `q⁻¹` on `false` (`v₀`), `q` on `true` (`v₁`). -/
def kInvWeight (q : ℂ) (b : Bool) : ℂ := if b then q else q⁻¹

private theorem kWeight_mul_antiparallel (q : ℂ) [Fact (q ≠ 0)] {b c : Bool} (h : b ≠ c) :
    kWeight q b * kWeight q c = 1 := by
  cases b <;> cases c <;>
    simp_all [kWeight, mul_inv_cancel₀ (Fact.out : q ≠ 0), inv_mul_cancel₀ (Fact.out : q ≠ 0)]

private theorem kInvWeight_mul_antiparallel (q : ℂ) [Fact (q ≠ 0)] {b c : Bool} (h : b ≠ c) :
    kInvWeight q b * kInvWeight q c = 1 := by
  cases b <;> cases c <;>
    simp_all [kInvWeight, mul_inv_cancel₀ (Fact.out : q ≠ 0), inv_mul_cancel₀ (Fact.out : q ≠ 0)]

/-- Relation between `kInvWeight` and the spin-model `markovWeight`: they differ by a minus sign. -/
theorem kInvWeight_eq_neg_markovWeight (q : ℂ) [Fact (q ≠ 0)] (b : Bool) :
    kInvWeight q b = -(markovWeight (uqSl2Unit q) b) := by cases b <;> simp [kInvWeight]

private theorem ladderCat_action_smul (q : ℂ) [Fact (q ≠ 0)] (a : UqSl2 q) (c : ℂ)
    (v : UqSl2.LadderModule q 1 1) (h : a • v = c • v) :
    a • (ladderCatUqEquiv q v) = c • (ladderCatUqEquiv q v) := by
  rw [← (ladderCatUqEquiv q).map_smul a v, h]
  change (ladderCatEquiv q) (c • v) = c • (ladderCatEquiv q) v
  exact (ladderCatEquiv q).map_smul c v

private theorem fundSpinVecCat_k (q : ℂ) [Fact (q ≠ 0)] (b : Bool) :
    UqSl2.k q • fundSpinVecCat q b = kWeight q b • fundSpinVecCat q b := by
  cases b
  · exact (ladderCat_action_smul q (UqSl2.k q) _ _
      (UqSl2.LadderModule.k_smul_vec (q := q) (m := 1) (ε := 1) 0)).trans
      (by simp [kWeight, ladderCatUqEquiv, fundSpinVecCat, fundSpinVec]; rfl)
  · exact (ladderCat_action_smul q (UqSl2.k q) _ _
      (UqSl2.LadderModule.k_smul_vec (q := q) (m := 1) (ε := 1) 1)).trans
      (by simp [kWeight, ladderCatUqEquiv, fundSpinVecCat, fundSpinVec]; rfl)

private theorem fundSpinVecCat_kInv (q : ℂ) [Fact (q ≠ 0)] (b : Bool) :
    UqSl2.kInv q • fundSpinVecCat q b = kInvWeight q b • fundSpinVecCat q b := by
  cases b
  · exact (ladderCat_action_smul q (UqSl2.kInv q) _ _
      (UqSl2.LadderModule.kInv_smul_vec (q := q) (m := 1) (ε := 1) 0)).trans
      (by simp [kInvWeight, ladderCatUqEquiv, fundSpinVecCat, fundSpinVec]; rfl)
  · exact (ladderCat_action_smul q (UqSl2.kInv q) _ _
      (UqSl2.LadderModule.kInv_smul_vec (q := q) (m := 1) (ε := 1) 1)).trans
      (by simp [kInvWeight, ladderCatUqEquiv, fundSpinVecCat, fundSpinVec]; rfl)

private theorem fundSpinVecCat_e (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) (b : Bool) :
    UqSl2.e q • fundSpinVecCat q b = if b then fundSpinVecCat q false else 0 := by
  cases b
  · exact (UqSl2.LadderModule.e_smul_vec (q := q) (m := 1) (ε := 1) 0).trans (by simp; rfl)
  · exact (UqSl2.LadderModule.e_smul_vec (q := q) (m := 1) (ε := 1) 1).trans
      (by simp [quantumInteger_one hq, fundSpinVecCat, fundSpinVec])

private theorem fundSpinVecCat_f (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) (b : Bool) :
    UqSl2.f q • fundSpinVecCat q b = if b then 0 else fundSpinVecCat q true := by
  cases b
  · exact (UqSl2.LadderModule.f_smul_vec (q := q) (m := 1) (ε := 1) 0).trans
      (by simp [quantumInteger_one hq, fundSpinVecCat, fundSpinVec])
  · exact (UqSl2.LadderModule.f_smul_vec (q := q) (m := 1) (ε := 1) 1).trans (by simp; rfl)

private theorem fin_init_update_castSucc {n : ℕ} (s : Fin (n + 1) → Bool) (r : Fin n) (b : Bool) :
    Fin.init (Function.update s r.castSucc b) = Function.update (Fin.init s) r b := by
  ext i; by_cases hir : i = r
  · subst hir; simp [Fin.init]
  · simp [Fin.init, Function.update_of_ne hir,
      Function.update_of_ne (fun h ↦ hir (Fin.castSucc_injective _ h))]

private theorem fin_init_update_last {n : ℕ} (s : Fin (n + 1) → Bool) (b : Bool) :
    Fin.init (Function.update s (Fin.last n) b) = Fin.init s := by ext i; simp [Fin.init]

private theorem trivial_smul_spinBasisVec_zero (q : ℂ) [Fact (q ≠ 0)] (a : UqSl2 q)
    (s : Fin 0 → Bool) :
    a • spinBasisVec q 0 s = (Coalgebra.counit (R := ℂ) a) • spinBasisVec q 0 s :=
  (trivialEquiv ℂ (UqSl2 q)).injective <| by
    change trivialEquiv ℂ (UqSl2 q) (a • (trivialEquiv ℂ (UqSl2 q)).symm 1) =
      trivialEquiv ℂ (UqSl2 q) ((Coalgebra.counit (R := ℂ) a) • (trivialEquiv ℂ (UqSl2 q)).symm 1)
    rw [trivialEquiv_smul]; simp

/-- Action of `K` on a spin basis vector of `fundTensorPowerObj q n`. -/
theorem k_smul_spinBasisVec (q : ℂ) [Fact (q ≠ 0)] (n : ℕ) (s : Fin n → Bool) :
    UqSl2.k q • spinBasisVec q n s =
      (∏ l : Fin n, kWeight q (s l)) • spinBasisVec q n s := by
  induction n with
  | zero => rw [trivial_smul_spinBasisVec_zero]; simp
  | succ n ih =>
    have hstep : UqSl2.k q •
        catTmul (spinBasisVec q n (Fin.init s)) (fundSpinVecCat q (s (Fin.last n))) =
        (∏ l : Fin (n + 1), kWeight q (s l)) •
          catTmul (spinBasisVec q n (Fin.init s)) (fundSpinVecCat q (s (Fin.last n))) := by
      rw [catTmul_k, ih, fundSpinVecCat_k, smul_catTmul, catTmul_smul, smul_smul,
        Fin.prod_univ_castSucc]; rfl
    exact hstep

/-- Action of `K⁻¹` on a spin basis vector of `fundTensorPowerObj q n`:
`K⁻¹ • v_s = ((-1)^n * spinWeight (uqSl2Unit q) s) • v_s`. -/
theorem kInv_smul_spinBasisVec (q : ℂ) [Fact (q ≠ 0)] (n : ℕ) (s : Fin n → Bool) :
    UqSl2.kInv q • spinBasisVec q n s =
      ((-1 : ℂ) ^ n * spinWeight (uqSl2Unit q) s) • spinBasisVec q n s := by
  have hmul (m : ℕ) (t : Fin m → Bool) :
      UqSl2.kInv q • spinBasisVec q m t =
        (∏ l : Fin m, kInvWeight q (t l)) • spinBasisVec q m t := by
    induction m with
    | zero => rw [trivial_smul_spinBasisVec_zero]; simp
    | succ m ih =>
      have hstep : UqSl2.kInv q •
          catTmul (spinBasisVec q m (Fin.init t)) (fundSpinVecCat q (t (Fin.last m))) =
          (∏ l : Fin (m + 1), kInvWeight q (t l)) •
            catTmul (spinBasisVec q m (Fin.init t)) (fundSpinVecCat q (t (Fin.last m))) := by
        rw [catTmul_kInv, ih, fundSpinVecCat_kInv, smul_catTmul, catTmul_smul, smul_smul,
          Fin.prod_univ_castSucc]; rfl
      exact hstep
  rw [hmul, spinWeight_def]
  simp_rw [kInvWeight_eq_neg_markovWeight]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- Action of the raising generator `E` on a spin basis vector of `fundTensorPowerObj q n`. -/
theorem e_smul_spinBasisVec (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) (n : ℕ) (s : Fin n → Bool) :
    UqSl2.e q • spinBasisVec q n s =
      ∑ r : Fin n,
        if s r then
          (∏ l ∈ Finset.univ.filter (· < r), kWeight q (s l)) •
            spinBasisVec q n (Function.update s r false)
        else 0 := by
  induction n with
  | zero => rw [trivial_smul_spinBasisVec_zero]; simp
  | succ n ih =>
    have hstep : UqSl2.e q •
        catTmul (spinBasisVec q n (Fin.init s)) (fundSpinVecCat q (s (Fin.last n))) =
        ∑ r : Fin (n + 1), if s r then (∏ l ∈ Finset.univ.filter (· < r), kWeight q (s l)) •
            catTmul (spinBasisVec q n (Fin.init (Function.update s r false)))
              (fundSpinVecCat q (Function.update s r false (Fin.last n))) else 0 := by
      rw [catTmul_e, ih, k_smul_spinBasisVec, fundSpinVecCat_e q hq, sum_catTmul,
        Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hsr : s r.castSucc = true
        · have hsr' : Fin.init s r = true := hsr
          simp only [hsr', hsr, ↓reduceIte]
          have hfilt : Finset.univ.filter (fun l : Fin (n + 1) ↦ l < r.castSucc) =
              (Finset.univ.filter (fun l : Fin n ↦ l < r)).map Fin.castSuccEmb := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castSuccEmb_apply]
            exact ⟨fun hl ↦ ⟨⟨l.val, lt_trans hl r.isLt⟩, hl, Fin.ext rfl⟩,
              fun ⟨_, hl', h⟩ ↦ h ▸ hl'⟩
          rw [hfilt, Finset.prod_map, fin_init_update_castSucc,
            Function.update_of_ne (Fin.castSucc_lt_last r).ne', smul_catTmul]; rfl
        · have hsr' : Fin.init s r = false := Bool.eq_false_iff.mpr hsr
          have hsr0 : s r.castSucc = false := Bool.eq_false_iff.mpr hsr
          simp only [hsr', hsr0, Bool.false_eq_true, ↓reduceIte]; exact zero_catTmul _
      · split_ifs with hsl
        · have hfilt : Finset.univ.filter (fun l : Fin (n + 1) ↦ l < Fin.last n) =
              Finset.univ.map Fin.castSuccEmb := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castSuccEmb_apply]
            exact ⟨fun hl ↦ ⟨⟨l.val, hl⟩, Fin.ext rfl⟩, fun ⟨l', h⟩ ↦ h ▸ Fin.castSucc_lt_last l'⟩
          rw [hfilt, Finset.prod_map, fin_init_update_last, Function.update_self, smul_catTmul]; rfl
        · exact catTmul_zero _
    exact hstep

/-- Action of the lowering generator `F` on a spin basis vector of `fundTensorPowerObj q n`. -/
theorem f_smul_spinBasisVec (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) (n : ℕ) (s : Fin n → Bool) :
    UqSl2.f q • spinBasisVec q n s =
      ∑ r : Fin n, if s r then 0 else (∏ l ∈ Finset.univ.filter (r < ·), kInvWeight q (s l)) •
          spinBasisVec q n (Function.update s r true) := by
  induction n with
  | zero => rw [trivial_smul_spinBasisVec_zero]; simp
  | succ n ih =>
    have hstep : UqSl2.f q •
        catTmul (spinBasisVec q n (Fin.init s)) (fundSpinVecCat q (s (Fin.last n))) =
        ∑ r : Fin (n + 1), if s r then 0 else
            (∏ l ∈ Finset.univ.filter (r < ·), kInvWeight q (s l)) •
              catTmul (spinBasisVec q n (Fin.init (Function.update s r true)))
                (fundSpinVecCat q (Function.update s r true (Fin.last n))) := by
      rw [catTmul_f, ih, fundSpinVecCat_kInv, fundSpinVecCat_f q hq, sum_catTmul,
        Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hsr : s r.castSucc = true
        · have hsr' : Fin.init s r = true := hsr
          simp only [hsr', hsr, ↓reduceIte]; exact zero_catTmul _
        · have hsr' : Fin.init s r = false := Bool.eq_false_iff.mpr hsr
          have hsr0 : s r.castSucc = false := Bool.eq_false_iff.mpr hsr
          simp only [hsr', hsr0, Bool.false_eq_true, ↓reduceIte]
          have hfilt : Finset.univ.filter (fun l : Fin (n + 1) ↦ r.castSucc < l) =
              insert (Fin.last n)
                ((Finset.univ.filter (fun l : Fin n ↦ r < l)).map Fin.castSuccEmb) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_map, Fin.castSuccEmb_apply]
            refine ⟨fun hl ↦ Fin.lastCases (fun _ ↦ Or.inl rfl) (fun l' h ↦ Or.inr ⟨l', h,
              rfl⟩) l hl,
              fun h ↦ h.elim (fun h ↦ h ▸ Fin.castSucc_lt_last r) fun ⟨_, hl', h⟩ ↦ h ▸ hl'⟩
          have hnotmem : Fin.last n ∉
              (Finset.univ.filter (fun l : Fin n ↦ r < l)).map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.castSuccEmb_apply, not_exists, not_and]
            exact fun l' _ h ↦ (Fin.castSucc_lt_last l').ne h
          rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_map, fin_init_update_castSucc,
            Function.update_of_ne (Fin.castSucc_lt_last r).ne', catTmul_smul, smul_catTmul,
            smul_smul]; rfl
      · split_ifs with hsl
        · exact catTmul_zero _
        · have hfilt : Finset.univ.filter (fun l : Fin (n + 1) ↦ Fin.last n < l) = ∅ := by
            ext l; simp [not_lt.mpr (Fin.le_last l)]
          rw [hfilt, fin_init_update_last, Function.update_self]; simp
    exact hstep

/-- The `ℂ`-linear endomorphism of `fundTensorPowerObj q n` corresponding to a matrix `A` in the
spin basis `spinBasis q n`. -/
def spinMatrixEnd (q : ℂ) [Fact (q ≠ 0)] (n : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Module.End ℂ (fundTensorPowerObj q n) :=
  Matrix.toLin (spinBasis q n) (spinBasis q n) A

/-- Action of `spinMatrixEnd q n A` on a spin basis vector `spinBasisVec q n t`. -/
theorem spinMatrixEnd_spinBasisVec (q : ℂ) [Fact (q ≠ 0)] (n : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : Fin n → Bool) :
    spinMatrixEnd q n A (spinBasisVec q n t) =
      ∑ s : Fin n → Bool, A s t • spinBasisVec q n s := by
  rw [← spinBasis_apply q n t, spinMatrixEnd, Matrix.toLin_self]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [spinBasis_apply]

/-- Helper singlet vector `u_t = v_{t[p:=0, m:=1]} - q • v_{t[p:=1, m:=0]}`. -/
private def cupVectorAt (q : ℂ) [Fact (q ≠ 0)] {n : ℕ} (p m : Fin n) (t : Fin n → Bool) :
    fundTensorPowerObj q n :=
  spinBasisVec q n (Function.update (Function.update t p false) m true) -
    q • spinBasisVec q n (Function.update (Function.update t p true) m false)

private theorem update_pair_agree {n : ℕ} {p m : Fin n} (t : Fin n → Bool) (a b : Bool) :
    ∀ l ∉ ({p, m} : Finset (Fin n)), Function.update (Function.update t p a) m b l = t l := by
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  simp [Function.update_of_ne hl.2, Function.update_of_ne hl.1]

private theorem spinMatrixEnd_spinGenerator_eq_cupVectorAt (q : ℂ) [Fact (q ≠ 0)] {n : ℕ}
    {p m : Fin n} (hpm : p ≠ m) (t : Fin n → Bool) :
    spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) (spinBasisVec q n t) =
      spinCap (uqSl2Unit q) (t p) (t m) • cupVectorAt q p m t := by
  rw [spinMatrixEnd_spinBasisVec]
  let t01 := Function.update (Function.update t p false) m true
  let t10 := Function.update (Function.update t p true) m false
  have hne : t01 ≠ t10 := fun h ↦ by have hm := congrFun h m; simp [t01, t10] at hm
  have hsupp (s : Fin n → Bool) (hs : s ∉ ({t01, t10} : Finset (Fin n → Bool))) :
      spinGenerator (uqSl2Unit q) p m s t • spinBasisVec q n s = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rw [spinGenerator_apply]; split_ifs with hagree
    · have heq (a b : Bool) (h1 : s p = a) (h2 : s m = b) :
          s = Function.update (Function.update t p a) m b := by
        funext l; by_cases hlm : l = m
        · subst hlm; simp [h2]
        by_cases hlp : l = p
        · subst hlp; simp [hpm, h1]
        simpa [Function.update_of_ne hlm, Function.update_of_ne hlp] using
          hagree l (by simp [hlp, hlm])
      cases h1 : s p <;> cases h2 : s m
      · simp
      · exact absurd (heq _ _ h1 h2) hs.1
      · exact absurd (heq _ _ h1 h2) hs.2
      · simp
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ {t01, t10}) (fun s _ hs ↦ hsupp s hs),
    Finset.sum_pair hne, spinGenerator_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd (update_pair_agree t false true) h),
    spinGenerator_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (update_pair_agree t true false) h)]
  simp only [t01, t10, Function.update_self, Function.update_of_ne hpm, spinCup_false_true,
    spinCup_true_false, val_uqSl2Unit, one_mul, cupVectorAt, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul, neg_mul, mul_comm q]

private theorem cupVectorAt_update_eq (q : ℂ) [Fact (q ≠ 0)] {n : ℕ} {p m : Fin n}
    (hpm : p ≠ m) (t : Fin n → Bool) (b : Bool) :
    cupVectorAt q p m (Function.update t p b) = cupVectorAt q p m t ∧
      cupVectorAt q p m (Function.update t m b) = cupVectorAt q p m t := by
  have h2 (a c : Bool) :
      Function.update (Function.update (Function.update t m b) p a) m c =
        Function.update (Function.update t p a) m c := by
    rw [Function.update_comm hpm.symm, Function.update_idem]
  exact ⟨by simp [cupVectorAt], by simp [cupVectorAt, h2]⟩

private theorem prod_weight_eq_of_pair {n : ℕ} {w : Bool → ℂ}
    (hw : ∀ {b c : Bool}, b ≠ c → w b * w c = 1) {p m : Fin n} (hpm : p ≠ m)
    {s t : Fin n → Bool} {S : Finset (Fin n)} (hS : (p ∉ S ∧ m ∉ S) ∨ (p ∈ S ∧ m ∈ S))
    (hagree : ∀ l ∉ ({p, m} : Finset (Fin n)), s l = t l) (hs : s p ≠ s m) (ht : t p ≠ t m) :
    ∏ l ∈ S, w (s l) = ∏ l ∈ S, w (t l) := by
  rcases hS with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · exact Finset.prod_congr rfl fun l hl ↦ congrArg w (hagree l (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hp (h ▸ hl), fun h ↦ hm (h ▸ hl)⟩))
  · have hsub : ({p, m} : Finset (Fin n)) ⊆ S := fun l hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption
    rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun l hl ↦ by
      rw [hagree l (Finset.mem_sdiff.mp hl).2]) ?_
    rw [Finset.prod_pair hpm, Finset.prod_pair hpm, hw hs, hw ht]

private theorem spinMatrixEnd_spinGenerator_comm_k (q : ℂ) [Fact (q ≠ 0)] {n : ℕ}
    {p m : Fin n} (hpm : p ≠ m) (v : fundTensorPowerObj q n) :
    spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) (UqSl2.k q • v) =
      UqSl2.k q • spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) v := by
  refine LinearMap.congr_fun (f := spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) ∘ₗ
      Algebra.lsmul ℂ ℂ (fundTensorPowerObj q n) (UqSl2.k q))
    (g := Algebra.lsmul ℂ ℂ (fundTensorPowerObj q n) (UqSl2.k q) ∘ₗ
      spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m)) ((spinBasis q n).ext fun t ↦ ?_) v
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, spinBasis_apply, k_smul_spinBasisVec,
    map_smul, spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm]
  by_cases ht : t p = t m
  · simp [ht]
  · have hpair (a b : Bool) (hab : a ≠ b) :
        ∏ l : Fin n, kWeight q (Function.update (Function.update t p a) m b l) =
          ∏ l : Fin n, kWeight q (t l) :=
      prod_weight_eq_of_pair (kWeight_mul_antiparallel q) hpm
        (Or.inr ⟨Finset.mem_univ p, Finset.mem_univ m⟩) (update_pair_agree t a b)
        (by simpa [Function.update_of_ne hpm] using hab) ht
    rw [cupVectorAt, smul_sub, smul_sub, smul_sub, smul_comm (UqSl2.k q) q,
      k_smul_spinBasisVec, k_smul_spinBasisVec, hpair false true (by decide),
      hpair true false (by decide)]; module

private theorem update_comm_pair {n : ℕ} {p m r : Fin n} (hrp : r ≠ p) (hrm : r ≠ m)
    (t : Fin n → Bool) (a b c : Bool) :
    Function.update (Function.update (Function.update t p a) m b) r c =
      Function.update (Function.update (Function.update t r c) p a) m b := by
  rw [Function.update_comm (Ne.symm hrm), Function.update_comm (Ne.symm hrp)]

private theorem update_pair_collapse {n : ℕ} {p m : Fin n} (hpm : p ≠ m) (t : Fin n → Bool)
    (b : Bool) :
    Function.update (Function.update (Function.update t p b) m (!b)) m b =
      Function.update (Function.update (Function.update t p (!b)) m b) p b := by
  funext l; by_cases hlm : l = m
  · subst hlm; simp [Function.update_of_ne hpm.symm]
  by_cases hlp : l = p
  · subst hlp; simp [Function.update_of_ne hpm]
  simp [Function.update_of_ne hlm, Function.update_of_ne hlp]

private theorem spinMatrixEnd_spinGenerator_comm_e (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0)
    {n : ℕ} {p m : Fin n} (hadj : (p : ℕ) + 1 = (m : ℕ)) (v : fundTensorPowerObj q n) :
    spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) (UqSl2.e q • v) =
      UqSl2.e q • spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) v := by
  have hpm : p ≠ m := fun h ↦ by subst h; omega
  have hlt_m : Finset.univ.filter (fun l : Fin n ↦ l < m) =
      insert p (Finset.univ.filter (fun l : Fin n ↦ l < p)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]; omega
  have hp_not_lt : p ∉ Finset.univ.filter (fun l : Fin n ↦ l < p) := by simp
  have hS_lt {r : Fin n} (hrp : r ≠ p) (hrm : r ≠ m) :
      (p ∉ Finset.univ.filter (· < r) ∧ m ∉ Finset.univ.filter (· < r)) ∨
        (p ∈ Finset.univ.filter (· < r) ∧ m ∈ Finset.univ.filter (· < r)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have h1 : (r : ℕ) ≠ (p : ℕ) := fun h ↦ hrp (Fin.ext h)
    have h2 : (r : ℕ) ≠ (m : ℕ) := fun h ↦ hrm (Fin.ext h); omega
  refine LinearMap.congr_fun (f := spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) ∘ₗ
      Algebra.lsmul ℂ ℂ (fundTensorPowerObj q n) (UqSl2.e q))
    (g := Algebra.lsmul ℂ ℂ (fundTensorPowerObj q n) (UqSl2.e q) ∘ₗ
      spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m)) ((spinBasis q n).ext fun t ↦ ?_) v
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, spinBasis_apply]
  rw [e_smul_spinBasisVec q hq, map_sum, ← Finset.sum_add_sum_compl ({p, m} : Finset (Fin n))]
  have hlhs_pm : ∑ r ∈ ({p, m} : Finset (Fin n)),
      spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m)
        (if t r then (∏ l ∈ Finset.univ.filter (· < r), kWeight q (t l)) •
            spinBasisVec q n (Function.update t r false) else 0) = 0 := by
    rw [Finset.sum_pair hpm]; cases htp : t p <;> cases htm : t m
    · simp
    · simp [spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm, Function.update_of_ne hpm, htp]
    · simp [spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm, Function.update_of_ne hpm.symm, htm]
    · simp only [↓reduceIte, map_smul, spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm,
        Function.update_self, Function.update_of_ne hpm, Function.update_of_ne hpm.symm,
        htp, htm, spinCap_false_true, spinCap_true_false, val_inv_uqSl2Unit,
        (cupVectorAt_update_eq q hpm t false).1, (cupVectorAt_update_eq q hpm t false).2,
        hlt_m, Finset.prod_insert hp_not_lt, smul_smul, ← add_smul]
      rw [show kWeight q true = q⁻¹ from rfl,
        show (∏ l ∈ Finset.univ.filter (· < p), kWeight q (t l)) * (-q⁻¹) +
          q⁻¹ * (∏ l ∈ Finset.univ.filter (· < p), kWeight q (t l)) * 1 = 0 by ring, zero_smul]
  rw [hlhs_pm, zero_add, spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm, smul_comm]
  set t01 := Function.update (Function.update t p false) m true
  set t10 := Function.update (Function.update t p true) m false
  have ha01 : ∀ l ∉ ({p, m} : Finset (Fin n)), t01 l = t l := update_pair_agree t false true
  have ha10 : ∀ l ∉ ({p, m} : Finset (Fin n)), t10 l = t l := update_pair_agree t true false
  have he_cup : UqSl2.e q • cupVectorAt q p m t =
      ∑ r ∈ ({p, m} : Finset (Fin n))ᶜ,
        if t r then (∏ l ∈ Finset.univ.filter (· < r), kWeight q (t01 l)) •
            cupVectorAt q p m (Function.update t r false) else 0 := by
    change UqSl2.e q • (spinBasisVec q n t01 - q • spinBasisVec q n t10) = _
    rw [smul_sub, smul_comm (UqSl2.e q) q, e_smul_spinBasisVec q hq, e_smul_spinBasisVec q hq,
      ← Finset.sum_add_sum_compl ({p, m} : Finset (Fin n)),
      ← Finset.sum_add_sum_compl ({p, m} : Finset (Fin n))]
    have hpm_cancel :
        (∑ r ∈ ({p, m} : Finset (Fin n)),
          if t01 r then (∏ l ∈ Finset.univ.filter (· < r), kWeight q (t01 l)) •
            spinBasisVec q n (Function.update t01 r false) else 0) -
        q • (∑ r ∈ ({p, m} : Finset (Fin n)),
          if t10 r then (∏ l ∈ Finset.univ.filter (· < r), kWeight q (t10 l)) •
            spinBasisVec q n (Function.update t10 r false) else 0) = 0 := by
      rw [Finset.sum_pair hpm, Finset.sum_pair hpm]
      simp only [t01, t10, Function.update_self, Function.update_of_ne hpm, Bool.false_eq_true,
        ↓reduceIte, zero_add, add_zero, hlt_m, Finset.prod_insert hp_not_lt, smul_smul,
        show Function.update (Function.update (Function.update t p false) m true) m false =
          Function.update (Function.update (Function.update t p true) m false) p false from
          update_pair_collapse hpm t false]
      have hpeq : ∏ l ∈ Finset.univ.filter (· < p), kWeight q (t01 l) =
          ∏ l ∈ Finset.univ.filter (· < p), kWeight q (t10 l) :=
        prod_weight_eq_of_pair (kWeight_mul_antiparallel q) hpm
          (Or.inl ⟨hp_not_lt, (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega)⟩)
          (fun l hl ↦ (ha01 l hl).trans (ha10 l hl).symm)
          (by simp [t01, Function.update_of_ne hpm]) (by simp [t10, Function.update_of_ne hpm])
      dsimp only [t01, t10] at hpeq
      rw [show kWeight q false = q from rfl, hpeq, sub_self]
    rw [smul_add, add_sub_add_comm, hpm_cancel, zero_add, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrnot := Finset.mem_compl.mp hr
    rw [ha01 r hrnot, ha10 r hrnot]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
    split_ifs with htr
    · have hprod_eq := prod_weight_eq_of_pair (kWeight_mul_antiparallel q) hpm
        (hS_lt hrnot.1 hrnot.2) (fun l hl ↦ (ha10 l hl).trans (ha01 l hl).symm)
        (by simp [t10, Function.update_of_ne hpm]) (by simp [t01, Function.update_of_ne hpm])
      rw [hprod_eq, update_comm_pair hrnot.1 hrnot.2, update_comm_pair hrnot.1 hrnot.2,
        smul_comm q, ← smul_sub]; rfl
    · simp
  rw [he_cup, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrnot := Finset.mem_compl.mp hr
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
  split_ifs with htr
  · rw [map_smul, spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm,
      Function.update_of_ne (Ne.symm hrnot.1), Function.update_of_ne (Ne.symm hrnot.2),
      smul_smul, smul_smul]
    by_cases htpm : t p = t m
    · simp [htpm]
    · congr 1; rw [mul_comm]; congr 1
      exact (prod_weight_eq_of_pair (kWeight_mul_antiparallel q) hpm (hS_lt hrnot.1 hrnot.2)
        ha01 (by simp [t01, Function.update_of_ne hpm]) htpm).symm
  · simp

private theorem spinMatrixEnd_spinGenerator_comm_f (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0)
    {n : ℕ} {p m : Fin n} (hadj : (p : ℕ) + 1 = (m : ℕ)) (v : fundTensorPowerObj q n) :
    spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) (UqSl2.f q • v) =
      UqSl2.f q • spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) v := by
  have hpm : p ≠ m := fun h ↦ by subst h; omega
  have hgt_p : Finset.univ.filter (fun l : Fin n ↦ p < l) =
      insert m (Finset.univ.filter (fun l : Fin n ↦ m < l)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]; omega
  have hm_not_gt : m ∉ Finset.univ.filter (fun l : Fin n ↦ m < l) := by simp
  have hS_gt {r : Fin n} (hrp : r ≠ p) (hrm : r ≠ m) :
      (p ∉ Finset.univ.filter (r < ·) ∧ m ∉ Finset.univ.filter (r < ·)) ∨
        (p ∈ Finset.univ.filter (r < ·) ∧ m ∈ Finset.univ.filter (r < ·)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have h1 : (r : ℕ) ≠ (p : ℕ) := fun h ↦ hrp (Fin.ext h)
    have h2 : (r : ℕ) ≠ (m : ℕ) := fun h ↦ hrm (Fin.ext h); omega
  refine LinearMap.congr_fun (f := spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m) ∘ₗ
      Algebra.lsmul ℂ ℂ (fundTensorPowerObj q n) (UqSl2.f q))
    (g := Algebra.lsmul ℂ ℂ (fundTensorPowerObj q n) (UqSl2.f q) ∘ₗ
      spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m)) ((spinBasis q n).ext fun t ↦ ?_) v
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, spinBasis_apply]
  rw [f_smul_spinBasisVec q hq, map_sum, ← Finset.sum_add_sum_compl ({p, m} : Finset (Fin n))]
  have hlhs_pm : ∑ r ∈ ({p, m} : Finset (Fin n)),
      spinMatrixEnd q n (spinGenerator (uqSl2Unit q) p m)
        (if t r then 0 else (∏ l ∈ Finset.univ.filter (r < ·), kInvWeight q (t l)) •
            spinBasisVec q n (Function.update t r true)) = 0 := by
    rw [Finset.sum_pair hpm]; cases htp : t p <;> cases htm : t m
    · simp only [Bool.false_eq_true, ↓reduceIte, map_smul,
        spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm, Function.update_self,
        Function.update_of_ne hpm, Function.update_of_ne hpm.symm, htp, htm,
        spinCap_true_false, spinCap_false_true, val_inv_uqSl2Unit,
        (cupVectorAt_update_eq q hpm t true).1, (cupVectorAt_update_eq q hpm t true).2,
        hgt_p, Finset.prod_insert hm_not_gt, smul_smul, ← add_smul]
      rw [show kInvWeight q false = q⁻¹ from rfl,
        show q⁻¹ * (∏ l ∈ Finset.univ.filter (m < ·), kInvWeight q (t l)) * 1 +
          (∏ l ∈ Finset.univ.filter (m < ·), kInvWeight q (t l)) * (-q⁻¹) = 0 by ring, zero_smul]
    · simp [spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm, Function.update_of_ne hpm.symm, htm]
    · simp [spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm, Function.update_of_ne hpm, htp]
    · simp
  rw [hlhs_pm, zero_add, spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm, smul_comm]
  set t01 := Function.update (Function.update t p false) m true
  set t10 := Function.update (Function.update t p true) m false
  have ha01 : ∀ l ∉ ({p, m} : Finset (Fin n)), t01 l = t l := update_pair_agree t false true
  have ha10 : ∀ l ∉ ({p, m} : Finset (Fin n)), t10 l = t l := update_pair_agree t true false
  have hf_cup : UqSl2.f q • cupVectorAt q p m t =
      ∑ r ∈ ({p, m} : Finset (Fin n))ᶜ,
        if t r then 0 else (∏ l ∈ Finset.univ.filter (r < ·), kInvWeight q (t01 l)) •
            cupVectorAt q p m (Function.update t r true) := by
    change UqSl2.f q • (spinBasisVec q n t01 - q • spinBasisVec q n t10) = _
    rw [smul_sub, smul_comm (UqSl2.f q) q, f_smul_spinBasisVec q hq, f_smul_spinBasisVec q hq,
      ← Finset.sum_add_sum_compl ({p, m} : Finset (Fin n)),
      ← Finset.sum_add_sum_compl ({p, m} : Finset (Fin n))]
    have hpm_cancel :
        (∑ r ∈ ({p, m} : Finset (Fin n)),
          if t01 r then 0 else (∏ l ∈ Finset.univ.filter (r < ·), kInvWeight q (t01 l)) •
            spinBasisVec q n (Function.update t01 r true)) -
        q • (∑ r ∈ ({p, m} : Finset (Fin n)),
          if t10 r then 0 else (∏ l ∈ Finset.univ.filter (r < ·), kInvWeight q (t10 l)) •
            spinBasisVec q n (Function.update t10 r true)) = 0 := by
      rw [Finset.sum_pair hpm, Finset.sum_pair hpm]
      simp only [t01, t10, Function.update_self, Function.update_of_ne hpm, Bool.false_eq_true,
        ↓reduceIte, zero_add, add_zero, hgt_p, Finset.prod_insert hm_not_gt, smul_smul,
        show Function.update (Function.update (Function.update t p false) m true) p true =
          Function.update (Function.update (Function.update t p true) m false) m true from
          (update_pair_collapse hpm t true).symm]
      have hmeq : ∏ l ∈ Finset.univ.filter (m < ·), kInvWeight q (t01 l) =
          ∏ l ∈ Finset.univ.filter (m < ·), kInvWeight q (t10 l) :=
        prod_weight_eq_of_pair (kInvWeight_mul_antiparallel q) hpm
          (Or.inl ⟨(by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega),
            hm_not_gt⟩)
          (fun l hl ↦ (ha01 l hl).trans (ha10 l hl).symm)
          (by simp [t01, Function.update_of_ne hpm]) (by simp [t10, Function.update_of_ne hpm])
      dsimp only [t01, t10] at hmeq
      rw [show kInvWeight q true = q from rfl, hmeq, sub_self]
    rw [smul_add, add_sub_add_comm, hpm_cancel, zero_add, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrnot := Finset.mem_compl.mp hr
    rw [ha01 r hrnot, ha10 r hrnot]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
    split_ifs with htr
    · simp
    · have hprod_eq := prod_weight_eq_of_pair (kInvWeight_mul_antiparallel q) hpm
        (hS_gt hrnot.1 hrnot.2) (fun l hl ↦ (ha10 l hl).trans (ha01 l hl).symm)
        (by simp [t10, Function.update_of_ne hpm]) (by simp [t01, Function.update_of_ne hpm])
      rw [hprod_eq, update_comm_pair hrnot.1 hrnot.2, update_comm_pair hrnot.1 hrnot.2,
        smul_comm q, ← smul_sub]; rfl
  rw [hf_cup, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrnot := Finset.mem_compl.mp hr
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
  split_ifs with htr
  · simp
  · rw [map_smul, spinMatrixEnd_spinGenerator_eq_cupVectorAt q hpm,
      Function.update_of_ne (Ne.symm hrnot.1), Function.update_of_ne (Ne.symm hrnot.2),
      smul_smul, smul_smul]
    by_cases htpm : t p = t m
    · simp [htpm]
    · congr 1; rw [mul_comm]; congr 1
      exact (prod_weight_eq_of_pair (kInvWeight_mul_antiparallel q) hpm (hS_gt hrnot.1 hrnot.2)
        ha01 (by simp [t01, Function.update_of_ne hpm]) htpm).symm

private def uqSl2FundGenerator (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    (i : Fin (n - 1)) : Module.End (UqSl2 q) (fundTensorPowerObj q n) where
  __ := spinMatrixEnd q n (spinGenerator (uqSl2Unit q) ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
  map_smul' a v := LinearMap.map_smul_of_commute_uqSl2
    (spinMatrixEnd q n (spinGenerator (uqSl2Unit q) ⟨i, by omega⟩ ⟨i + 1, by omega⟩))
    (spinMatrixEnd_spinGenerator_comm_e q hq rfl)
    (spinMatrixEnd_spinGenerator_comm_f q hq rfl)
    (spinMatrixEnd_spinGenerator_comm_k q (fun h ↦ by
      have : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h; omega)) a v

private theorem uqSl2FundGenerator_restrictScalars (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0)
    (n : ℕ) (i : Fin (n - 1)) : (uqSl2FundGenerator q hq n i).restrictScalars ℂ =
      spinMatrixEnd q n (spinGenerator (uqSl2Unit q) ⟨i, by omega⟩ ⟨i + 1, by omega⟩) := rfl

private theorem spinMatrixEnd_mul (q : ℂ) [Fact (q ≠ 0)] (n : ℕ)
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    spinMatrixEnd q n A * spinMatrixEnd q n B = spinMatrixEnd q n (A * B) := by
  rw [spinMatrixEnd, spinMatrixEnd, spinMatrixEnd,
    Matrix.toLin_mul (spinBasis q n) (spinBasis q n) (spinBasis q n) A B]; rfl

private theorem spinMatrixEnd_smul (q : ℂ) [Fact (q ≠ 0)] (n : ℕ) (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    c • spinMatrixEnd q n A = spinMatrixEnd q n (c • A) := by
  rw [spinMatrixEnd, spinMatrixEnd, map_smul]

private theorem restrictScalars_end_mul {k H M : Type*} [CommSemiring k] [Semiring H]
    [Algebra k H] [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
    (f g : Module.End H M) :
    (f * g).restrictScalars k = f.restrictScalars k * g.restrictScalars k := rfl

private theorem restrictScalars_end_smul {k H M : Type*} [CommSemiring k] [Semiring H]
    [Algebra k H] [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
    (c : k) (f : Module.End H M) :
    (c • f).restrictScalars k = c • f.restrictScalars k := rfl

/-- **Quantum Schur–Weyl homomorphism `TL_n(-(q + q⁻¹)) →ₐ[ℂ] End_{U_q(sl₂)}(V^{⊗ n})`.**
Maps each Temperley–Lieb generator `e δ i` to the `U_q(sl₂)`-equivariant cup-cap operator on
strands `i, i + 1` of the `n`-fold tensor power `fundTensorPowerObj q n` of the fundamental
two-dimensional representation `L_1^+`. -/
@[nolint defsWithUnderscore]
def quantumSl2_fundamental_temperleyLieb_hom (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) {δ : ℂ}
    (hδ : δ = -(q + q⁻¹)) (n : ℕ) :
    TemperleyLieb ℂ δ n →ₐ[ℂ] Module.End (UqSl2 q) (fundTensorPowerObj q n) :=
  let hδ' : δ = -((uqSl2Unit q : ℂ) + (((uqSl2Unit q)⁻¹ : ℂˣ) : ℂ)) := by
    simpa [uqSl2Unit] using hδ
  TemperleyLieb.lift (uqSl2FundGenerator q hq n)
    (fun i ↦ LinearMap.restrictScalars_injective ℂ <| by
      rw [restrictScalars_end_mul, restrictScalars_end_smul, uqSl2FundGenerator_restrictScalars,
        spinMatrixEnd_mul, spinGenerator_mul_self, ← hδ', spinMatrixEnd_smul])
    (fun {i j} h ↦ LinearMap.restrictScalars_injective ℂ <| by
      rw [restrictScalars_end_mul, restrictScalars_end_mul, uqSl2FundGenerator_restrictScalars,
        uqSl2FundGenerator_restrictScalars, spinMatrixEnd_mul, spinMatrixEnd_mul]
      congr 1; obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j; simp only at h ⊢
      rcases h with rfl | rfl
      · exact spinGenerator_zigzag_left (uqSl2Unit q)
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      · exact spinGenerator_zigzag_right (uqSl2Unit q)
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega))
    (fun {i j} h ↦ LinearMap.restrictScalars_injective ℂ <| by
      rw [restrictScalars_end_mul, restrictScalars_end_mul, uqSl2FundGenerator_restrictScalars,
        uqSl2FundGenerator_restrictScalars, spinMatrixEnd_mul, spinMatrixEnd_mul]
      congr 1; obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j; simp only at h ⊢
      exact spinGenerator_mul_spinGenerator_comm (uqSl2Unit q)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega))

/-- Underlying `ℂ`-linear map of `quantumSl2_fundamental_temperleyLieb_hom q hq hδ n x` is the
spin representation `spinRep (uqSl2Unit q) hδ' x` in the spin basis `spinBasis q n`. -/
theorem quantumSl2_fundamental_temperleyLieb_hom_restrictScalars (q : ℂ) [Fact (q ≠ 0)]
    (hq : q - q⁻¹ ≠ 0) {δ : ℂ} (hδ : δ = -(q + q⁻¹)) (n : ℕ) (x : TemperleyLieb ℂ δ n) :
    (quantumSl2_fundamental_temperleyLieb_hom q hq hδ n x).restrictScalars ℂ =
      spinMatrixEnd q n (spinRep (uqSl2Unit q) (by simpa [uqSl2Unit] using hδ) x) :=
  AlgHom.congr_fun (TemperleyLieb.hom_ext (F :=
    { toFun := fun y ↦ (quantumSl2_fundamental_temperleyLieb_hom q hq hδ n y).restrictScalars ℂ
      map_one' := by rw [map_one]; rfl
      map_mul' := fun _ _ ↦ by rw [map_mul]; rfl
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun _ _ ↦ by rw [map_add]; rfl
      commutes' := fun _ ↦ by rw [AlgHom.commutes]; ext; simp })
    (G := (Matrix.toLinAlgEquiv (spinBasis q n)).toAlgHom.comp
      (spinRep (uqSl2Unit q) (by simpa [uqSl2Unit] using hδ))) fun i ↦ by
    change (quantumSl2_fundamental_temperleyLieb_hom q hq hδ n (e δ i)).restrictScalars ℂ =
      spinMatrixEnd q n (spinRep (uqSl2Unit q) (by simpa [uqSl2Unit] using hδ) (e δ i))
    rw [quantumSl2_fundamental_temperleyLieb_hom, TemperleyLieb.lift_e, spinRep_e]
    exact uqSl2FundGenerator_restrictScalars q hq n i) x

/-- Action of `quantumSl2_fundamental_temperleyLieb_hom q hq hδ n (e δ i)` in the spin basis. -/
@[simp]
theorem quantumSl2_fundamental_temperleyLieb_hom_e (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0)
    {δ : ℂ} (hδ : δ = -(q + q⁻¹)) (n : ℕ) (i : Fin (n - 1)) :
    (quantumSl2_fundamental_temperleyLieb_hom q hq hδ n (e δ i)).restrictScalars ℂ =
      spinMatrixEnd q n (spinGenerator (uqSl2Unit q) ⟨i, by omega⟩ ⟨i + 1, by omega⟩) := by
  rw [quantumSl2_fundamental_temperleyLieb_hom_restrictScalars, spinRep_e]

section TensorCongrCat
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {X Y : FiniteHopfModuleCat k H}
  {M' N' : Type*} [AddCommGroup M'] [Module k M'] [Module H M'] [IsScalarTower k H M']
  [AddCommGroup N'] [Module k N'] [Module H N'] [IsScalarTower k H N']
private def tensorCongrCat (e₁ : X ≃ₗ[H] M') (e₂ : Y ≃ₗ[H] N') :
    (X ⊗ Y : FiniteHopfModuleCat k H) ≃ₗ[H] Tensor k H M' N' := tensorCongr k H e₁ e₂

private theorem tensorCongrCat_catTmul (e₁ : X ≃ₗ[H] M') (e₂ : Y ≃ₗ[H] N') (x : X) (y : Y) :
    tensorCongrCat e₁ e₂ (catTmul x y) = tmul k H (e₁ x) (e₂ y) := tensorCongr_tmul k H e₁ e₂ x y
end TensorCongrCat

/-- Canonical `UqSl2 q`-linear equivalence identifying the two-strand tensor power
`fundTensorPowerObj q 2 = (1 ⊗ L_1^+) ⊗ L_1^+` with `T⁺[q, 1, 1] = L_1^+ ⊗ L_1^+`. -/
def fundTensorPowerTwoEquiv (q : ℂ) [Fact (q ≠ 0)] :
    fundTensorPowerObj q 2 ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (UqSl2.LadderModule q 1 1) (UqSl2.LadderModule q 1 1) :=
  let eV : fundMod q ≃ₗ[UqSl2 q] UqSl2.LadderModule q 1 1 := LinearEquiv.refl (UqSl2 q) _
  tensorCongrCat ((FiniteHopfModuleCat.isoToLinearEquiv (λ_ (fundMod q))).trans eV) eV

private theorem fundTensorPowerTwoEquiv_spinBasisVec (q : ℂ) [Fact (q ≠ 0)]
    (s : Fin 2 → Bool) :
    fundTensorPowerTwoEquiv q (spinBasisVec q 2 s) =
      tmul ℂ (UqSl2 q) (fundSpinVec q (s 0)) (fundSpinVec q (s 1)) := by
  let eV : fundMod q ≃ₗ[UqSl2 q] UqSl2.LadderModule q 1 1 := LinearEquiv.refl (UqSl2 q) _
  have hstep :
      tensorCongrCat ((FiniteHopfModuleCat.isoToLinearEquiv (λ_ (fundMod q))).trans eV) eV
        (catTmul (catTmul ((trivialEquivCat ℂ (UqSl2 q)).symm 1) (fundSpinVecCat q (s 0)))
          (fundSpinVecCat q (s 1))) =
      tmul ℂ (UqSl2 q) (fundSpinVec q (s 0)) (fundSpinVec q (s 1)) := by
    rw [tensorCongrCat_catTmul, LinearEquiv.trans_apply, leftUnitor_catTmul]; rfl
  exact hstep

/-- **Two-strand `U_q(sl₂)` check $R$-matrix identification.**
Conjugating `quantumSl2_fundamental_temperleyLieb_hom q hq.sub_inv_ne_zero hδ 2 (e δ 0)` by
`fundTensorPowerTwoEquiv` recovers `PaperLib.UqSl2.fundamentalCheckRMatrix hq hs - q • 1` on
`L_1^+ ⊗ L_1^+`. -/
theorem quantumSl2_fundamental_twoStrand_eq_checkRMatrix {q s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) {δ : ℂ} (hδ : δ = -(q + q⁻¹)) :
    (fundTensorPowerTwoEquiv q).toLinearMap ∘ₗ
        quantumSl2_fundamental_temperleyLieb_hom q hq.sub_inv_ne_zero hδ 2 (e δ 0) ∘ₗ
        (fundTensorPowerTwoEquiv q).symm.toLinearMap =
      PaperLib.UqSl2.fundamentalCheckRMatrix hq hs - q • (1 : Module.End (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (UqSl2.LadderModule q 1 1) (UqSl2.LadderModule q 1 1))) := by
  have hsne : s ≠ 0 := fun h0 ↦ (Fact.out : q ≠ 0) (by rw [← hs, h0]; ring)
  have hssinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hsne
  have hmap_smul (c : ℂ) (v : fundTensorPowerObj q 2) :
      fundTensorPowerTwoEquiv q (c • v) = c • fundTensorPowerTwoEquiv q v :=
    ((fundTensorPowerTwoEquiv q).toLinearMap.restrictScalars ℂ).map_smul c v
  have hcheck (b₀ b₁ : Bool) :
      (fundTensorPowerTwoEquiv q)
        (quantumSl2_fundamental_temperleyLieb_hom q hq.sub_inv_ne_zero hδ 2 (e δ 0)
          (spinBasisVec q 2 (fun i : Fin 2 ↦ if i = 0 then b₀ else b₁))) =
      (PaperLib.UqSl2.fundamentalCheckRMatrix hq hs - q • 1)
        (tmul ℂ (UqSl2 q) (fundSpinVec q b₀) (fundSpinVec q b₁)) := by
    let t : Fin 2 → Bool := fun i ↦ if i = 0 then b₀ else b₁
    have hact :
        quantumSl2_fundamental_temperleyLieb_hom q hq.sub_inv_ne_zero hδ 2 (e δ 0)
            (spinBasisVec q 2 t) =
          spinCap (uqSl2Unit q) b₀ b₁ • cupVectorAt q (0 : Fin 2) (1 : Fin 2) t := by
      change (quantumSl2_fundamental_temperleyLieb_hom q hq.sub_inv_ne_zero hδ 2 (e δ 0)
        ).restrictScalars ℂ (spinBasisVec q 2 t) = _
      rw [quantumSl2_fundamental_temperleyLieb_hom_e]
      exact spinMatrixEnd_spinGenerator_eq_cupVectorAt q (by decide : (0 : Fin 2) ≠ 1) t
    rw [hact, hmap_smul, cupVectorAt, map_sub, hmap_smul,
      fundTensorPowerTwoEquiv_spinBasisVec, fundTensorPowerTwoEquiv_spinBasisVec]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      PaperLib.UqSl2.fundamentalCheckRMatrix_apply]
    cases b₀ <;> cases b₁
    · simp only [fundSpinVec, Bool.false_eq_true, ↓reduceIte, spinCap_self, zero_smul,
        PaperLib.UqSl2.ladderBraiding_fundamental_tmul_zero_zero hq hs, smul_smul, ← sq, hs,
        sub_self]
    · simp only [fundSpinVec, Bool.false_eq_true, ↓reduceIte, spinCap_false_true,
        val_inv_uqSl2Unit, PaperLib.UqSl2.ladderBraiding_fundamental_tmul_zero_one hq hs,
        smul_add, smul_smul, mul_sub, ← mul_assoc, hssinv, one_mul, smul_sub]
      rw [show -(q⁻¹ : ℂ) * q = -1 by rw [neg_mul, inv_mul_cancel₀ (Fact.out : q ≠ 0)]]; module
    · simp only [fundSpinVec, Bool.false_eq_true, ↓reduceIte, spinCap_true_false, one_smul,
        PaperLib.UqSl2.ladderBraiding_fundamental_tmul_one_zero hq hs, smul_smul, hssinv]
    · simp only [fundSpinVec, Bool.false_eq_true, ↓reduceIte, spinCap_self, zero_smul,
        PaperLib.UqSl2.ladderBraiding_fundamental_tmul_one_one hq hs, smul_smul, ← sq, hs,
        sub_self]
  apply LinearMap.restrictScalars_injective ℂ
  refine ((spinBasis q 2).map ((fundTensorPowerTwoEquiv q).restrictScalars ℂ)).ext fun s ↦ ?_
  have hpre : (fundTensorPowerTwoEquiv q).symm
      (tmul ℂ (UqSl2 q) (fundSpinVec q (s 0)) (fundSpinVec q (s 1))) =
      spinBasisVec q 2 (fun i : Fin 2 ↦ if i = 0 then s 0 else s 1) :=
    (fundTensorPowerTwoEquiv q).injective <| by
      rw [LinearEquiv.apply_symm_apply, fundTensorPowerTwoEquiv_spinBasisVec]; rfl
  change (fundTensorPowerTwoEquiv q)
      (quantumSl2_fundamental_temperleyLieb_hom q hq.sub_inv_ne_zero hδ 2 (e δ 0)
        ((fundTensorPowerTwoEquiv q).symm (fundTensorPowerTwoEquiv q (spinBasis q 2 s)))) =
    (PaperLib.UqSl2.fundamentalCheckRMatrix hq hs - q • 1)
      (fundTensorPowerTwoEquiv q (spinBasis q 2 s))
  rw [spinBasis_apply, fundTensorPowerTwoEquiv_spinBasisVec, hpre]
  exact hcheck (s 0) (s 1)

/-- **Two-strand Kauffman crossing equals the `U_q(sl₂)` universal $R$-matrix braiding.**
With `s² = q` and `δ = -(s² + s⁻²)`, conjugating the image of the Kauffman braid generator `σ₀`
under `quantumSl2_fundamental_temperleyLieb_hom` by `fundTensorPowerTwoEquiv` yields
`(PaperLib.UqSl2.ladderBraiding hq hs 1 1).toLinearMap` identically. -/
theorem quantumSl2_fundamental_twoStrand_kauffman_eq_ladderBraiding {q s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) {δ : ℂ} (hδ : δ = -(q + q⁻¹)) :
    have hsne : s ≠ 0 := fun h0 ↦ (Fact.out : q ≠ 0) (by rw [← hs, h0]; ring)
    let a : ℂˣ := Units.mk0 s hsne
    have hδa : δ = -((a : ℂ) ^ 2 + ((a⁻¹ : ℂˣ) : ℂ) ^ 2) := by simp [a, hs, hδ, inv_pow]
    (fundTensorPowerTwoEquiv q).toLinearMap ∘ₗ
        quantumSl2_fundamental_temperleyLieb_hom q hq.sub_inv_ne_zero hδ 2
          (kauffmanBracket_temperleyLieb_rep a hδa 2 (BraidGroup.sigma 0) :
            TemperleyLieb ℂ δ 2) ∘ₗ
        (fundTensorPowerTwoEquiv q).symm.toLinearMap =
      (PaperLib.UqSl2.ladderBraiding hq hs 1 1).toLinearMap := by
  intro hsne a hδa
  rw [kauffmanBracket_temperleyLieb_rep_sigma, val_kauffmanCrossingUnit, crossing_def,
    map_add, map_smul, map_smul, map_one]
  have hconj_e := quantumSl2_fundamental_twoStrand_eq_checkRMatrix hq hs hδ
  have hconj_1 :
      (fundTensorPowerTwoEquiv q).toLinearMap ∘ₗ
          (1 : Module.End (UqSl2 q) (fundTensorPowerObj q 2)) ∘ₗ
          (fundTensorPowerTwoEquiv q).symm.toLinearMap = 1 := by ext v; simp
  simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    hconj_1, hconj_e]
  ext v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    PaperLib.UqSl2.fundamentalCheckRMatrix_apply, LinearEquiv.coe_toLinearMap, a, Units.val_mk0,
    Units.val_inv_eq_inv_val]
  have hsq : s⁻¹ * q = s := by rw [← hs, sq, ← mul_assoc, inv_mul_cancel₀ hsne, one_mul]
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hsne, one_smul, hsq]
  abel

end UqSl2FundamentalRep

/-! ### Section 4: Ribbon and Quantum-Trace Compatibility with the Temperley–Lieb Markov Trace -/

section RibbonTraceCompatibility

/-- Wrap an `H`-linear endomorphism of `M : FiniteHopfModuleCat k H` as a categorical morphism
`M ⟶ M` in `FiniteHopfModuleCat k H`. -/
def finiteHopfEndHom {k H : Type*} [Field k] [Ring H] [Algebra k H]
    {M : FiniteHopfModuleCat k H} (f : Module.End H M) : M ⟶ M :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

/-- The underlying `H`-linear map of `finiteHopfEndHom f` is `f`. -/
@[simp]
theorem finiteHopfEndHom_hom_hom {k H : Type*} [Field k] [Ring H] [Algebra k H]
    {M : FiniteHopfModuleCat k H} (f : Module.End H M) :
    (finiteHopfEndHom f).hom.hom = f := by rfl

private theorem toMatrix_lsmul_diag {k H M ι : Type*} [Field k] [Ring H] [Algebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k M) (a : H) (c : k) (w : ι → k)
    (hact : ∀ s : ι, a • b s = (c * w s) • b s) :
    LinearMap.toMatrix b b (Algebra.lsmul k k M a) = c • Matrix.diagonal w := by
  ext s t; simp only [LinearMap.toMatrix_apply, Algebra.lsmul_coe, hact t, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst, Ne.symm hst]

private theorem trace_kInv_hom (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) {δ : ℂ}
    (hδ : δ = -(q + q⁻¹)) (n : ℕ) (x : TemperleyLieb ℂ δ n) :
    LinearMap.trace ℂ (fundTensorPowerObj q n)
        (Algebra.lsmul ℂ ℂ (fundTensorPowerObj q n) (UqSl2.kInv q) ∘ₗ
          (quantumSl2_fundamental_temperleyLieb_hom q hq hδ n x).restrictScalars ℂ) =
      (-1 : ℂ) ^ n * markovTrace (uqSl2Unit q) (by simpa [uqSl2Unit] using hδ) x := by
  rw [quantumSl2_fundamental_temperleyLieb_hom_restrictScalars q hq hδ n x,
    LinearMap.trace_eq_matrix_trace ℂ (spinBasis q n), markovTrace_apply,
    LinearMap.toMatrix_comp (spinBasis q n) (spinBasis q n) (spinBasis q n),
    toMatrix_lsmul_diag (spinBasis q n) (UqSl2.kInv q) ((-1 : ℂ) ^ n) (spinWeight (uqSl2Unit q))
      (fun s ↦ by simpa only [spinBasis_apply] using kInv_smul_spinBasisVec q n s),
    spinMatrixEnd, LinearMap.toMatrix_toLin, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Spherical quantum trace on `V^{⊗ n}` matches the Temperley–Lieb Markov trace.**
For any `q : ℂ` with `q ≠ 0`, `q - q⁻¹ ≠ 0`, `δ = -(q + q⁻¹)`, and `x : TemperleyLieb ℂ δ n`,
the spherical categorical trace of `quantumSl2_fundamental_temperleyLieb_hom q hq hδ n x` in
`FiniteHopfModuleCat ℂ (UqSl2 q)` equals `((-1)^n * markovTrace (uqSl2Unit q) hδ' x) • 𝟙 _`. -/
theorem ribbonTrace_markov_compatibility (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) {δ : ℂ}
    (hδ : δ = -(q + q⁻¹)) (n : ℕ) (x : TemperleyLieb ℂ δ n) :
    let _ := UqSl2.rigidCategory q; let _ := UqSl2.pivotalCategory q
    have _ := UqSl2.sphericalCategory q hq
    let hδ' : δ = -((uqSl2Unit q : ℂ) + (((uqSl2Unit q)⁻¹ : ℂˣ) : ℂ)) := by
      simpa [uqSl2Unit] using hδ
    trace (finiteHopfEndHom (quantumSl2_fundamental_temperleyLieb_hom q hq hδ n x)) =
      ((-1 : ℂ) ^ n * markovTrace (uqSl2Unit q) hδ' x) •
        𝟙 (𝟙_ (FiniteHopfModuleCat ℂ (UqSl2 q))) := by
  intro _ _ _ hδ'
  rw [trace_eq_rightTrace, UqSl2.rightTrace_eq_smul, finiteHopfEndHom_hom_hom, trace_kInv_hom]

/-- **Exact normalized trace match**: dividing the unnormalized quantum trace on `V^{⊗ n}` by
`qdim(V^{⊗ n}) = (-δ)^n` cancels the `(-1)^n` parity factor and recovers
`normalizedMarkovTrace` identically. -/
theorem ribbonTrace_markov_normalized_eq (q : ℂ) [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) {δ : ℂ}
    (hδ : δ = -(q + q⁻¹)) (n : ℕ) (x : TemperleyLieb ℂ δ n) :
    let hδ' : δ = -((uqSl2Unit q : ℂ) + (((uqSl2Unit q)⁻¹ : ℂˣ) : ℂ)) := by
      simpa [uqSl2Unit] using hδ
    let tr : ∀ m : ℕ, TemperleyLieb ℂ δ m →ₗ[ℂ] ℂ := fun _ ↦ markovTrace (uqSl2Unit q) hδ'
    (Ring.inverse (-δ) ^ n) *
        LinearMap.trace ℂ (fundTensorPowerObj q n)
          (Algebra.lsmul ℂ ℂ (fundTensorPowerObj q n) (UqSl2.kInv q) ∘ₗ
            (quantumSl2_fundamental_temperleyLieb_hom q hq hδ n x).restrictScalars ℂ) =
      normalizedMarkovTrace tr n x := by
  intro hδ' tr; rw [trace_kInv_hom q hq hδ n x, normalizedMarkovTrace_apply]
  simp only [Ring.inverse_eq_inv', inv_neg, tr]
  rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_comm ((-1 : ℂ) ^ n),
    mul_assoc ((δ⁻¹) ^ n), ← mul_pow]; simp

/-- **Jones–Wenzl quantum trace equals the irreducible quantum dimension `quantumDim (L_n^+)`.**
On `jonesWenzl δ n`, the `(-1)^n` factor from `kInv` cancels the sign parity
`[n + 1]_{-(q + q⁻¹)} = (-1)^n [n + 1]_{q + q⁻¹}`, giving the exact spherical dimension of the
simple `U_q(sl₂)`-module `L_n^+`. -/
theorem ribbonTrace_jonesWenzl_eq_quantumDim_ladderModule (q : ℂ) [Fact (q ≠ 0)]
    (hq : q - q⁻¹ ≠ 0) {δ : ℂ} (hδ : δ = -(q + q⁻¹)) (n : ℕ)
    (hunit : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt ℂ δ k)) :
    let _ := UqSl2.rigidCategory q; let _ := UqSl2.pivotalCategory q
    have _ := UqSl2.sphericalCategory q hq
    trace (finiteHopfEndHom
        (quantumSl2_fundamental_temperleyLieb_hom q hq hδ n (jonesWenzl δ n))) =
      quantumDim (FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) (UqSl2.LadderModule q n 1)) := by
  intro _ _ _
  let hδ' : δ = -((uqSl2Unit q : ℂ) + (((uqSl2Unit q)⁻¹ : ℂˣ) : ℂ)) := by simpa [uqSl2Unit] using hδ
  have h1 := ribbonTrace_markov_compatibility q hq hδ n (jonesWenzl δ n); dsimp only at h1
  rw [h1, markovTrace_jonesWenzl_eq_quantumDim (uqSl2Unit q) hδ' hunit,
    UqSl2.quantumDim_ladderModule hq n 1]
  congr 1; rw [hδ, qInt_neg_succ (q + q⁻¹) n, ← mul_assoc, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, Units.val_one, Int.cast_one]
  have hsum := qInt_eq_symmetric_sum (uqSl2Unit q) n
  simp only [val_uqSl2Unit, val_inv_uqSl2Unit] at hsum
  rw [hsum, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    quantumInteger_natCast_eq_sum hq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show 2 * (k : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = ((k : ℕ) : ℤ) + (-((n - k : ℕ) : ℤ)) by omega,
    zpow_add₀ (Fact.out : q ≠ 0), zpow_natCast, zpow_neg, zpow_natCast, inv_pow]

/-- **General ribbon Hopf-algebra Markov-trace bridge via `BraidedModule.trace_eq_smul`.**
For any field `k`, `k`-Hopf algebra `H` with universal $R$-matrix `𝓡` and ribbon element
`ν : 𝓡.RibbonElement`, and any finite-dimensional `H`-module `M` carrying a spin basis
`b : Module.Basis (Fin n → Bool) k M` on which the charmed group-like pivot `ν.charmedUnit` acts
diagonally by `c • spinWeight q s`, any Temperley–Lieb representation whose matrix in `b` is
`spinRep q hδ` has spherical ribbon trace `(c * markovTrace q hδ x) • 𝟙 _`. -/
theorem ribbonTrace_markov_compatibility_of_ribbonElement {k H : Type*} [Field k] [Ring H]
    [HopfAlgebra k H] (𝓡 : Bialgebra.UniversalRMatrix k H) (ν : 𝓡.RibbonElement)
    (M : FiniteHopfModuleCat k H) (q : kˣ) {δ : k} (hδ : δ = -((q : k) + ((q⁻¹ : kˣ) : k)))
    (n : ℕ) (b : Module.Basis (Fin n → Bool) k M) (c : k)
    (hcharmed : ∀ s : Fin n → Bool, (ν.charmedUnit : H) • b s = (c * spinWeight q s) • b s)
    (ρ : TemperleyLieb k δ n →ₐ[k] Module.End H M)
    (hmat : ∀ x : TemperleyLieb k δ n,
      LinearMap.toMatrix b b ((ρ x).restrictScalars k) = spinRep q hδ x)
    (x : TemperleyLieb k δ n) :
    let _ := FiniteHopfModuleCat.braidedCategory 𝓡
    let _ := FiniteHopfModuleCat.rigidCategory 𝓡.antipode_bijective
    let _ := FiniteHopfModuleCat.ribbonBalancedCategory 𝓡 ν
    let _ := pivotalOfBalanced (FiniteHopfModuleCat k H)
    let _ := FiniteHopfModuleCat.sphericalCategoryOfRibbonElement 𝓡 ν
    trace (finiteHopfEndHom (ρ x)) =
      (c * markovTrace q hδ x) • 𝟙 (𝟙_ (FiniteHopfModuleCat k H)) := by
  intro _ _ _ _ _; rw [FiniteHopfModuleCat.trace_eq_smul 𝓡 ν, finiteHopfEndHom_hom_hom]; congr 1
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_comp b b b, hmat x, markovTrace_apply,
    toMatrix_lsmul_diag b (ν.charmedUnit : H) c (spinWeight q) hcharmed, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

end RibbonTraceCompatibility

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for the Kauffman-bracket representation and `U_q(sl₂)` bridge at
`q = 2` (`δ = -5 / 2`): the two-strand `U_q(sl₂)` Temperley–Lieb representation is nontrivial,
evaluates the Markov trace of `1` to `25 / 4`, and matches the spherical quantum trace. -/
theorem exists_nontrivial_quantumSl2_markov_bridge_witness :
    let _ : Fact ((2 : ℂ) ≠ 0) := ⟨by norm_num⟩
    have hq : (2 : ℂ) - (2 : ℂ)⁻¹ ≠ 0 := by norm_num
    have hδ : (-(5 / 2 : ℂ)) = -((2 : ℂ) + (2 : ℂ)⁻¹) := by norm_num
    let _ := UqSl2.rigidCategory (2 : ℂ); let _ := UqSl2.pivotalCategory (2 : ℂ)
    have _ := UqSl2.sphericalCategory (2 : ℂ) hq
    trace (finiteHopfEndHom (quantumSl2_fundamental_temperleyLieb_hom (2 : ℂ) hq hδ 2 1)) =
      ((25 / 4 : ℂ)) • 𝟙 (𝟙_ (FiniteHopfModuleCat ℂ (UqSl2 (2 : ℂ)))) := by
  intro _ hq hδ _ _ _
  have h1 := ribbonTrace_markov_compatibility (2 : ℂ) hq hδ 2 1; dsimp only at h1
  rw [h1, markovTrace_one]; norm_num

end Witnesses

end QuantumAlgebra.TemperleyLiebInterop
