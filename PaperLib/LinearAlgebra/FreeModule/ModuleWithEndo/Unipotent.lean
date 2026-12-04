module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Kronecker
public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.SplitSpectrum

import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Semisimplicity
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Unipotent Endomorphisms, Jordan Blocks, and Characteristic-2 Nilpotency Jump

This module establishes the spectral, semisimplicity, indecomposability, and characteristic-$2$
versus characteristic-$\ne 2$ nilpotency-index properties of unipotent endomorphisms and standard
unipotent Jordan blocks in the category of modules with endomorphism:
1. Over any commutative ring $R$, closure of `IsUnipotentEndo` under multiplicative Kronecker tensor
   products (`isUnipotentEndo_kroneckerTensorObj`), vanishing of nilpotent `IsSemisimple`
   endomorphisms and triviality of unipotent `IsSemisimple` endomorphisms over reduced rings
   (`eq_zero_of_isSemisimple_of_isNilpotent`, `eq_id_of_isSemisimple_of_isUnipotentEndo`), and
   torsion-freeness of unipotent endomorphisms of order invertible in $R$
   (`eq_id_of_isUnipotentEndo_of_pow_eq_one`).
2. Explicit iterate formulas, nilpotency, unipotency, bijectivity, and semisimplicity criteria for
   the nilpotent upper shift `nilpotentShift` and the rank-$n$ unipotent Jordan block
   `unipotentJordanBlock`, together with characteristic-$2$ involutivity of $\mathcal{J}_2(R)$, the
   nilpotency-index drop of $\mathcal{J}_2(R) \otimes^{\mathrm{Kr}}_R \mathcal{J}_2(R)$ from $3$ to
   $2$ in characteristic $2$, and non-semisimplicity of
   $\mathcal{J}_2(R) \otimes^{\mathrm{Kr}}_R \mathcal{J}_2(R)$ over any nontrivial reduced ring.
3. Over any field $K$, characterization of simultaneously semisimple and unipotent maps
   (`isSemisimple_and_isUnipotentEndo_iff`), split spectrum
   (`hasSplitSpectrum_unipotentJordanBlock`),
   sharp semisimplicity (`isSemisimple_unipotentJordanBlock_iff`), and indecomposability
   (`isIndecomposable_unipotentJordanBlock`) of `unipotentJordanBlock K n`, paired with non-vacuity
   and non-tautology witnesses on `zeroEndo K` and `diagZeroOneFinTwo K`.

## Main declarations

- `ModuleWithEndo.isUnipotentEndo_kroneckerTensorObj`,
  `ModuleWithEndo.eq_zero_of_isSemisimple_of_isNilpotent`,
  `ModuleWithEndo.eq_id_of_isSemisimple_of_isUnipotentEndo`,
  `ModuleWithEndo.eq_id_of_isUnipotentEndo_of_pow_eq_one`: Kronecker closure, reduced-ring
  rigidity, and coprime-order torsion-freeness of unipotent endomorphisms.
- `ModuleWithEndo.nilpotentShift_pow_apply`, `ModuleWithEndo.nilpotentShift_pow_self`,
  `ModuleWithEndo.isUnipotentEndo_unipotentJordanBlock`,
  `ModuleWithEndo.bijective_unipotentJordanBlock_endo`: powers of the nilpotent upper shift and
  unipotency and bijectivity of standard Jordan blocks.
- `ModuleWithEndo.unipotentJordanBlock_two_endo_sq_eq_id_iff`,
  `ModuleWithEndo.kronecker_unipotentJordanBlock_two_sub_id_pow_three`,
  `ModuleWithEndo.kronecker_unipotentJordanBlock_two_sub_id_sq_eq_zero_iff`,
  `ModuleWithEndo.not_isSemisimple_kronecker_unipotentJordanBlock_two`: characteristic-$2$ versus
  characteristic-$\ne 2$ behavior of $\mathcal{J}_2(R)$ and
  $\mathcal{J}_2(R) \otimes^{\mathrm{Kr}}_R \mathcal{J}_2(R)$.
- `ModuleWithEndo.hasSplitSpectrum_unipotentJordanBlock`,
  `ModuleWithEndo.isSemisimple_unipotentJordanBlock_iff`,
  `ModuleWithEndo.isIndecomposable_unipotentJordanBlock`: spectral, semisimplicity, and
  indecomposability properties of `unipotentJordanBlock K n` over a field.
-/

public section

namespace PaperLib

section CommRingUnipotentJordan

universe u

open TensorProduct CategoryTheory

namespace ModuleWithEndo

variable {R : Type u} [CommRing R]

/-- Multiplicative Kronecker tensor product preserves `IsUnipotentEndo` over any commutative
ring. -/
theorem isUnipotentEndo_kroneckerTensorObj {X₁ X₂ : ModuleWithEndo.{u} R}
    (h₁ : IsUnipotentEndo X₁.endo) (h₂ : IsUnipotentEndo X₂.endo) :
    IsUnipotentEndo (X₁.kroneckerTensorObj X₂).endo := by
  rw [isUnipotentEndo_iff] at h₁ h₂ ⊢
  rw [kroneckerTensorObj_endo]
  exact h₁.tensorProduct_map_sub_one h₂

/-- Over a reduced commutative ring $R$, any nilpotent `IsSemisimple` endomorphism vanishes. -/
lemma eq_zero_of_isSemisimple_of_isNilpotent [IsReduced R]
    {M : Type u} [AddCommGroup M] [Module R M] {f : M →ₗ[R] M}
    (hss : IsSemisimple f) (hnil : IsNilpotent f) :
    f = 0 := by
  rw [isSemisimple_iff] at hss
  rcases hss with ⟨ι, b, μ, hb⟩
  rcases hnil with ⟨k, hk⟩
  let fE : Module.End R M := f
  have hfE : ∀ i : ι, fE (b i) = μ i • b i := hb
  have hpow : ∀ (m : ℕ) (i : ι), (fE ^ m) (b i) = (μ i) ^ m • b i := fun m i ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hfE i, smul_smul, pow_succ]
  refine b.ext fun i ↦ ?_
  have h0 : (fE ^ k) (b i) = 0 := LinearMap.congr_fun hk (b i)
  rw [hpow k i] at h0
  have hcoeff := congr_arg (fun x ↦ b.repr x i) h0
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hcoeff
  rw [hb i, IsReduced.eq_zero _ ⟨k, hcoeff⟩, zero_smul, LinearMap.zero_apply]

/-- Over a reduced commutative ring $R$, any endomorphism that is simultaneously `IsSemisimple`
and `IsUnipotentEndo` equals the identity map. -/
theorem eq_id_of_isSemisimple_of_isUnipotentEndo [IsReduced R]
    {M : Type u} [AddCommGroup M] [Module R M] {f : M →ₗ[R] M}
    (hss : IsSemisimple f) (hunip : IsUnipotentEndo f) :
    f = LinearMap.id := by
  rw [isSemisimple_iff] at hss
  rcases hss with ⟨ι, b, μ, hb⟩
  have hss_sub : IsSemisimple (f - LinearMap.id) :=
    isSemisimple_of_basis_smul b (fun i ↦ μ i - 1) fun i ↦ by
      rw [LinearMap.sub_apply, hb i, LinearMap.id_apply, sub_smul, one_smul]
  exact sub_eq_zero.mp
    (eq_zero_of_isSemisimple_of_isNilpotent hss_sub (isUnipotentEndo_iff.mp hunip))

/-- Unipotent torsion-freeness in coprime characteristic: if $U : M \toₗ[R] M$ satisfies
`IsUnipotentEndo U` and $U^m = 1$ with $(m : R)$ a unit in $R$, then $U = \mathrm{id}_M$. -/
theorem eq_id_of_isUnipotentEndo_of_pow_eq_one {M : Type*} [AddCommGroup M] [Module R M]
    {U : M →ₗ[R] M} (hunip : IsUnipotentEndo U) {m : ℕ} (hm : IsUnit (m : R))
    (hpow : (U : Module.End R M) ^ m = 1) :
    U = LinearMap.id := by
  have hunip' : IsNilpotent ((U : Module.End R M) - 1) := isUnipotentEndo_iff.mp hunip
  let N : Module.End R M := (U : Module.End R M) - 1
  have hU : (U : Module.End R M) = 1 + N := (add_sub_cancel 1 (U : Module.End R M)).symm
  have hexp : ∀ k : ℕ, ∃ B : Module.End R M, Commute N B ∧
      (1 + N) ^ k = 1 + N * (algebraMap R (Module.End R M) k + B * N) := by
    intro k
    induction k with
    | zero => exact ⟨0, Commute.zero_right N, by simp⟩
    | succ k ih =>
      rcases ih with ⟨B, hB, hk⟩
      let ck := algebraMap R (Module.End R M) (k : R)
      refine ⟨B + ck + B * N, (hB.add_right (Algebra.commute_algebraMap_right (k : R) N)).add_right
        (hB.mul_right (Commute.refl N)), ?_⟩
      rw [pow_succ, hk, Nat.cast_succ, map_add, map_one]
      dsimp [ck]
      noncomm_ring
  rcases hexp m with ⟨B, hB, hm_eq⟩
  have hprod : N * (algebraMap R (Module.End R M) m + B * N) = 0 :=
    add_eq_left.mp (hm_eq ▸ hU ▸ hpow)
  have hu : IsUnit (algebraMap R (Module.End R M) m + B * N) :=
    (hB.symm.isNilpotent_mul_left hunip').isUnit_add_left_of_commute (hm.map _)
      (Algebra.commute_algebraMap_right (m : R) (B * N))
  rcases hu with ⟨u, hu_eq⟩
  have hN0 : N = 0 := by
    calc N = N * (u.val * u.inv) := by rw [u.val_inv, mul_one]
      _ = (N * (algebraMap R (Module.End R M) m + B * N)) * u.inv := by rw [← hu_eq, mul_assoc]
      _ = 0 := by rw [hprod, zero_mul]
  exact sub_eq_zero.mp hN0

/-- Explicit formula for the $k$-th iterate of `nilpotentShift R n`. -/
lemma nilpotentShift_pow_apply (n k : ℕ) (v : Fin n → R) (i : Fin n) :
    ((nilpotentShift R n ^ k) v) i = if h : i.1 + k < n then v ⟨i.1 + k, h⟩ else 0 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    by_cases h1 : i.1 + (k + 1) < n
    · have h2 : i.1 + k < n := by omega
      have h3 : (⟨i.1 + k, h2⟩ : Fin n).1 + 1 < n := by simpa [Nat.add_assoc] using h1
      simp only [h1, h2, ↓reduceDIte, nilpotentShift_apply, h3]
      congr 1
    · by_cases h2 : i.1 + k < n
      · have h3 : ¬ ((⟨i.1 + k, h2⟩ : Fin n).1 + 1 < n) := by simpa [Nat.add_assoc] using h1
        simp [h1, h2, h3]
      · simp [h1, h2]

/-- The $n$-th power of `nilpotentShift R n` vanishes identically. -/
@[simp, grind =]
lemma nilpotentShift_pow_self (n : ℕ) :
    nilpotentShift R n ^ n = 0 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    have hnot : ¬ (i.1 + n < n) := by omega
    simp [nilpotentShift_pow_apply, hnot]

/-- Every rank-$n$ unipotent Jordan block satisfies `IsUnipotentEndo`. -/
lemma isUnipotentEndo_unipotentJordanBlock (n : ℕ) :
    IsUnipotentEndo (unipotentJordanBlock R n).endo :=
  isUnipotentEndo_iff.mpr ⟨n, by rw [unipotentJordanBlock_endo_sub_id, nilpotentShift_pow_self]⟩

/-- The distinguished endomorphism of `unipotentJordanBlock R n` is bijective for every $n$. -/
lemma bijective_unipotentJordanBlock_endo (n : ℕ) :
    Function.Bijective (unipotentJordanBlock R n).endo :=
  bijective_of_isUnipotentEndo (isUnipotentEndo_unipotentJordanBlock n)

/-- For $n \le 1$, `unipotentJordanBlock R n` has identity endomorphism and is semisimple. -/
lemma isSemisimple_unipotentJordanBlock_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsSemisimple (unipotentJordanBlock R n).endo := by
  have hshift : nilpotentShift R n = 0 := LinearMap.ext fun v ↦ funext fun i ↦ by
    have hi : ¬ (i.1 + 1 < n) := by omega
    simp [nilpotentShift_apply, hi]
  have hendo : (unipotentJordanBlock R n).endo = LinearMap.id := by
    rw [unipotentJordanBlock_endo, hshift, add_zero]
  rw [hendo]
  exact isSemisimple_id_of_free

/-- Over a nontrivial reduced commutative ring $R$, `unipotentJordanBlock R n` is not semisimple
for $n \ge 2$. -/
theorem not_isSemisimple_unipotentJordanBlock_of_two_le [IsReduced R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsSemisimple (unipotentJordanBlock R n).endo := by
  intro hss
  have hid := eq_id_of_isSemisimple_of_isUnipotentEndo hss (isUnipotentEndo_unipotentJordanBlock n)
  have hshift : nilpotentShift R n = 0 := by
    rw [← unipotentJordanBlock_endo_sub_id n, hid, sub_self]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hval := congr_fun (LinearMap.congr_fun hshift (Pi.single i1 (1 : R))) i0
  have hlt : i0.1 + 1 < n := by dsimp [i0]; omega
  simp [nilpotentShift_apply, hlt, i0, i1] at hval

/-- The square of the rank-$2$ unipotent Jordan block endomorphism equals the identity if and only
if $(2 : R) = 0$; in characteristic $2$, `unipotentJordanBlock R 2` is an involution. -/
theorem unipotentJordanBlock_two_endo_sq_eq_id_iff :
    ((unipotentJordanBlock R 2).endo : Module.End R (Fin 2 → R)) ^ 2 = 1 ↔ (2 : R) = 0 := by
  have hN2 : ∀ x : Fin 2 → R, nilpotentShift R 2 (nilpotentShift R 2 x) = 0 := fun x ↦
    LinearMap.congr_fun (by simpa [sq] using nilpotentShift_pow_self (R := R) 2) x
  have hsq : ∀ x : Fin 2 → R,
      (((unipotentJordanBlock R 2).endo : Module.End R (Fin 2 → R)) ^ 2) x =
        x + (2 : R) • nilpotentShift R 2 x := fun x ↦ by
    rw [unipotentJordanBlock_endo, sq, mul_apply_eq_comp]
    simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, hN2, add_zero, two_smul]
    abel
  refine ⟨fun h ↦ ?_, fun h2 ↦ LinearMap.ext fun x ↦ by rw [hsq x, h2, zero_smul, add_zero]; rfl⟩
  have hval := congr_fun (LinearMap.congr_fun h (Pi.single 1 (1 : R))) 0
  rw [hsq] at hval
  simpa [nilpotentShift_apply] using hval

/-- On $\mathcal{J}_2(R) \otimes^{\mathrm{Kr}}_R \mathcal{J}_2(R)$, the square of
`(endo - id)` acts on pure tensors $x \otimes y$ by $2 \cdot (N_2 x \otimes N_2 y)$. -/
lemma kronecker_unipotentJordanBlock_two_sub_id_sq_tmul (x y : Fin 2 → R) :
    ((((unipotentJordanBlock R 2).kroneckerTensorObj (unipotentJordanBlock R 2)).endo -
      LinearMap.id : Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R))) ^ 2) (x ⊗ₜ[R] y) =
      (2 : R) • (nilpotentShift R 2 x ⊗ₜ[R] nilpotentShift R 2 y) := by
  have hN2 : ∀ u : Fin 2 → R, nilpotentShift R 2 (nilpotentShift R 2 u) = 0 := fun u ↦
    LinearMap.congr_fun (by simpa [sq] using nilpotentShift_pow_self (R := R) 2) u
  have hM : ∀ u v : Fin 2 → R,
      (((unipotentJordanBlock R 2).kroneckerTensorObj (unipotentJordanBlock R 2)).endo -
        LinearMap.id : Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R))) (u ⊗ₜ[R] v) =
      u ⊗ₜ[R] nilpotentShift R 2 v + nilpotentShift R 2 u ⊗ₜ[R] v +
        nilpotentShift R 2 u ⊗ₜ[R] nilpotentShift R 2 v := fun u v ↦ by
    rw [LinearMap.sub_apply, kroneckerTensorObj_endo_tmul, unipotentJordanBlock_endo,
      LinearMap.add_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.id_apply]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  rw [sq, mul_apply_eq_comp, hM, map_add, map_add, hM, hM, hM]
  simp only [hN2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add, two_smul]

/-- On $\mathcal{J}_2(R) \otimes^{\mathrm{Kr}}_R \mathcal{J}_2(R)$, the cube of
$((J_2 \otimes J_2).\mathrm{endo} - \mathrm{id})$ vanishes over any commutative ring $R$. -/
theorem kronecker_unipotentJordanBlock_two_sub_id_pow_three :
    (((unipotentJordanBlock R 2).kroneckerTensorObj (unipotentJordanBlock R 2)).endo -
      LinearMap.id : Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R))) ^ 3 = 0 := by
  have hN2 : ∀ u : Fin 2 → R, nilpotentShift R 2 (nilpotentShift R 2 u) = 0 := fun u ↦
    LinearMap.congr_fun (by simpa [sq] using nilpotentShift_pow_self (R := R) 2) u
  refine TensorProduct.ext' fun x y ↦ ?_
  rw [pow_succ', mul_apply_eq_comp, kronecker_unipotentJordanBlock_two_sub_id_sq_tmul, map_smul,
    LinearMap.sub_apply, kroneckerTensorObj_endo_tmul, unipotentJordanBlock_endo]
  simp [hN2]

/-- Nilpotency-index jump for $\mathcal{J}_2(R) \otimes^{\mathrm{Kr}}_R \mathcal{J}_2(R)$: the
square $((J_2 \otimes J_2).\mathrm{endo} - \mathrm{id})^2$ vanishes if and only if $(2 : R) = 0$
(index $2$ in characteristic $2$, versus index $3$ when $2 \ne 0$). -/
theorem kronecker_unipotentJordanBlock_two_sub_id_sq_eq_zero_iff :
    (((unipotentJordanBlock R 2).kroneckerTensorObj (unipotentJordanBlock R 2)).endo -
      LinearMap.id : Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R))) ^ 2 = 0 ↔ (2 : R) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h2 ↦ TensorProduct.ext' fun x y ↦ by
    rw [kronecker_unipotentJordanBlock_two_sub_id_sq_tmul, h2, zero_smul]; rfl⟩
  let e1 : Fin 2 → R := Pi.single 1 1
  let b := (Pi.basisFun R (Fin 2)).tensorProduct (Pi.basisFun R (Fin 2))
  have hN_e1 : nilpotentShift R 2 e1 = Pi.single 0 1 :=
    funext fun i ↦ by fin_cases i <;> simp [nilpotentShift_apply, e1]
  have hval := congr_arg (fun z ↦ b.repr z (0, 0)) (LinearMap.congr_fun h0 (e1 ⊗ₜ[R] e1))
  rw [kronecker_unipotentJordanBlock_two_sub_id_sq_tmul, hN_e1] at hval
  simpa [b] using hval

/-- Over any nontrivial reduced commutative ring $R$ (including fields of characteristic $2$),
$\mathcal{J}_2(R) \otimes^{\mathrm{Kr}}_R \mathcal{J}_2(R)$ is never semisimple. -/
theorem not_isSemisimple_kronecker_unipotentJordanBlock_two [IsReduced R] [Nontrivial R] :
    ¬ IsSemisimple
      ((unipotentJordanBlock R 2).kroneckerTensorObj (unipotentJordanBlock R 2)).endo := by
  intro hss
  have hunip := isUnipotentEndo_kroneckerTensorObj
    (isUnipotentEndo_unipotentJordanBlock (R := R) 2)
    (isUnipotentEndo_unipotentJordanBlock (R := R) 2)
  have hid := eq_id_of_isSemisimple_of_isUnipotentEndo hss hunip
  let e1 : Fin 2 → R := Pi.single 1 1
  let e0 : Fin 2 → R := Pi.single 0 1
  let b := (Pi.basisFun R (Fin 2)).tensorProduct (Pi.basisFun R (Fin 2))
  have h1 := congr_arg (fun z ↦ b.repr z (0, 0)) (LinearMap.congr_fun hid (e1 ⊗ₜ[R] e0))
  have hje1 : (unipotentJordanBlock R 2).endo e1 = e1 + e0 :=
    funext fun i ↦ by
      rw [unipotentJordanBlock_endo_apply]
      fin_cases i <;> simp [e1, e0]
  have hje0 : (unipotentJordanBlock R 2).endo e0 = e0 :=
    funext fun i ↦ by
      rw [unipotentJordanBlock_endo_apply]
      fin_cases i <;> simp [e0]
  rw [kroneckerTensorObj_endo_tmul, hje1, hje0, TensorProduct.add_tmul, LinearMap.id_apply] at h1
  simp [b, e0, e1] at h1

end ModuleWithEndo

end CommRingUnipotentJordan

section FieldUnipotentJordan

universe u

open TensorProduct CategoryTheory

namespace ModuleWithEndo

variable {K : Type u} [Field K]

/-- Over a field $K$, an endomorphism is simultaneously `IsSemisimple` and `IsUnipotentEndo` if and
only if it equals `LinearMap.id`. -/
theorem isSemisimple_and_isUnipotentEndo_iff {M : Type u} [AddCommGroup M] [Module K M]
    (f : M →ₗ[K] M) :
    IsSemisimple f ∧ IsUnipotentEndo f ↔ f = LinearMap.id :=
  ⟨fun ⟨hss, hunip⟩ ↦ eq_id_of_isSemisimple_of_isUnipotentEndo hss hunip,
   fun hf ↦ hf ▸ ⟨isSemisimple_id_of_free, isUnipotentEndo_id⟩⟩

/-- Non-tautology witness: the zero endomorphism on `zeroEndo K` over a field $K$ is not
unipotent. -/
lemma not_isUnipotentEndo_zeroEndo :
    ¬ IsUnipotentEndo (zeroEndo K).endo := by
  rw [zeroEndo_endo]
  exact not_isUnipotentEndo_zero

/-- Over any field $K$, `unipotentJordanBlock K n` has split spectrum for every $n$. -/
theorem hasSplitSpectrum_unipotentJordanBlock (n : ℕ) :
    HasSplitSpectrum (unipotentJordanBlock K n) := by
  let b : Module.Basis (ULift.{u} (Fin n)) K (Fin n → K) :=
    (Pi.basisFun K (Fin n)).reindex Equiv.ulift.symm
  have hbj : ∀ j : ULift.{u} (Fin n), b j = Pi.single j.down 1 := fun j ↦ by simp [b]
  have hrepr : ∀ (x : Fin n → K) (k : ULift.{u} (Fin n)), b.repr x k = x k.down := fun x k ↦ by
    have hx : x = ∑ m : ULift.{u} (Fin n), x m.down • b m := by
      ext r
      simp only [hbj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (ULift.up r)]
      · simp
      · intro m _ hmr
        have hne : r ≠ m.down := fun h ↦ hmr (ULift.ext h.symm)
        simp [Pi.single_eq_of_ne hne]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    conv_lhs => rw [hx, map_sum]
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · simp [Module.Basis.repr_self]
    · intro m _ hmk; simp [Module.Basis.repr_self, hmk]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  let diag : ULift.{u} (Fin n) → K := fun _ ↦ 1
  have h_up : ∀ j i : ULift.{u} (Fin n),
      j < i → b.repr ((unipotentJordanBlock K n).endo (b j)) i = 0 := fun j i hji ↦ by
    have hij_ne : i.down ≠ j.down := ne_of_gt hji
    rw [hrepr, hbj, unipotentJordanBlock_endo_apply, nilpotentShift_apply,
      Pi.single_eq_of_ne hij_ne, zero_add]
    split_ifs with hlt
    · have hne : (⟨i.down.1 + 1, hlt⟩ : Fin n) ≠ j.down := fun heq ↦ by
        have hv : i.down.1 + 1 = j.down.1 := congr_arg Fin.val heq
        have hlt_val : j.down.1 < i.down.1 := hji
        omega
      exact Pi.single_eq_of_ne hne 1
    · rfl
  have h_diag : ∀ j : ULift.{u} (Fin n),
      b.repr ((unipotentJordanBlock K n).endo (b j)) j = diag j := fun j ↦ by
    rw [hrepr, hbj, unipotentJordanBlock_endo_apply, nilpotentShift_apply, Pi.single_eq_same]
    split_ifs with hlt
    · have hne : (⟨j.down.1 + 1, hlt⟩ : Fin n) ≠ j.down := fun heq ↦ by
        have hv : j.down.1 + 1 = j.down.1 := congr_arg Fin.val heq
        omega
      simp [diag, Pi.single_eq_of_ne hne]
    · simp [diag]
  exact hasSplitSpectrum_iff (unipotentJordanBlock K n) |>.mpr
    ⟨ULift.{u} (Fin n), inferInstance, inferInstance, b, diag, h_up, h_diag,
      hasEigenvalue_diag_of_upperTriangular b diag h_up h_diag⟩

/-- Over a field $K$, `unipotentJordanBlock K n` is semisimple if and only if $n \le 1$. -/
theorem isSemisimple_unipotentJordanBlock_iff (n : ℕ) :
    IsSemisimple (unipotentJordanBlock K n).endo ↔ n ≤ 1 :=
  ⟨fun hss ↦ by
      by_contra hgt
      exact not_isSemisimple_unipotentJordanBlock_of_two_le (by omega) hss,
   isSemisimple_unipotentJordanBlock_of_le_one⟩

/-- For $n \ge 1$ over a field $K$, `unipotentJordanBlock K n` is indecomposable. -/
theorem isIndecomposable_unipotentJordanBlock {n : ℕ} (hn : 1 ≤ n) :
    IsIndecomposable (unipotentJordanBlock K n) := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let e0 : Fin n → K := Pi.single i0 (1 : K)
  have he0_ne : e0 ≠ 0 := fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [e0] using congr_fun h i0)
  rw [isIndecomposable_iff]
  refine ⟨⟨⟨e0, 0, he0_ne⟩⟩, fun N₁ N₂ hN₁ hN₂ hcompl ↦ ?_⟩
  by_contra hboth
  rw [not_or] at hboth
  rcases hboth with ⟨hN₁_ne, hN₂_ne⟩
  have mem_e0_of_ne_bot : ∀ (W : Submodule K (Fin n → K)),
      (unipotentJordanBlock K n).IsInvariantSubmodule W → W ≠ ⊥ → e0 ∈ W := by
    intro W hW hW_ne
    rw [isInvariantSubmodule_iff] at hW
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hW_pow : ∀ k : ℕ, (nilpotentShift K n ^ k) w ∈ W := fun k ↦ by
      induction k with
      | zero => simpa using hw_mem
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        have hsub := W.sub_mem (hW _ ih) ih
        rwa [unipotentJordanBlock_endo, LinearMap.add_apply, LinearMap.id_apply,
          add_sub_cancel_left] at hsub
    have hexists_j : ∃ j : Fin n, w j ≠ 0 := Function.ne_iff.mp hw_ne
    let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ w j ≠ 0)
    have hS_ne : S.Nonempty :=
      let ⟨j, hj⟩ := hexists_j; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let jmax : Fin n := S.max' hS_ne
    have hjmax_ne : w jmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hjmax_above : ∀ j : Fin n, jmax < j → w j = 0 := fun j hj ↦ by
      by_contra hj_ne
      exact not_le_of_gt hj (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
    have hu_mem : (nilpotentShift K n ^ jmax.1) w ∈ W := hW_pow jmax.1
    have hu_eq : (nilpotentShift K n ^ jmax.1) w = w jmax • e0 := by
      ext i
      simp only [e0, nilpotentShift_pow_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = i0
      · subst hi0
        have hlt : i0.1 + jmax.1 < n := by dsimp [i0]; omega
        simp only [hlt, ↓reduceDIte, Pi.single_eq_same, mul_one]
        congr 1; ext; dsimp [i0]; omega
      · rw [Pi.single_eq_of_ne hi0, mul_zero]
        have hi_pos : 0 < i.1 := by
          by_contra hle; apply hi0; ext; dsimp [i0]; omega
        split_ifs with hlt
        · have hjlt : jmax < ⟨i.1 + jmax.1, hlt⟩ := by
            rw [Fin.lt_def]; dsimp; omega
          exact hjmax_above ⟨i.1 + jmax.1, hlt⟩ hjlt
        · rfl
    rw [hu_eq] at hu_mem
    simpa [inv_smul_smul₀ hjmax_ne] using W.smul_mem (w jmax)⁻¹ hu_mem
  exact he0_ne (Disjoint.le_bot hcompl.disjoint
    ⟨mem_e0_of_ne_bot N₁ hN₁ hN₁_ne, mem_e0_of_ne_bot N₂ hN₂ hN₂_ne⟩)

/-- Non-tautology witness on a nontrivial carrier: `diagZeroOneFinTwo K` decomposes into two
nonzero invariant coordinate hyperplanes. -/
lemma not_isIndecomposable_diagZeroOneFinTwo :
    ¬ IsIndecomposable (diagZeroOneFinTwo K) := by
  intro h
  rw [isIndecomposable_iff] at h
  let f0 : Fin 2 := ⟨0, by decide⟩
  let f1 : Fin 2 := ⟨1, by decide⟩
  let N₁ : Submodule K (Fin 2 → K) := LinearMap.ker (LinearMap.proj f1)
  let N₂ : Submodule K (Fin 2 → K) := LinearMap.ker (LinearMap.proj f0)
  have hN₁ : (diagZeroOneFinTwo K).IsInvariantSubmodule N₁ := by
    rw [isInvariantSubmodule_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [diagZeroOneFinTwo_endo]
    simpa [f1] using hx
  have hN₂ : (diagZeroOneFinTwo K).IsInvariantSubmodule N₂ := by
    rw [isInvariantSubmodule_iff]
    intro x _
    rw [LinearMap.mem_ker, diagZeroOneFinTwo_endo]
    simp [f0]
  have hcompl : IsCompl N₁ N₂ := by
    refine ⟨disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ ?_,
      codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
    · ext i; fin_cases i
      · exact hx2
      · exact hx1
    · have hxeq : x = Pi.single f0 (x f0) + Pi.single f1 (x f1) := by
        ext i; fin_cases i <;> simp [f0, f1]
      rw [hxeq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (by simp [N₁, f0, f1]))
        (Submodule.mem_sup_right (by simp [N₂, f0, f1]))
  rcases h.2 N₁ N₂ hN₁ hN₂ hcompl with h1 | h2
  · have hmem : Pi.single f0 (1 : K) ∈ N₁ := by simp [N₁, f0, f1]
    rw [h1, Submodule.mem_bot] at hmem
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [f0] using congr_fun hmem f0)
  · have hmem : Pi.single f1 (1 : K) ∈ N₂ := by simp [N₂, f0, f1]
    rw [h2, Submodule.mem_bot] at hmem
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [f1] using congr_fun hmem f1)

end ModuleWithEndo

end FieldUnipotentJordan

end PaperLib
