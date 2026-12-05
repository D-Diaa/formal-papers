module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeilModP
public import Mathlib.Data.ZMod.QuotientRing

import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Squarefree Odd-Modulus Weil Representations of Symplectic Groups

This file constructs the squarefree odd-modulus Weil representation of
`Matrix.symplecticGroup (Fin m) (ZMod q)` on `EuclideanSpace ℂ (Fin m → ZMod q)` via Chinese
Remainder transport, coordinatewise unitary lifting, and twisted tensor products of dilated
mod-`p` Weil representations (re-exporting `WeilModP`), together with the dimension
lower bound for nonzero invariant subspaces of coordinatewise product representations.

## Main declarations

* `TauCeti.zmodPrimeFactorsEquiv`, `TauCeti.coordLiftUnitary`, `TauCeti.weilRep`: Chinese
  Remainder transport, coordinatewise unitary lifting, and the Weil representation
  `weilRep q hq_odd hq_sq m` for any odd squarefree `q : ℕ`, satisfying the dilation, Fourier
  transform, and quadratic modulation identities (including `m = 4` expectation-normalized Fourier
  form).
* `TauCeti.finrank_le_of_isInvariant_pi`, `TauCeti.finrank_le_of_isInvariant_weilRep`: dimension
  lower bounds for nonzero invariant subspaces of coordinatewise product representations and of
  the squarefree Weil representation via CRT factor lifting.
-/

public section

open Matrix Complex
open scoped InnerProductSpace BigOperators

namespace TauCeti

private abbrev ES (α : Type*) := EuclideanSpace ℂ α

private abbrev Op (α : Type*) := ES α →L[ℂ] ES α

private abbrev LM (α : Type*) := ES α →ₗ[ℂ] ES α

private noncomputable abbrev UE (α : Type*) [Fintype α] := unitary (Op α)

private abbrev Vp (p m : ℕ) := Fin m → ZMod p

private abbrev Ep (p m : ℕ) := ES (Vp p m)

private abbrev Sp (m : ℕ) (R : Type*) [CommRing R] := Matrix.symplecticGroup (Fin m) R

private noncomputable def uLM {α : Type*} [Fintype α] (U : UE α) : LM α := (U : Op α).toLinearMap

@[simp] private theorem uLM_apply {α : Type*} [Fintype α] (U : UE α) (f : ES α) :
    uLM U f = (U : Op α) f := rfl

private theorem stdAddChar_eq_exp_val {q : ℕ} [NeZero q] (t : ZMod q) :
    ZMod.stdAddChar t = Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / q) := by
  simpa using ZMod.stdAddChar_coe (N := q) (t.val : ℤ)

/-! ### Squarefree odd-modulus Weil representation via twisted CRT tensor products -/

section SquarefreeWeil

private instance primeFactor_neZero {q : ℕ} (p : q.primeFactors) : NeZero (p : ℕ) :=
  ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩

private instance primeFactor_factPrime {q : ℕ} (p : q.primeFactors) : Fact (p : ℕ).Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.2⟩

private noncomputable abbrev crtCast {q : ℕ} (p : q.primeFactors) : ZMod q →+* ZMod (p : ℕ) :=
  ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))

/-- Chinese Remainder ring isomorphism `ZMod q ≃+* ∀ p : q.primeFactors, ZMod (p : ℕ)`
for squarefree `q : ℕ`. -/
noncomputable def zmodPrimeFactorsEquiv (q : ℕ) (hq_sq : Squarefree q) :
    ZMod q ≃+* ∀ p : q.primeFactors, ZMod (p : ℕ) :=
  (ZMod.ringEquivCongr ((Finset.prod_coe_sort q.primeFactors (fun p ↦ p)).trans
    (Nat.prod_primeFactors_of_squarefree hq_sq)).symm).trans
    (ZMod.prodEquivPi (fun p : q.primeFactors ↦ (p : ℕ)) fun p r hpr ↦
      (Nat.prime_of_mem_primeFactors p.2).coprime_iff_not_dvd.mpr fun hdiv ↦ hpr (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors p.2)
          (Nat.prime_of_mem_primeFactors r.2)).mp hdiv)))

/-- Entrywise projection formula for `TauCeti.zmodPrimeFactorsEquiv`. -/
@[simp] theorem zmodPrimeFactorsEquiv_apply (q : ℕ) (hq_sq : Squarefree q) (t : ZMod q)
    (p : q.primeFactors) : zmodPrimeFactorsEquiv q hq_sq t p =
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)) t := by
  have : NeZero q := ⟨hq_sq.ne_zero⟩
  exact RingHom.congr_fun (RingHom.ext
    (f := (Pi.evalRingHom (fun p : q.primeFactors ↦ ZMod (p : ℕ)) p).comp
      (zmodPrimeFactorsEquiv q hq_sq).toRingHom)
    (g := crtCast p) fun x ↦ by rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]) t

private theorem cofactor_coprime {q : ℕ} (hq_sq : Squarefree q) (p : q.primeFactors) :
    Nat.Coprime (q / (p : ℕ)) (p : ℕ) :=
  Nat.coprime_of_dvd fun k hk hk1 hk2 ↦ hk.not_isUnit <| hq_sq k <| by
    rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors p.2)]; exact mul_dvd_mul hk1 hk2

private noncomputable def crtCofactorUnit {q : ℕ} (hq_sq : Squarefree q) (p : q.primeFactors) :
    (ZMod (p : ℕ))ˣ := ZMod.unitOfCoprime (q / (p : ℕ)) (cofactor_coprime hq_sq p)

private theorem stdAddChar_sum_eq_prod {α : Type*} {q : ℕ} [NeZero q]
    (s : Finset α) (f : α → ZMod q) :
    (ZMod.stdAddChar (∑ a ∈ s, f a) : ℂ) = ∏ a ∈ s, (ZMod.stdAddChar (f a) : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private theorem stdAddChar_eq_prod_primeFactors {q : ℕ} [NeZero q] (hq_sq : Squarefree q)
    (t : ZMod q) : (ZMod.stdAddChar t : ℂ) = ∏ p : q.primeFactors,
      (ZMod.stdAddChar ((((crtCofactorUnit hq_sq p)⁻¹ : (ZMod (p : ℕ))ˣ) : ZMod (p : ℕ)) *
        zmodPrimeFactorsEquiv q hq_sq t p) : ℂ) := by
  let f (p : q.primeFactors) : ZMod q := ((q / (p : ℕ) : ℕ) : ZMod q) *
    (((((crtCofactorUnit hq_sq p)⁻¹ : (ZMod (p : ℕ))ˣ) : ZMod (p : ℕ)) *
      zmodPrimeFactorsEquiv q hq_sq t p).val : ZMod q)
  have ht_eq : t = ∑ p : q.primeFactors, f p := by
    apply (zmodPrimeFactorsEquiv q hq_sq).injective; ext j; rw [map_sum, Finset.sum_apply]
    have hterm (p : q.primeFactors) : zmodPrimeFactorsEquiv q hq_sq (f p) j =
        if p = j then zmodPrimeFactorsEquiv q hq_sq t j else 0 := by
      rw [zmodPrimeFactorsEquiv_apply]; simp only [f, map_mul, map_natCast]
      by_cases hpj : p = j
      · subst hpj
        have hu : ((q / (p : ℕ) : ℕ) : ZMod (p : ℕ)) = crtCofactorUnit hq_sq p :=
          (ZMod.coe_unitOfCoprime _ _).symm
        simp only [ite_true, hu, ZMod.natCast_zmod_val, ← mul_assoc, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, one_mul]
      · have hdvd : (j : ℕ) ∣ q / (p : ℕ) := ((Nat.prime_of_mem_primeFactors j.2).dvd_mul.mp <|
          (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors p.2)).symm ▸
            Nat.dvd_of_mem_primeFactors j.2).resolve_right fun hjp ↦ hpj <| Subtype.ext
          ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors j.2)
            (Nat.prime_of_mem_primeFactors p.2)).mp hjp).symm
        simp only [hpj, ite_false, (ZMod.natCast_eq_zero_iff (q / (p : ℕ)) (j : ℕ)).mpr hdvd,
          zero_mul]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_lhs => rw [ht_eq, stdAddChar_sum_eq_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  let a := (((crtCofactorUnit hq_sq p)⁻¹ : (ZMod (p : ℕ))ˣ) : ZMod (p : ℕ)) *
    zmodPrimeFactorsEquiv q hq_sq t p
  have hmul : (((q / (p : ℕ) : ℕ) * a.val : ℤ) : ZMod q) = f p := by
    simp only [f, a, Int.cast_mul, Int.cast_natCast]
  rw [← hmul, ZMod.stdAddChar_coe, stdAddChar_eq_exp_val]
  have hqp : ((q / (p : ℕ) : ℕ) : ℂ) * ((p : ℕ) : ℂ) = (q : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors p.2)
  have hdiv : ((((q / (p : ℕ) : ℕ) * a.val : ℤ) : ℂ)) / (q : ℂ) =
      (a.val : ℂ) / ((p : ℕ) : ℂ) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, div_eq_div_iff
      (Nat.cast_ne_zero.mpr hq_sq.ne_zero) (Nat.cast_ne_zero.mpr (NeZero.ne (p : ℕ))),
      mul_right_comm, hqp, mul_comm]
  dsimp only [a]; congr 1; rw [mul_div_assoc, hdiv, ← mul_div_assoc]

private noncomputable def coordLiftLM {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (i : ι) (T : LM (α i)) : LM (∀ j, α j) where
  toFun f := WithLp.toLp 2 fun x ↦ T (WithLp.toLp 2 fun y ↦ f (Function.update x i y)) (x i)
  map_add' f₁ f₂ := by
    ext x
    change (T ((WithLp.toLp 2 fun y ↦ f₁ (Function.update x i y)) +
      (WithLp.toLp 2 fun y ↦ f₂ (Function.update x i y)))) (x i) = _
    rw [map_add]; rfl
  map_smul' c f := by
    ext x
    change (T (c • (WithLp.toLp 2 fun y ↦ f (Function.update x i y)))) (x i) = _
    rw [map_smul]; rfl

private theorem coordLiftLM_apply_eq_sum {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (i : ι) (T : LM (α i)) (f : ES (∀ j, α j)) (x : ∀ j, α j) :
    coordLiftLM i T f x =
      ∑ y : α i, f (Function.update x i y) * T (EuclideanSpace.basisFun (α i) ℂ y) (x i) := by
  let b := EuclideanSpace.basisFun (α i) ℂ
  let g : ES (α i) := WithLp.toLp 2 fun y ↦ f (Function.update x i y)
  change T g (x i) = _; conv_lhs => rw [(b.sum_repr g).symm, map_sum]
  simp [g, b, Finset.sum_apply, smul_eq_mul]

private theorem coordLiftLM_inner {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (i : ι) (U : UE (α i)) (f₁ f₂ : ES (∀ j, α j)) :
    ⟪coordLiftLM i (uLM U) f₁, coordLiftLM i (uLM U) f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ := by
  let e : (∀ j, α j) ≃ (α i × ∀ j : {j : ι // j ≠ i}, α j) :=
    { toFun := fun x ↦ (x i, fun j ↦ x j.1)
      invFun := fun p j ↦ if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun x ↦ funext fun j ↦ by by_cases h : j = i; { subst h; simp }; simp [h]
      right_inv := fun p ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  have he_upd (x' : ∀ j : {j : ι // j ≠ i}, α j) (y z : α i) :
      Function.update (e.symm (y, x')) i z = e.symm (z, x') := by
    ext j; by_cases h : j = i; { subst h; simp [e] }; simp [e, h]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  let s₁ : ES (α i) := WithLp.toLp 2 fun y ↦ f₁ (e.symm (y, x'))
  let s₂ : ES (α i) := WithLp.toLp 2 fun y ↦ f₂ (e.symm (y, x'))
  have hU := Unitary.inner_map_map U s₁ s₂; simp only [PiLp.inner_apply, RCLike.inner_apply] at hU
  convert hU using 2 with y
  have hs1 : (WithLp.toLp 2 fun z ↦ f₁ (Function.update (e.symm (y, x')) i z)) = s₁ := by
    ext z; exact congrArg f₁ (he_upd x' y z)
  have hs2 : (WithLp.toLp 2 fun z ↦ f₂ (Function.update (e.symm (y, x')) i z)) = s₂ := by
    ext z; exact congrArg f₂ (he_upd x' y z)
  change uLM U (WithLp.toLp 2 fun z ↦ f₂ (Function.update (e.symm (y, x')) i z))
      ((e.symm (y, x')) i) * star (uLM U (WithLp.toLp 2 fun z ↦
        f₁ (Function.update (e.symm (y, x')) i z)) ((e.symm (y, x')) i)) = _
  rw [hs1, hs2, show (e.symm (y, x')) i = y by simp [e]]; rfl

/-- Coordinatewise unitary lift: embeds a unitary operator on `EuclideanSpace ℂ (α i)` into
`unitary (EuclideanSpace ℂ (∀ j, α j) →L[ℂ] EuclideanSpace ℂ (∀ j, α j))`. -/
noncomputable def coordLiftUnitary
    {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)] (i : ι) :
    unitary (EuclideanSpace ℂ (α i) →L[ℂ] EuclideanSpace ℂ (α i)) →*
      unitary (EuclideanSpace ℂ (∀ j, α j) →L[ℂ] EuclideanSpace ℂ (∀ j, α j)) where
  toFun U := unitaryOfInnerPres (coordLiftLM i (uLM U)) (coordLiftLM_inner i U)
  map_one' := Subtype.ext <| ContinuousLinearMap.ext fun f ↦ by
    ext x; simp [coordLiftLM, Function.update_eq_self]
  map_mul' U₁ U₂ := Subtype.ext <| ContinuousLinearMap.ext fun f ↦ by
    ext x
    have hslice : (WithLp.toLp 2 fun y ↦ ((U₂ : Op (α i)) (WithLp.toLp 2 fun z ↦
        f (Function.update (Function.update x i y) i z))) (Function.update x i y i)) =
        (U₂ : Op (α i)) (WithLp.toLp 2 fun y ↦ f (Function.update x i y)) := by
      ext y; simp [Function.update_idem]
    change coordLiftLM i (uLM (U₁ * U₂)) f x =
      (uLM (unitaryOfInnerPres (coordLiftLM i (uLM U₁)) (coordLiftLM_inner i U₁))
        (uLM (unitaryOfInnerPres (coordLiftLM i (uLM U₂)) (coordLiftLM_inner i U₂)) f)) x
    simp only [uLM_apply, coe_unitaryOfInnerPres_apply, coordLiftLM, LinearMap.coe_mk,
      AddHom.coe_mk, hslice]; rfl

/-- Unfolding evaluation of `TauCeti.coordLiftUnitary`. -/
@[simp] theorem coe_coordLiftUnitary_apply
    {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)] (i : ι)
    (U : unitary (EuclideanSpace ℂ (α i) →L[ℂ] EuclideanSpace ℂ (α i)))
    (f : EuclideanSpace ℂ (∀ j, α j)) (x : ∀ j, α j) :
    ((coordLiftUnitary i U :
      EuclideanSpace ℂ (∀ j, α j) →L[ℂ] EuclideanSpace ℂ (∀ j, α j)) f) x =
      ((U : EuclideanSpace ℂ (α i) →L[ℂ] EuclideanSpace ℂ (α i))
        (WithLp.toLp 2 fun y ↦ f (Function.update x i y))) (x i) := by
  simp [coordLiftUnitary, coordLiftLM]

/-- Coordinatewise lifts on distinct coordinates `i ≠ j` commute. -/
theorem coordLiftUnitary_commute
    {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {i j : ι} (hij : i ≠ j)
    (U : unitary (EuclideanSpace ℂ (α i) →L[ℂ] EuclideanSpace ℂ (α i)))
    (V : unitary (EuclideanSpace ℂ (α j) →L[ℂ] EuclideanSpace ℂ (α j))) :
    Commute (coordLiftUnitary i U) (coordLiftUnitary j V) := by
  refine Subtype.ext <| ContinuousLinearMap.ext fun f ↦ ?_; ext x
  change coordLiftLM i (uLM U) (coordLiftLM j (uLM V) f) x =
    coordLiftLM j (uLM V) (coordLiftLM i (uLM U) f) x
  simp_rw [coordLiftLM_apply_eq_sum, Function.update_of_ne hij.symm, Function.update_of_ne hij,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Function.update_comm hij]; ring

private noncomputable def pureTensor {ι : Type*} [Fintype ι] {α : ι → Type*}
    (g : ∀ i, ES (α i)) : ES (∀ i, α i) := WithLp.toLp 2 fun y ↦ ∏ k, g k (y k)

private theorem coordLiftUnitary_pureTensor {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (i : ι) (U : UE (α i)) (g : ∀ j, ES (α j)) :
    (coordLiftUnitary i U : Op (∀ j, α j)) (pureTensor g) =
      pureTensor (Function.update g i ((U : Op (α i)) (g i))) := by
  ext x; rw [coe_coordLiftUnitary_apply]
  have hslice : (WithLp.toLp 2 fun y ↦ pureTensor g (Function.update x i y)) =
      (∏ k ∈ Finset.univ.erase i, g k (x k)) • g i := by
    ext y; simp only [pureTensor, PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (Function.update x i y k))
      (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun k hk ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, pureTensor]
  change (∏ k ∈ Finset.univ.erase i, g k (x k)) * ((U : Op (α i)) (g i)) (x i) =
    ∏ k, Function.update g i ((U : Op (α i)) (g i)) k (x k)
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ Function.update g i ((U : Op (α i)) (g i)) k (x k)) (Finset.mem_univ i),
    Function.update_self, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun k hk ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private theorem noncommProd_coordLiftUnitary_pureTensor {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (U : ∀ i, UE (α i)) (g : ∀ i, ES (α i))
    (x : ∀ i, α i) :
    (((Finset.univ.noncommProd (fun i ↦ coordLiftUnitary i (U i))
      (fun _ _ _ _ hij ↦ coordLiftUnitary_commute hij _ _) : UE (∀ j, α j)) :
      Op (∀ j, α j)) (pureTensor g)) x = ∏ i, (U i : Op (α i)) (g i) (x i) := by
  have hstep : ∀ (s : Finset ι)
      (hs : Set.Pairwise ↑s (Function.onFun Commute fun i ↦ coordLiftUnitary i (U i))),
      ((s.noncommProd (fun i ↦ coordLiftUnitary i (U i)) hs : UE (∀ j, α j)) :
        Op (∀ j, α j)) (pureTensor g) =
        pureTensor fun k ↦ if k ∈ s then (U k : Op (α k)) (g k) else g k := by
    intro s hs; induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ hs ha]
      change (coordLiftUnitary a (U a) : Op (∀ j, α j)) (((s.noncommProd (fun i ↦
        coordLiftUnitary i (U i)) (hs.mono fun _ ↦ Finset.mem_insert_of_mem) : UE (∀ j, α j)) :
          Op (∀ j, α j)) (pureTensor g)) = _
      rw [ih (hs.mono fun _ ↦ Finset.mem_insert_of_mem), coordLiftUnitary_pureTensor]
      congr 1; ext k; by_cases hk : k = a; { subst hk; simp [ha] }; simp [hk, ha]
  rw [hstep Finset.univ (fun _ _ _ _ hij ↦ coordLiftUnitary_commute hij _ _)]; simp [pureTensor]

private noncomputable def euclideanEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    ES α ≃ₗᵢ[ℂ] ES β where
  toFun f := WithLp.toLp 2 fun y ↦ f (e.symm y)
  invFun g := WithLp.toLp 2 fun x ↦ g (e x)
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    simp only [PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Equiv.sum_comp e.symm fun x ↦ ‖f x‖ ^ 2)

@[simp] private theorem euclideanEquiv_apply {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : ES α) (y : β) : euclideanEquiv e f y = f (e.symm y) := rfl

@[simp] private theorem euclideanEquiv_symm_apply {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : ES β) (x : α) : (euclideanEquiv e).symm g x = g (e x) := rfl

private noncomputable def unitaryCongr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    UE α ≃* UE β :=
  let φ := euclideanEquiv e
  let conjLM (U : UE α) : LM β :=
    { toFun := fun f ↦ φ ((U : Op α) (φ.symm f))
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  { toFun := fun U ↦ unitaryOfInnerPres (conjLM U) fun f₁ f₂ ↦ by
      dsimp [conjLM]; rw [φ.inner_map_map, Unitary.inner_map_map, φ.symm.inner_map_map]
    invFun := fun V ↦ unitaryOfInnerPres
      { toFun := fun f ↦ φ.symm ((V : Op β) (φ f))
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
      fun f₁ f₂ ↦ by dsimp; rw [φ.symm.inner_map_map, Unitary.inner_map_map, φ.inner_map_map]
    left_inv := fun U ↦ Subtype.ext <| ContinuousLinearMap.ext fun f ↦ by simp [conjLM]
    right_inv := fun V ↦ Subtype.ext <| ContinuousLinearMap.ext fun f ↦ by simp [conjLM]
    map_mul' := fun U₁ U₂ ↦ Subtype.ext <| ContinuousLinearMap.ext fun f ↦ by simp [conjLM] }

@[simp] private theorem coe_unitaryCongr_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (U : UE α) (f : ES β) (y : β) : ((unitaryCongr e U : Op β) f) y =
      ((U : Op α) (WithLp.toLp 2 fun x ↦ f (e x))) (e.symm y) := by
  change (euclideanEquiv e) ((U : Op α) ((euclideanEquiv e).symm f)) y = _
  rw [euclideanEquiv_apply]; rfl

private noncomputable def zmodPiEquiv (q : ℕ) (hq_sq : Squarefree q) (m : ℕ) :
    (Fin m → ZMod q) ≃ (∀ p : q.primeFactors, Fin m → ZMod (p : ℕ)) where
  toFun x p i := zmodPrimeFactorsEquiv q hq_sq (x i) p
  invFun y i := (zmodPrimeFactorsEquiv q hq_sq).symm (fun p ↦ y p i)
  left_inv x := funext fun i ↦ (zmodPrimeFactorsEquiv q hq_sq).left_inv (x i)
  right_inv y := funext fun p ↦ funext fun i ↦
    congrFun ((zmodPrimeFactorsEquiv q hq_sq).right_inv (fun r ↦ y r i)) p

private theorem odd_primeFactor_ne_two {q : ℕ} (hq_odd : Odd q) (p : q.primeFactors) :
    (p : ℕ) ≠ 2 := fun hp2 ↦
  Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (hp2 ▸ Nat.dvd_of_mem_primeFactors p.2)) hq_odd

/-- The canonical Weil representation `ρ` of `Matrix.symplecticGroup (Fin m) (ZMod q)` on
`EuclideanSpace ℂ (Fin m → ZMod q)` for any odd squarefree `q : ℕ`, constructed as the
CRT-twisted tensor product of dilated mod-`p` Weil representations. -/
noncomputable def weilRep (q : ℕ) [NeZero q] (hq_odd : Odd q) (hq_sq : Squarefree q) (m : ℕ) :
    Matrix.symplecticGroup (Fin m) (ZMod q) →*
      unitary (EuclideanSpace ℂ (Fin m → ZMod q) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod q)) :=
  let compHom (p : q.primeFactors) : Sp m (ZMod q) →* UE (∀ r : q.primeFactors, Vp (r : ℕ) m) :=
    (coordLiftUnitary p).comp <| (modPWeilRep (p : ℕ) (odd_primeFactor_ne_two hq_odd p) m).comp <|
      (symplecticDilate (crtCofactorUnit hq_sq p)⁻¹).toMonoidHom.comp
        (symplecticMapRingHom (crtCast p))
  (unitaryCongr (zmodPiEquiv q hq_sq m).symm).toMonoidHom.comp
    { toFun := fun g ↦ Finset.univ.noncommProd (fun p ↦ compHom p g)
        (fun _ _ _ _ hpr ↦ coordLiftUnitary_commute hpr _ _)
      map_one' := by simp [Finset.noncommProd_eq_pow_card]
      map_mul' := fun g₁ g₂ ↦ by
        simp_rw [map_mul]
        exact Finset.noncommProd_mul_distrib (fun p ↦ compHom p g₁) (fun p ↦ compHom p g₂)
          _ _ fun _ _ _ _ hpr ↦ coordLiftUnitary_commute hpr _ _ }

private theorem weilRep_eq_of_basis_prod (q : ℕ) [NeZero q] (hq_odd : Odd q)
    (hq_sq : Squarefree q) {m : ℕ} (g : Sp m (ZMod q)) (ξp : q.primeFactors → ℂ)
    (hξp : ∀ p, ‖ξp p‖ = 1) (Tp : ∀ p : q.primeFactors, Vp (p : ℕ) m → Vp (p : ℕ) m → ℂ)
    (hmod : ∀ p : q.primeFactors,
      ∀ (gp : Sp m (ZMod (p : ℕ))) (f : Ep (p : ℕ) m) (y : Vp (p : ℕ) m),
      gp = symplecticDilate (crtCofactorUnit hq_sq p)⁻¹ (symplecticMapRingHom (crtCast p) g) →
        ((modPWeilRep (p : ℕ) (odd_primeFactor_ne_two hq_odd p) m gp : Op (Vp (p : ℕ) m)) f) y =
          ξp p * ∑ u, f u * Tp p y u)
    (T : (Fin m → ZMod q) → (Fin m → ZMod q) → ℂ)
    (hT : ∀ x x₀ : Fin m → ZMod q,
      ∏ p : q.primeFactors,
        Tp p (zmodPiEquiv q hq_sq m x p) (zmodPiEquiv q hq_sq m x₀ p) = T x x₀) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : ES (Fin m → ZMod q)) (x : Fin m → ZMod q),
      ((weilRep q hq_odd hq_sq m g : Op (Fin m → ZMod q)) f) x =
        ξ * ∑ x₀ : Fin m → ZMod q, f x₀ * T x x₀ := by
  classical
  refine ⟨∏ p : q.primeFactors, ξp p, by simp [norm_prod, hξp], fun f x ↦ ?_⟩
  let e := zmodPiEquiv q hq_sq m; let b := EuclideanSpace.basisFun (Fin m → ZMod q) ℂ
  have hf_exp : f = ∑ x₀ : Fin m → ZMod q, f x₀ • b x₀ := by
    simpa [b, EuclideanSpace.basisFun_repr] using (b.sum_repr f).symm
  have hsum_apply (h : (Fin m → ZMod q) → ES (Fin m → ZMod q)) : (∑ x₀, h x₀) x = ∑ x₀, h x₀ x := by
    simp [Finset.sum_apply]
  change (weilRep q hq_odd hq_sq m g : Op (Fin m → ZMod q)) f x = _
  conv_lhs => rw [hf_exp, map_sum, hsum_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_left_comm]; congr 1
  simp only [weilRep, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    coe_unitaryCongr_apply, Equiv.symm_symm, MonoidHom.coe_mk, OneHom.coe_mk]
  have hpure : (WithLp.toLp 2 fun y : ∀ p : q.primeFactors, Vp (p : ℕ) m ↦ b x₀ (e.symm y)) =
      pureTensor fun p : q.primeFactors ↦ EuclideanSpace.basisFun (Vp (p : ℕ) m) ℂ (e x₀ p) := by
    ext y; simp only [pureTensor, b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases hy : e.symm y = x₀
    · rw [e.symm_apply_eq.mp hy]; simp
    · obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp fun h ↦ hy (e.symm_apply_eq.mpr h)
      simp only [hy, ite_false]
      exact (Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])).symm
  rw [hpure, noncommProd_coordLiftUnitary_pureTensor]
  have hfac (p : q.primeFactors) :
      ((modPWeilRep (p : ℕ) (odd_primeFactor_ne_two hq_odd p) m
        (symplecticDilate (crtCofactorUnit hq_sq p)⁻¹ (symplecticMapRingHom (crtCast p) g)) :
          Op (Vp (p : ℕ) m))
          (EuclideanSpace.basisFun (Vp (p : ℕ) m) ℂ (e x₀ p)) (e x p)) =
        ξp p * Tp p (e x p) (e x₀ p) := by
    rw [hmod p _ _ _ rfl]
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.prod_congr rfl fun p _ ↦ hfac p, Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (hT x x₀)

/-- Action of `weilRep` on block-diagonal matrices `s(E)`:
`ρ(s(E)) f x = ξ * f(E⁻¹ x)` for a unit complex scalar `ξ`. -/
theorem weilRep_symplecticBlockDiag (q : ℕ) [NeZero q] (hq_odd : Odd q) (hq_sq : Squarefree q)
    {m : ℕ} (E : GL (Fin m) (ZMod q)) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : EuclideanSpace ℂ (Fin m → ZMod q)) (x : Fin m → ZMod q),
      ((weilRep q hq_odd hq_sq m (symplecticBlockDiag E) :
        EuclideanSpace ℂ (Fin m → ZMod q) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod q)) f) x =
        ξ * f (((E⁻¹ : GL (Fin m) (ZMod q)) : Matrix (Fin m) (Fin m) (ZMod q)) *ᵥ x) := by
  classical
  let Emi : Matrix (Fin m) (Fin m) (ZMod q) := (E⁻¹ : GL (Fin m) (ZMod q))
  let Ep (p : q.primeFactors) : GL (Fin m) (ZMod (p : ℕ)) :=
    Units.map (RingHom.mapMatrix (crtCast p)).toMonoidHom E
  choose ξp hξp hspec using fun p : q.primeFactors ↦
    modPWeilRep_symplecticBlockDiag (m := m) (odd_primeFactor_ne_two hq_odd p) (Ep p)
  let Tp (p : q.primeFactors) (y u : Vp (p : ℕ) m) : ℂ :=
    if (((Ep p)⁻¹ : GL (Fin m) (ZMod (p : ℕ))) : Matrix _ _ _) *ᵥ y = u then 1 else 0
  let T (x x₀ : Fin m → ZMod q) : ℂ := if Emi *ᵥ x = x₀ then 1 else 0
  obtain ⟨ξ, hξ, hact⟩ := weilRep_eq_of_basis_prod q hq_odd hq_sq (symplecticBlockDiag E)
      ξp hξp Tp (fun p gp f y hgp ↦ by
    have hmap : symplecticMapRingHom (crtCast p) (symplecticBlockDiag E) =
        symplecticBlockDiag (Ep p) := Subtype.ext <| by
      rw [coe_symplecticMapRingHom, coe_symplecticBlockDiag, coe_symplecticBlockDiag,
        Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]; congr 1
    have hgp' : gp = symplecticBlockDiag (Ep p) := by
      rw [hgp, hmap, symplecticDilate_symplecticBlockDiag]
    rw [hgp', hspec p f y, Finset.sum_eq_single ((((Ep p)⁻¹ : GL _ _) : Matrix _ _ _) *ᵥ y)]
    · simp [Tp]
    · intro u _ hu; dsimp [Tp]; split_ifs with h <;> [exact absurd h.symm hu; simp]
    · simp) T fun x x₀ ↦ by
    have heq : (∀ p : q.primeFactors, (((Ep p)⁻¹ : GL (Fin m) (ZMod (p : ℕ))) : Matrix _ _ _) *ᵥ
        (zmodPiEquiv q hq_sq m x p) = zmodPiEquiv q hq_sq m x₀ p) ↔ Emi *ᵥ x = x₀ := by
      have hcomp (p : q.primeFactors) (i : Fin m) :
          ((((Ep p)⁻¹ : GL (Fin m) (ZMod (p : ℕ))) : Matrix _ _ _) *ᵥ
            (zmodPiEquiv q hq_sq m x p)) i = crtCast p ((Emi *ᵥ x) i) := by
        simp [zmodPiEquiv, Ep, Emi, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
          Matrix.map_apply, map_sum, map_mul, zmodPrimeFactorsEquiv_apply]
      refine ⟨fun h ↦ funext fun i ↦ (zmodPrimeFactorsEquiv q hq_sq).injective (funext fun p ↦ ?_),
        fun h p ↦ funext fun i ↦ by
          rw [hcomp p i, h, zmodPiEquiv, Equiv.coe_fn_mk, zmodPrimeFactorsEquiv_apply]⟩
      rw [zmodPrimeFactorsEquiv_apply, ← hcomp p i, congrFun (h p) i]
      simp [zmodPiEquiv, zmodPrimeFactorsEquiv_apply]
    by_cases h : Emi *ᵥ x = x₀
    · simp only [T, h, ite_true]
      exact Finset.prod_eq_one fun p _ ↦ by
        dsimp [Tp]; split_ifs with h' <;> [rfl; exact absurd (heq.mpr h p) h']
    · obtain ⟨p₀, hp₀⟩ := not_forall.mp fun hall ↦ h (heq.mp hall)
      simp only [T, h, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by
        simp only [Tp, ite_eq_right_iff, one_ne_zero, imp_false]; exact hp₀)
  exact ⟨ξ, hξ, fun f x ↦ by simpa [T, Emi] using hact f x⟩

/-- Action of `weilRep` on the standard symplectic form matrix `J = fromBlocks 0 1 (-1) 0`:
`ρ(J) f x = ξ * (q : ℝ)^(-(m : ℝ) / 2) * ∑ y, f y * e_q(x ⬝ᵥ y)`. -/
theorem weilRep_symplecticJGreen (q : ℕ) [NeZero q] (hq_odd : Odd q) (hq_sq : Squarefree q)
    (m : ℕ) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : EuclideanSpace ℂ (Fin m → ZMod q)) (x : Fin m → ZMod q),
      ((weilRep q hq_odd hq_sq m (symplecticJGreen m (ZMod q)) :
        EuclideanSpace ℂ (Fin m → ZMod q) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod q)) f) x =
        ξ * (((q : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ∑ y : Fin m → ZMod q, f y * ZMod.stdAddChar (x ⬝ᵥ y) := by
  classical
  let rp (p : q.primeFactors) := (crtCofactorUnit hq_sq p)⁻¹
  choose ξ₁ hξ₁ hact₁ using fun p : q.primeFactors ↦
    modPWeilRep_symplecticBlockDiag (m := m) (odd_primeFactor_ne_two hq_odd p)
      ((rp p)⁻¹ • (1 : GL (Fin m) (ZMod (p : ℕ))))
  choose ξ₂ hξ₂ hact₂ using fun p : q.primeFactors ↦
    modPWeilRep_symplecticJGreen (m := m) (odd_primeFactor_ne_two hq_odd p)
  let ξp (p : q.primeFactors) := ξ₁ p * ξ₂ p
  let Tp (p : q.primeFactors) (y u : Vp (p : ℕ) m) : ℂ := (((p : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
    (ZMod.stdAddChar (((rp p : (ZMod (p : ℕ))ˣ) : ZMod (p : ℕ)) * (y ⬝ᵥ u)) : ℂ)
  let T (x x₀ : Fin m → ZMod q) : ℂ :=
    (((q : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (ZMod.stdAddChar (x ⬝ᵥ x₀) : ℂ)
  obtain ⟨ξ, hξ, hact⟩ := weilRep_eq_of_basis_prod q hq_odd hq_sq (symplecticJGreen m (ZMod q))
      ξp (fun p ↦ by simp [ξp, hξ₁ p, hξ₂ p]) Tp (fun p gp f y hgp ↦ by
    have hmap : symplecticMapRingHom (crtCast p) (symplecticJGreen m (ZMod q)) =
        symplecticJGreen m (ZMod (p : ℕ)) := Subtype.ext <| by
      rw [coe_symplecticMapRingHom, coe_symplecticJGreen, coe_symplecticJGreen,
        Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _)
          (map_one _), Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _)]
    rw [show gp = symplecticBlockDiag ((rp p)⁻¹ • (1 : GL _ _)) * symplecticJGreen m (ZMod (p : ℕ))
      by rw [hgp, hmap, symplecticDilate_symplecticJGreen (rp p)], map_mul]
    change ((modPWeilRep (p : ℕ) (odd_primeFactor_ne_two hq_odd p) m _ : Op (Vp (p : ℕ) m))
      ((modPWeilRep (p : ℕ) (odd_primeFactor_ne_two hq_odd p) m _ : Op (Vp (p : ℕ) m)) f)) y = _
    rw [hact₁ p _ y]
    simp_rw [hact₂ p f, show (((((rp p)⁻¹ • (1 : GL (Fin m) (ZMod (p : ℕ))))⁻¹ :
      GL (Fin m) (ZMod (p : ℕ))) : Matrix (Fin m) (Fin m) (ZMod (p : ℕ))) *ᵥ y) =
        (rp p : ZMod (p : ℕ)) • y by ext i; simp [Units.smul_def, Matrix.smul_one_eq_diagonal]]
    simp only [smul_dotProduct, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only [ξp, Tp]; ring) T fun x x₀ ↦ by
    simp only [Tp, T, Finset.prod_mul_distrib]
    have hprod_s (s : Finset q.primeFactors) :
        ∏ p ∈ s, (p : ℝ) ^ (-(m : ℝ) / 2) = (∏ p ∈ s, (p : ℝ)) ^ (-(m : ℝ) / 2) := by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
          Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
    have hprod_r : ∏ p : q.primeFactors, (((p : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) =
        (((q : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_prod, hprod_s]; congr 2
      exact_mod_cast (Finset.prod_coe_sort q.primeFactors (fun p ↦ p)).trans
        (Nat.prod_primeFactors_of_squarefree hq_sq)
    have hdot (p : q.primeFactors) : (zmodPiEquiv q hq_sq m x p) ⬝ᵥ (zmodPiEquiv q hq_sq m x₀ p) =
        zmodPrimeFactorsEquiv q hq_sq (x ⬝ᵥ x₀) p := by
      simp [zmodPiEquiv, dotProduct, map_sum, map_mul]
    simp_rw [hdot]; rw [hprod_r, stdAddChar_eq_prod_primeFactors hq_sq (x ⬝ᵥ x₀)]
  refine ⟨ξ, hξ, fun f x ↦ ?_⟩; rw [hact f x, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [T]; ring

/-- Expectation-normalized `m = 4` specialization of `TauCeti.weilRep_symplecticJGreen`:
`ρ(J) f x = ξ * q^2 * |Fin 4 → ZMod q|⁻¹ * ∑ y, f y * e_q(x ⬝ᵥ y)`. -/
theorem weilRep_symplecticJGreen_four (q : ℕ) [NeZero q] (hq_odd : Odd q) (hq_sq : Squarefree q) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : EuclideanSpace ℂ (Fin 4 → ZMod q)) (x : Fin 4 → ZMod q),
      ((weilRep q hq_odd hq_sq 4 (symplecticJGreen 4 (ZMod q)) :
        EuclideanSpace ℂ (Fin 4 → ZMod q) →L[ℂ] EuclideanSpace ℂ (Fin 4 → ZMod q)) f) x =
        ξ * (q : ℂ) ^ 2 * ((Fintype.card (Fin 4 → ZMod q) : ℂ)⁻¹ *
          ∑ y : Fin 4 → ZMod q, f y * ZMod.stdAddChar (x ⬝ᵥ y)) := by
  obtain ⟨ξ, hξ, hact⟩ := weilRep_symplecticJGreen q hq_odd hq_sq 4; refine ⟨ξ, hξ, fun f x ↦ ?_⟩
  have hsc : (((q : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
      (q : ℂ) ^ 2 * (Fintype.card (Fin 4 → ZMod q) : ℂ)⁻¹ := by
    have hcard : (Fintype.card (Fin 4 → ZMod q) : ℂ) = (q : ℂ) ^ 4 := by simp [ZMod.card]
    rw [hcard, show -((4 : ℕ) : ℝ) / 2 = (-2 : ℤ) by norm_num, Real.rpow_intCast, _root_.zpow_neg]
    push_cast; field_simp [Nat.cast_ne_zero.mpr hq_odd.pos.ne']
  rw [hact f x, hsc]; ring

/-- Action of `weilRep` on lower unitriangular matrices `l(W)` (`W` symmetric):
`ρ(l(W)) f x = ξ * e_q(-2⁻¹ * (x ⬝ᵥ W *ᵥ x)) * f x`. -/
theorem weilRep_symplecticLowerTransvection (q : ℕ) [NeZero q] (hq_odd : Odd q)
    (hq_sq : Squarefree q) {m : ℕ} (W : Matrix (Fin m) (Fin m) (ZMod q)) (hW : W.IsSymm) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : EuclideanSpace ℂ (Fin m → ZMod q)) (x : Fin m → ZMod q),
      ((weilRep q hq_odd hq_sq m (symplecticLowerTransvection W hW) :
        EuclideanSpace ℂ (Fin m → ZMod q) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod q)) f) x =
        ξ * ZMod.stdAddChar (-(2 : ZMod q)⁻¹ * (x ⬝ᵥ (W *ᵥ x))) * f x := by
  classical
  let rp (p : q.primeFactors) := (crtCofactorUnit hq_sq p)⁻¹
  let Wp (p : q.primeFactors) : Matrix (Fin m) (Fin m) (ZMod (p : ℕ)) :=
    (rp p : ZMod (p : ℕ)) • W.map (crtCast p)
  have hWp (p : q.primeFactors) : (Wp p).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, ← Matrix.transpose_map, hW.eq]
  choose ξp hξp hspec using fun p : q.primeFactors ↦
    modPWeilRep_symplecticLowerTransvection (m := m)
      (odd_primeFactor_ne_two hq_odd p) (Wp p) (hWp p)
  let Tp (p : q.primeFactors) (y u : Vp (p : ℕ) m) : ℂ :=
    if y = u then (ZMod.stdAddChar (-(2 : ZMod (p : ℕ))⁻¹ * (y ⬝ᵥ (Wp p *ᵥ y))) : ℂ) else 0
  let T (x x₀ : Fin m → ZMod q) : ℂ :=
    if x = x₀ then (ZMod.stdAddChar (-(2 : ZMod q)⁻¹ * (x ⬝ᵥ (W *ᵥ x))) : ℂ) else 0
  obtain ⟨ξ, hξ, hact⟩ := weilRep_eq_of_basis_prod q hq_odd hq_sq (symplecticLowerTransvection W hW)
      ξp hξp Tp (fun p gp f y hgp ↦ by
    have hWmap : (W.map (crtCast p)).IsSymm := by rw [Matrix.IsSymm, ← Matrix.transpose_map, hW.eq]
    have hmap : symplecticMapRingHom (crtCast p) (symplecticLowerTransvection W hW) =
        symplecticLowerTransvection (W.map (crtCast p)) hWmap := Subtype.ext <| by
      rw [coe_symplecticMapRingHom, coe_symplecticLowerTransvection,
        coe_symplecticLowerTransvection, Matrix.fromBlocks_map,
        Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]
    rw [show gp = symplecticLowerTransvection (Wp p) (hWp p) from by
        rw [hgp, hmap, symplecticDilate_symplecticLowerTransvection],
      hspec p f y, Finset.sum_eq_single y]
    · simp only [Tp, ite_true]; ring
    · intro u _ hu; simp [Tp, hu.symm]
    · simp) T fun x x₀ ↦ by
    by_cases h : x = x₀
    · subst h
      have hpi2 (p : q.primeFactors) : crtCast p (2 : ZMod q)⁻¹ = (2 : ZMod (p : ℕ))⁻¹ :=
        eq_inv_of_mul_eq_one_right <| by
          simpa [map_mul, map_ofNat, map_one] using congrArg (crtCast p) (ZMod.mul_inv_of_unit 2
            ((ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hq_odd)))
      have hchar (p : q.primeFactors) : -(2 : ZMod (p : ℕ))⁻¹ * (zmodPiEquiv q hq_sq m x p ⬝ᵥ
          (Wp p *ᵥ zmodPiEquiv q hq_sq m x p)) = (rp p : ZMod (p : ℕ)) *
            zmodPrimeFactorsEquiv q hq_sq (-(2 : ZMod q)⁻¹ * (x ⬝ᵥ (W *ᵥ x))) p := by
        rw [zmodPrimeFactorsEquiv_apply, map_mul, map_neg, hpi2 p]
        simp only [Wp, zmodPiEquiv, Equiv.coe_fn_mk, zmodPrimeFactorsEquiv_apply, dotProduct,
          Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_sum, map_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
      simp only [T, Tp, ite_true]; simp_rw [hchar]
      exact (stdAddChar_eq_prod_primeFactors hq_sq (-(2 : ZMod q)⁻¹ * (x ⬝ᵥ (W *ᵥ x)))).symm
    · obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp fun heq ↦ h ((zmodPiEquiv q hq_sq m).injective heq)
      simp only [T, Tp, h, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])
  exact ⟨ξ, hξ, fun f x ↦ by simpa [T, mul_comm, mul_left_comm, mul_assoc] using hact f x⟩

end SquarefreeWeil

/-! ### Dimension lower bound for invariant subspaces of product representations -/

section ProductRepDimBound

private theorem orthogonal_inv_of_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : unitary (E →L[ℂ] E)) (V : Submodule ℂ E)
    (hV : ∀ v ∈ V, (U : E →L[ℂ] E) v ∈ V) : ∀ z ∈ Vᗮ, (U : E →L[ℂ] E) z ∈ Vᗮ := by
  have hsurj : Function.Surjective ((U : E →L[ℂ] E).toLinearMap.restrict hV) :=
    LinearMap.injective_iff_surjective.mp fun _ _ h ↦
      Subtype.ext ((Unitary.linearIsometryEquiv U).injective (congrArg Subtype.val h))
  intro z hz v hv; obtain ⟨v', hv'⟩ := hsurj ⟨v, hv⟩
  have hv_eq : v = (U : E →L[ℂ] E) v'.1 := (congrArg Subtype.val hv').symm
  rw [hv_eq, Unitary.inner_map_map]; exact hz v'.1 v'.2

private theorem starProjection_comm_of_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (U : unitary (E →L[ℂ] E))
    (V : Submodule ℂ E) (hV : ∀ v ∈ V, (U : E →L[ℂ] E) v ∈ V) (x : E) :
    V.starProjection ((U : E →L[ℂ] E) x) = (U : E →L[ℂ] E) (V.starProjection x) :=
  V.eq_starProjection_of_mem_orthogonal' (hV _ (V.starProjection_apply_mem x))
    (orthogonal_inv_of_unitary U V hV _ (V.sub_starProjection_mem_orthogonal x))
    (by rw [← map_add, add_sub_cancel])

private noncomputable def liftLeftUnitary {α β : Type*} [Fintype α] [Fintype β] (U : UE α) :
    UE (α × β) :=
  let L : LM (α × β) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun (a, b) ↦
        ((U : Op α) (WithLp.toLp 2 fun a' ↦ f (a', b))) a
      map_add' := fun f₁ f₂ ↦ by
        ext ⟨a, b⟩; change ((U : Op α) ((WithLp.toLp 2 fun a' ↦ f₁ (a', b)) +
          (WithLp.toLp 2 fun a' ↦ f₂ (a', b)))) a = _; rw [map_add]; rfl
      map_smul' := fun c f ↦ by
        ext ⟨a, b⟩; change ((U : Op α) (c • (WithLp.toLp 2 fun a' ↦ f (a', b)))) a = _
        rw [map_smul]; rfl }
  unitaryOfInnerPres L fun f₁ f₂ ↦ by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
      Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simpa only [PiLp.inner_apply, RCLike.inner_apply] using Unitary.inner_map_map U
        (WithLp.toLp 2 fun a' ↦ f₁ (a', b)) (WithLp.toLp 2 fun a' ↦ f₂ (a', b))

private noncomputable def liftRightUnitary {α β : Type*} [Fintype α] [Fintype β] :
    UE β →* UE (α × β) :=
  let mkL (U : UE β) : LM (α × β) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun (a, b) ↦
        ((U : Op β) (WithLp.toLp 2 fun b' ↦ f (a, b'))) b
      map_add' := fun f₁ f₂ ↦ by
        ext ⟨a, b⟩; change ((U : Op β) ((WithLp.toLp 2 fun b' ↦ f₁ (a, b')) +
          (WithLp.toLp 2 fun b' ↦ f₂ (a, b')))) b = _; rw [map_add]; rfl
      map_smul' := fun c f ↦ by
        ext ⟨a, b⟩; change ((U : Op β) (c • (WithLp.toLp 2 fun b' ↦ f (a, b')))) b = _
        rw [map_smul]; rfl }
  let mkInner (U : UE β) (f₁ f₂ : ES (α × β)) : ⟪mkL U f₁, mkL U f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ := by
    simp only [mkL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simpa only [PiLp.inner_apply, RCLike.inner_apply] using Unitary.inner_map_map U
        (WithLp.toLp 2 fun b' ↦ f₁ (a, b')) (WithLp.toLp 2 fun b' ↦ f₂ (a, b'))
  { toFun := fun U ↦ unitaryOfInnerPres (mkL U) (mkInner U)
    map_one' := Subtype.ext <| ContinuousLinearMap.ext fun f ↦ by ext ⟨a, b⟩; rfl
    map_mul' := fun U₁ U₂ ↦ Subtype.ext <| ContinuousLinearMap.ext fun f ↦ by ext ⟨a, b⟩; rfl }

private theorem schur_scalar_of_minimal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {G : Type*} [Group G] (ρ : G →* unitary (E →L[ℂ] E))
    (M : Submodule ℂ E) (hM_ne : M ≠ ⊥) (hM_inv : ∀ g, ∀ u ∈ M, (ρ g : E →L[ℂ] E) u ∈ M)
    (hM_min : ∀ N : Submodule ℂ E, N ≤ M → N ≠ ⊥ →
      (∀ g, ∀ u ∈ N, (ρ g : E →L[ℂ] E) u ∈ N) → N = M) (Ψ : M →ₗ[ℂ] M)
    (hΨ_eq : ∀ g (u : M), Ψ ⟨(ρ g : E →L[ℂ] E) u.1, hM_inv g u.1 u.2⟩ =
      ⟨(ρ g : E →L[ℂ] E) (Ψ u).1, hM_inv g (Ψ u).1 (Ψ u).2⟩) :
    ∃ c : ℂ, Ψ = c • LinearMap.id := by
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM_ne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Ψ
  let K : Submodule ℂ E := (Module.End.eigenspace Ψ μ).map M.subtype
  have hK_ne : K ≠ ⊥ := by
    obtain ⟨v, hvm, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hμ)
    exact (Submodule.ne_bot_iff _).mpr ⟨v.1, ⟨v, hvm, rfl⟩, fun h0 ↦ hv0 (Subtype.ext h0)⟩
  have hK_inv : ∀ g, ∀ x ∈ K, (ρ g : E →L[ℂ] E) x ∈ K := fun g x ⟨u, hu, hux⟩ ↦ by
    refine ⟨⟨(ρ g : E →L[ℂ] E) u.1, hM_inv g u.1 u.2⟩, ?_, congrArg (ρ g : E →L[ℂ] E) hux⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hu ⊢
    rw [hΨ_eq g u, hu]; exact Subtype.ext (map_smul (ρ g : E →L[ℂ] E) μ u.1)
  have hK_eq : K = M := hM_min K (fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.2) hK_ne hK_inv
  refine ⟨μ, LinearMap.ext fun u ↦ ?_⟩
  obtain ⟨v, hv, hvu⟩ := show u.1 ∈ K by rw [hK_eq]; exact u.2
  rw [← Subtype.ext hvu]; exact Module.End.mem_eigenspace_iff.mp hv

private theorem linIndep_sum_injective_of_minimal
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] {G : Type*} [Group G]
    (ρE : G →* unitary (E →L[ℂ] E)) (ρF : G → (F →ₗ[ℂ] F))
    (MA : Submodule ℂ E) (hMA_ne : MA ≠ ⊥)
    (hMA_inv : ∀ g, ∀ u ∈ MA, (ρE g : E →L[ℂ] E) u ∈ MA)
    (hMA_min : ∀ N ≤ MA, N ≠ ⊥ → (∀ g, ∀ u ∈ N, (ρE g : E →L[ℂ] E) u ∈ N) → N = MA)
    (V : Submodule ℂ F) (hV_inv : ∀ g, ∀ v ∈ V, ρF g v ∈ V)
    {r : ℕ} (S : Fin r → (MA →ₗ[ℂ] V)) (hS_li : LinearIndependent ℂ S)
    (hS_eq : ∀ j g (u : MA), S j ⟨(ρE g : E →L[ℂ] E) u.1, hMA_inv g u.1 u.2⟩ =
      ⟨ρF g (S j u).1, hV_inv g (S j u).1 (S j u).2⟩) :
    ∀ s : Finset (Fin r), Function.Injective (({
      toFun := fun u : s → MA ↦ ∑ j : s, S j.1 (u j)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] } : (s → MA) →ₗ[ℂ] V)) := by
  classical
  let Φ (s : Finset (Fin r)) : (s → MA) →ₗ[ℂ] V :=
    { toFun := fun u ↦ ∑ j : s, S j.1 (u j)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  have hΦ_eq (s : Finset (Fin r)) (g : G) (u : s → MA) :
      Φ s (fun j ↦ ⟨(ρE g : E →L[ℂ] E) (u j).1, hMA_inv g (u j).1 (u j).2⟩) =
        ⟨ρF g (Φ s u).1, hV_inv g (Φ s u).1 (Φ s u).2⟩ := Subtype.ext <| by
    change (↑(∑ j : s, S j.1 ⟨(ρE g : E →L[ℂ] E) (u j).1, hMA_inv g (u j).1 (u j).2⟩) : F) =
      ρF g ↑(∑ j : s, S j.1 (u j))
    rw [Submodule.coe_sum, Submodule.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg Subtype.val (hS_eq j.1 g (u j))
  intro s; induction s using Finset.induction with
  | empty => intro u₁ u₂ _; ext ⟨j, hj⟩; exact (Finset.notMem_empty j hj).elim
  | @insert a s ha ih =>
    rw [injective_iff_map_eq_zero]; intro u hu
    let ua : MA := u ⟨a, Finset.mem_insert_self a s⟩
    let u' : s → MA := fun j ↦ u ⟨j.1, Finset.mem_insert_of_mem j.2⟩
    have hsplit : Φ (insert a s) u = S a ua + Φ s u' := by
      let f (j : Fin r) : V := if hj : j ∈ insert a s then S j (u ⟨j, hj⟩) else 0
      have h1 : Φ (insert a s) u = ∑ j ∈ insert a s, f j :=
        (Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [f]; split_ifs with h <;> [rfl; exact absurd j.2 h]).trans
          (Finset.sum_coe_sort (insert a s) f)
      have h2 : Φ s u' = ∑ j ∈ s, f j :=
        (Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [f]
          split_ifs with h <;> [rfl; exact absurd (Finset.mem_insert_of_mem j.2) h]).trans
          (Finset.sum_coe_sort s f)
      rw [h1, h2, Finset.sum_insert ha]; simp [f, ua]
    have hua : ua = 0 := by
      by_contra hua_ne; let R := LinearMap.range (Φ s)
      have hR_inv : ∀ g, ∀ v ∈ R, (⟨ρF g v.1, hV_inv g v.1 v.2⟩ : V) ∈ R := by
        rintro g _ ⟨w, rfl⟩
        exact ⟨fun j ↦ ⟨(ρE g : E →L[ℂ] E) (w j).1, hMA_inv g (w j).1 (w j).2⟩, hΦ_eq s g w⟩
      let N : Submodule ℂ E := (R.comap (S a)).map MA.subtype
      have hua_mem : ua ∈ R.comap (S a) :=
        ⟨-u', by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm, ← hsplit, hu]⟩
      have hN_ne : N ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
        ⟨ua.1, ⟨ua, hua_mem, rfl⟩, fun h0 ↦ hua_ne (Subtype.ext h0)⟩
      have hN_inv : ∀ g, ∀ x ∈ N, (ρE g : E →L[ℂ] E) x ∈ N := fun g x ⟨v, hv, hvx⟩ ↦ by
        refine ⟨⟨(ρE g : E →L[ℂ] E) v.1, hMA_inv g v.1 v.2⟩, ?_, by rw [← hvx]; rfl⟩
        change S a ⟨(ρE g : E →L[ℂ] E) v.1, _⟩ ∈ R; rw [hS_eq a g v]; exact hR_inv g (S a v) hv
      have hN_eq : N = MA := hMA_min N (fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2) hN_ne hN_inv
      have hSa_range : ∀ v : MA, S a v ∈ R := fun v ↦ by
        obtain ⟨w, hw, hwv⟩ := show v.1 ∈ N by rw [hN_eq]; exact v.2
        exact (Subtype.ext hwv).symm ▸ hw
      let eΦ : (s → MA) ≃ₗ[ℂ] R := LinearEquiv.ofInjective (Φ s) ih
      let Ψ : MA →ₗ[ℂ] (s → MA) := eΦ.symm.toLinearMap ∘ₗ (S a).codRestrict R hSa_range
      have hΦΨ (v : MA) : Φ s (Ψ v) = S a v :=
        congrArg Subtype.val (eΦ.apply_symm_apply ⟨S a v, hSa_range v⟩)
      have hΨ_eq (g : G) (v : MA) : Ψ ⟨(ρE g : E →L[ℂ] E) v.1, hMA_inv g v.1 v.2⟩ =
          fun j ↦ ⟨(ρE g : E →L[ℂ] E) (Ψ v j).1, hMA_inv g (Ψ v j).1 (Ψ v j).2⟩ := by
        apply ih; rw [hΦΨ, hΦ_eq s g (Ψ v), hΦΨ, hS_eq a g v]
      choose c hc using fun j : s ↦ schur_scalar_of_minimal ρE MA hMA_ne hMA_inv hMA_min
        ((LinearMap.proj j : (s → MA) →ₗ[ℂ] MA) ∘ₗ Ψ) fun g v ↦ congrFun (hΨ_eq g v) j
      let d : Fin r → ℂ := fun j ↦ if j = a then 1 else if hj : j ∈ s then -c ⟨j, hj⟩ else 0
      have hd_sum : ∑ j : Fin r, d j • S j = 0 := by
        ext v; simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
        have hSa_sum : S a v = ∑ j : s, c j • S j.1 v := by
          rw [← hΦΨ v]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := LinearMap.congr_fun (hc j) v
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply,
            LinearMap.id_apply] at hj; rw [hj, map_smul]
        have hsub : ∑ j : Fin r, d j • S j v = ∑ j ∈ insert a s, d j • S j v :=
          (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
            simp [d, show j ≠ a from fun h ↦ hj (h ▸ Finset.mem_insert_self a s),
              show j ∉ s from fun h ↦ hj (Finset.mem_insert_of_mem h)]).symm
        rw [hsub, Finset.sum_insert ha, show d a = 1 by simp [d], one_smul]
        have hs_sum : ∑ j ∈ s, d j • S j v = -∑ j : s, c j • S j.1 v := by
          rw [← Finset.sum_coe_sort s (fun j ↦ d j • S j v), ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp [d, show j.1 ≠ a from fun h ↦ ha (h ▸ j.2), j.2, neg_smul]
        rw [hs_sum, hSa_sum, add_neg_cancel]
      exact (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa [d] using Fintype.linearIndependent_iff.mp hS_li d hd_sum a)
    have hu' : u' = 0 := ih (by simpa [Φ, hua] using hsplit.symm.trans hu)
    funext ⟨j, hj⟩; apply Subtype.ext; by_cases hja : j = a
    · subst hja; exact congrArg Subtype.val hua
    · exact congrArg Subtype.val (congrFun hu' ⟨j, (Finset.mem_insert.mp hj).resolve_left hja⟩)

private theorem finrank_le_of_isInvariant_prod
    {α β GA GB : Type*} [Fintype α] [Fintype β] [Group GA] [Group GB]
    (ρA : GA →* UE α) (ρB : GB →* UE β) (dA dB : ℕ)
    (hdA : ∀ M : Submodule ℂ (ES α), M ≠ ⊥ → (∀ g, ∀ u ∈ M, (ρA g : Op α) u ∈ M) →
      dA ≤ Module.finrank ℂ M)
    (hdB : ∀ M : Submodule ℂ (ES β), M ≠ ⊥ → (∀ h, ∀ w ∈ M, (ρB h : Op β) w ∈ M) →
      dB ≤ Module.finrank ℂ M)
    (V : Submodule ℂ (ES (α × β))) (hV_ne : V ≠ ⊥)
    (hVA : ∀ g, ∀ v ∈ V, (liftLeftUnitary (β := β) (ρA g) : Op (α × β)) v ∈ V)
    (hVB : ∀ h, ∀ v ∈ V, (liftRightUnitary (α := α) (ρB h) : Op (α × β)) v ∈ V) :
    dA * dB ≤ Module.finrank ℂ V := by
  classical
  let sliceA (v : ES (α × β)) (b : β) : ES α := WithLp.toLp 2 fun a ↦ v (a, b)
  let SA : Submodule ℂ (ES α) := Submodule.span ℂ { u | ∃ v ∈ V, ∃ b : β, sliceA v b = u }
  have hSA_ne : SA ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hV_ne
    obtain ⟨⟨a, b⟩, hab⟩ : ∃ p : α × β, v p ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (by ext p; exact h p)
    exact (Submodule.ne_bot_iff _).mpr ⟨sliceA v b, Submodule.subset_span ⟨v, hv, b, rfl⟩,
      fun hz ↦ hab (congrArg (fun f : ES α ↦ f a) hz)⟩
  have hSA_inv : ∀ g, ∀ u ∈ SA, (ρA g : Op α) u ∈ SA := fun g u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ hx => obtain ⟨v, hv, b, rfl⟩ := hx; exact Submodule.subset_span ⟨_, hVA g v hv, b, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact SA.add_mem hx hy
    | smul c _ _ hx => rw [map_smul]; exact SA.smul_mem c hx
  let P (M : Submodule ℂ (ES α)) : Prop := M ≤ SA ∧ M ≠ ⊥ ∧ ∀ g, ∀ u ∈ M, (ρA g : Op α) u ∈ M
  have hP_ex : ∃ n : ℕ, ∃ M : Submodule ℂ (ES α), P M ∧ Module.finrank ℂ M = n :=
    ⟨Module.finrank ℂ SA, SA, ⟨le_rfl, hSA_ne, hSA_inv⟩, rfl⟩
  obtain ⟨MA, ⟨hMA_le, hMA_ne, hMA_inv⟩, hMA_fin⟩ := Nat.find_spec hP_ex
  have hMA_min : ∀ N : Submodule ℂ (ES α), N ≤ MA → N ≠ ⊥ →
      (∀ g, ∀ u ∈ N, (ρA g : Op α) u ∈ N) → N = MA := fun N hN_le hN_ne hN_inv ↦ by
    by_contra hne; have hfin := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hN_le hne)
    rw [hMA_fin] at hfin
    exact Nat.find_min hP_ex hfin ⟨N, ⟨hN_le.trans hMA_le, hN_ne, hN_inv⟩, rfl⟩
  let tensorVec (u : ES α) (w : ES β) : ES (α × β) := WithLp.toLp 2 fun p ↦ u p.1 * w p.2
  let T : ES β →ₗ[ℂ] (MA →ₗ[ℂ] V) :=
    { toFun := fun w ↦
        { toFun := fun u ↦ V.orthogonalProjectionOnto (tensorVec u.1 w)
          map_add' := fun u₁ u₂ ↦ by
            have h : tensorVec (u₁ + u₂).1 w = tensorVec u₁.1 w + tensorVec u₂.1 w := by
              ext ⟨a, b⟩; exact add_mul (u₁.1 a) (u₂.1 a) (w b)
            rw [h, map_add]
          map_smul' := fun c u ↦ by
            have h : tensorVec (c • u).1 w = c • tensorVec u.1 w := by
              ext ⟨a, b⟩; exact mul_assoc c (u.1 a) (w b)
            rw [h, map_smul]; rfl }
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun u ↦ by
        have h : tensorVec u.1 (w₁ + w₂) = tensorVec u.1 w₁ + tensorVec u.1 w₂ := by
          ext ⟨a, b⟩; exact mul_add (u.1 a) (w₁ b) (w₂ b)
        change V.orthogonalProjectionOnto (tensorVec u.1 (w₁ + w₂)) = _; rw [h, map_add]; rfl
      map_smul' := fun c w ↦ LinearMap.ext fun u ↦ by
        have h : tensorVec u.1 (c • w) = c • tensorVec u.1 w := by
          ext ⟨a, b⟩; exact mul_left_comm (u.1 a) c (w b)
        change V.orthogonalProjectionOnto (tensorVec u.1 (c • w)) = _; rw [h, map_smul]; rfl }
  have hT_GA (w : ES β) (g : GA) (u : MA) : T w ⟨(ρA g : Op α) u.1, hMA_inv g u.1 u.2⟩ =
      ⟨(liftLeftUnitary (β := β) (ρA g) : Op (α × β)) (T w u).1, hVA g _ (T w u).2⟩ :=
    Subtype.ext <| by
      have hten : tensorVec ((ρA g : Op α) u.1) w =
          (liftLeftUnitary (β := β) (ρA g) : Op (α × β)) (tensorVec u.1 w) := by
        ext ⟨a, b⟩
        have hslice : (WithLp.toLp 2 fun a' ↦ u.1 a' * w b) = w b • u.1 := by
          ext a'; exact mul_comm (u.1 a') (w b)
        change ((ρA g : Op α) u.1) a * w b =
          ((ρA g : Op α) (WithLp.toLp 2 fun a' ↦ u.1 a' * w b)) a
        rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
      exact (congrArg V.starProjection hten).trans
        (starProjection_comm_of_unitary (liftLeftUnitary (β := β) (ρA g)) V (hVA g) _)
  have hT_GB (h : GB) (w : ES β) (u : MA) : (T ((ρB h : Op β) w) u).1 =
      (liftRightUnitary (α := α) (ρB h) : Op (α × β)) (T w u).1 := by
    have hten : tensorVec u.1 ((ρB h : Op β) w) =
        (liftRightUnitary (α := α) (ρB h) : Op (α × β)) (tensorVec u.1 w) := by
      ext ⟨a, b⟩
      have hslice : (WithLp.toLp 2 fun b' ↦ u.1 a * w b') = u.1 a • w := by ext b'; rfl
      change u.1 a * ((ρB h : Op β) w) b = ((ρB h : Op β) (WithLp.toLp 2 fun b' ↦ u.1 a * w b')) b
      rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
    exact (congrArg V.starProjection hten).trans
      (starProjection_comm_of_unitary (liftRightUnitary (α := α) (ρB h)) V (hVB h) _)
  have hT_ne : T ≠ 0 := by
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := (Submodule.ne_bot_iff _).mp hMA_ne
    have hu₀_not : u₀ ∉ SAᗮ := fun hz ↦ hu₀_ne (inner_self_eq_zero.mp (hz u₀ (hMA_le hu₀_mem)))
    obtain ⟨v₀, hv₀, b₀, hinner⟩ : ∃ v ∈ V, ∃ b₀ : β, ⟪sliceA v b₀, u₀⟫_ℂ ≠ 0 := by
      by_contra hall; push Not at hall; refine hu₀_not fun x hx ↦ ?_
      induction hx using Submodule.span_induction with
      | mem _ hz => obtain ⟨v, hv, b, rfl⟩ := hz; exact hall v hv b
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
    let w₀ : ES β := EuclideanSpace.basisFun β ℂ b₀
    have hpair : ⟪tensorVec u₀ w₀, v₀⟫_ℂ ≠ 0 := by
      have heq : ⟪tensorVec u₀ w₀, v₀⟫_ℂ = ⟪u₀, sliceA v₀ b₀⟫_ℂ := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_eq_single b₀]
        · simp [tensorVec, sliceA, w₀, EuclideanSpace.basisFun_apply]
        · intro b _ hb; simp [tensorVec, w₀, EuclideanSpace.basisFun_apply, hb]
        · simp [Finset.mem_univ]
      rw [heq]; exact fun h ↦ hinner (inner_eq_zero_symm.mp h)
    intro hT0; have h0 := V.starProjection_inner_eq_zero (tensorVec u₀ w₀) v₀ hv₀
    have hproj : V.starProjection (tensorVec u₀ w₀) = ((T w₀ ⟨u₀, hu₀_mem⟩ : V) : ES (α × β)) :=
      rfl
    have hz : ((T w₀ ⟨u₀, hu₀_mem⟩ : V) : ES (α × β)) = 0 := by rw [hT0]; rfl
    rw [hproj, hz, sub_zero] at h0; exact hpair h0
  let K : Submodule ℂ (ES β) := LinearMap.ker T
  have hK_inv : ∀ h, ∀ w ∈ K, (ρB h : Op β) w ∈ K := fun h w hw ↦ by
    rw [LinearMap.mem_ker] at hw ⊢; refine LinearMap.ext fun u ↦ Subtype.ext ?_
    rw [hT_GB h w u, show (T w u).1 = 0 from congrArg Subtype.val (LinearMap.congr_fun hw u),
      map_zero]; rfl
  have hKo_ne : Kᗮ ≠ ⊥ := fun hbot ↦ hT_ne <| LinearMap.ker_eq_top.mp <| by
    have hc := codisjoint_iff.mp K.isCompl_orthogonal.codisjoint; rwa [hbot, sup_bot_eq] at hc
  let r := Module.finrank ℂ Kᗮ; let b := stdOrthonormalBasis ℂ Kᗮ
  let S : Fin r → (MA →ₗ[ℂ] V) := fun j ↦ T (b j).1
  have hS_li : LinearIndependent ℂ S := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hker : (∑ i : Fin r, c i • (b i).1) ∈ K := by
      rw [LinearMap.mem_ker, map_sum]; simp_rw [map_smul]; exact hc
    have hko : (∑ i : Fin r, c i • (b i).1) ∈ Kᗮ :=
      Submodule.sum_mem Kᗮ fun i _ ↦ Kᗮ.smul_mem (c i) (b i).2
    have hsum : ∑ i : Fin r, c i • b i = 0 := Subtype.ext <| by
      simpa using Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint _ hker hko
    exact Fintype.linearIndependent_iff.mp b.toBasis.linearIndependent c hsum j
  have hinj := linIndep_sum_injective_of_minimal ρA
    (fun g ↦ (liftLeftUnitary (β := β) (ρA g) : Op (α × β)).toLinearMap) MA hMA_ne hMA_inv hMA_min
    V hVA S hS_li (fun j g u ↦ hT_GA (b j).1 g u) Finset.univ
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfin_le
  exact (Nat.mul_le_mul (hdA MA hMA_ne hMA_inv)
    (hdB Kᗮ hKo_ne (fun h z hz ↦ orthogonal_inv_of_unitary (ρB h) K (hK_inv h) z hz))).trans
    (by rw [mul_comm]; exact hfin_le)

private theorem finrank_le_of_isInvariant_fin :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, Fintype (α i)] {G : Fin n → Type*} [∀ i, Group (G i)]
      (ρ : ∀ i, G i →* UE (α i)) (d : Fin n → ℕ),
      (∀ i (M : Submodule ℂ (ES (α i))), M ≠ ⊥ →
        (∀ g, ∀ u ∈ M, (ρ i g : Op (α i)) u ∈ M) → d i ≤ Module.finrank ℂ M) →
      ∀ (V : Submodule ℂ (ES (∀ i, α i))), V ≠ ⊥ →
      (∀ i (g : G i), ∀ v ∈ V, (coordLiftUnitary i (ρ i g) : Op (∀ j, α j)) v ∈ V) →
      ∏ i : Fin n, d i ≤ Module.finrank ℂ V
  | 0, _, _, _, _, _, _, _, V, hV_ne, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV_ne; exact Module.finrank_pos
  | n + 1, α, _, G, _, ρ, d, hd, V, hV_ne, hV_inv => by
    let φ := euclideanEquiv (Fin.consEquiv α).symm
    let E_tail := ES (∀ j : Fin n, α j.succ); let E_prod := ES (α 0 × ∀ j : Fin n, α j.succ)
    let V' : Submodule ℂ E_prod := V.map φ.toLinearEquiv.toLinearMap
    have hV'_ne : V' ≠ ⊥ := by
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hV_ne
      exact (Submodule.ne_bot_iff _).mpr
        ⟨φ v, ⟨v, hv, rfl⟩, fun h0 ↦ hv0 (φ.injective (h0.trans (map_zero φ).symm))⟩
    have hleft_eq (g : G 0) (v : ES (∀ i, α i)) :
        (liftLeftUnitary (β := ∀ j : Fin n, α j.succ) (ρ 0 g) : Op _) (φ v) =
          φ ((coordLiftUnitary 0 (ρ 0 g) : Op (∀ i, α i)) v) := by
      ext ⟨a, b⟩
      have hslice : (fun a' ↦ v (Fin.cons a' b)) =
          fun y ↦ v (Function.update (Fin.cons a b) 0 y) := funext fun a' ↦
        congrArg v (funext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i)
      change ((ρ 0 g : Op (α 0)) (WithLp.toLp 2 fun a' ↦ v (Fin.cons a' b))) a =
        ((ρ 0 g : Op (α 0)) (WithLp.toLp 2 fun y ↦ v (Function.update (Fin.cons a b) 0 y)))
          (Fin.cons a b 0)
      simp [hslice]
    have hVA : ∀ g, ∀ v ∈ V', (liftLeftUnitary (β := ∀ j : Fin n, α j.succ) (ρ 0 g) : Op _)
        v ∈ V' := by rintro g _ ⟨v, hv, rfl⟩; exact ⟨_, hV_inv 0 g v hv, (hleft_eq g v).symm⟩
    let GB : Subgroup (UE (∀ j : Fin n, α j.succ)) :=
      { carrier := { U | ∀ v ∈ V', (liftRightUnitary (α := α 0) U : Op _) v ∈ V' }
        one_mem' := fun v hv ↦ by simp [hv]
        mul_mem' := fun h1 h2 v hv ↦ by
          rw [MonoidHom.map_mul, Submonoid.coe_mul]; exact h1 _ (h2 v hv)
        inv_mem' := fun {U} hU v hv ↦ by
          let L : V' →ₗ[ℂ] V' := (liftRightUnitary (α := α 0) U : Op _).toLinearMap.restrict hU
          have hinj : Function.Injective L := fun _ _ hxy ↦ Subtype.ext
            ((Unitary.linearIsometryEquiv (liftRightUnitary (α := α 0) U)).injective
              (congrArg (Subtype.val : V' → E_prod) hxy))
          obtain ⟨v', hv'⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨v, hv⟩
          have hv_eq : v = (liftRightUnitary (α := α 0) U : Op _) v'.1 :=
            (congrArg (Subtype.val : V' → E_prod) hv').symm
          have hcomp : (liftRightUnitary (α := α 0) U⁻¹ : Op _) v = v'.1 := by
            rw [hv_eq, map_inv]
            change (((liftRightUnitary (α := α 0) U)⁻¹ * liftRightUnitary (α := α 0) U :
              UE _) : Op _) v'.1 = v'.1; simp
          rw [hcomp]; exact v'.2 }
    have hright_eq (j : Fin n) (g : G j.succ) (v : ES (∀ i, α i)) :
        (liftRightUnitary (α := α 0) (coordLiftUnitary (α := fun k ↦ α k.succ) j (ρ j.succ g)) :
            Op _) (φ v) = φ ((coordLiftUnitary j.succ (ρ j.succ g) : Op (∀ i, α i)) v) := by
      ext ⟨a, b⟩
      have hslice : (fun y ↦ v (Fin.cons a (Function.update b j y))) =
          fun y ↦ v (Function.update (Fin.cons a b) j.succ y) := funext fun y ↦ by
        refine congrArg v (funext fun i ↦ Fin.cases (by simp [(Fin.succ_ne_zero j).symm])
          (fun k ↦ by by_cases hkj : k = j; { subst hkj; simp }; simp [hkj]) i)
      change ((ρ j.succ g : Op (α j.succ))
          (WithLp.toLp 2 fun y ↦ v (Fin.cons a (Function.update b j y)))) (b j) =
        ((ρ j.succ g : Op (α j.succ))
          (WithLp.toLp 2 fun y ↦ v (Function.update (Fin.cons a b) j.succ y))) (Fin.cons a b j.succ)
      rw [hslice]; rfl
    have hmem_GB (j : Fin n) (g : G j.succ) : coordLiftUnitary j (ρ j.succ g) ∈ GB := by
      rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hV_inv j.succ g v hv, (hright_eq j g v).symm⟩
    have hdB : ∀ M : Submodule ℂ E_tail, M ≠ ⊥ →
        (∀ h : GB, ∀ w ∈ M, (GB.subtype h : Op _) w ∈ M) →
        (∏ j : Fin n, d j.succ) ≤ Module.finrank ℂ M := fun M hM_ne hM_inv ↦
      finrank_le_of_isInvariant_fin n (fun j ↦ ρ j.succ) (fun j ↦ d j.succ)
        (fun j ↦ hd j.succ) M hM_ne fun j g w hw ↦ hM_inv ⟨_, hmem_GB j g⟩ w hw
    have hprod := finrank_le_of_isInvariant_prod (ρ 0) GB.subtype (d 0) (∏ j : Fin n, d j.succ)
      (hd 0) hdB V' hV'_ne hVA fun h v hv ↦ h.2 v hv
    rw [φ.toLinearEquiv.finrank_map_eq V, ← Fin.prod_univ_succ] at hprod; exact hprod

/-- Dimension lower bound for nonzero invariant subspaces of coordinatewise product
representations on `EuclideanSpace ℂ (∀ i, α i)`: if every nonzero `ρ i`-invariant subspace
of `EuclideanSpace ℂ (α i)` has dimension at least `d i`, then every nonzero `V` invariant under
all `coordLiftUnitary i (ρ i g)` satisfies `∏ i, d i ≤ Module.finrank ℂ V`. -/
theorem finrank_le_of_isInvariant_pi
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {G : ι → Type*} [∀ i, Group (G i)]
    (ρ : ∀ i, G i →* unitary (EuclideanSpace ℂ (α i) →L[ℂ] EuclideanSpace ℂ (α i)))
    (d : ι → ℕ)
    (hd : ∀ i (M : Submodule ℂ (EuclideanSpace ℂ (α i))), M ≠ ⊥ →
      (∀ g, ∀ u ∈ M, (ρ i g : EuclideanSpace ℂ (α i) →L[ℂ] EuclideanSpace ℂ (α i)) u ∈ M) →
      d i ≤ Module.finrank ℂ M)
    (V : Submodule ℂ (EuclideanSpace ℂ (∀ i, α i))) (hV_ne : V ≠ ⊥)
    (hV_inv : ∀ i (g : G i), ∀ v ∈ V,
      (coordLiftUnitary i (ρ i g) :
        EuclideanSpace ℂ (∀ j, α j) →L[ℂ] EuclideanSpace ℂ (∀ j, α j)) v ∈ V) :
    ∏ i : ι, d i ≤ Module.finrank ℂ V := by
  let e := Fintype.equivFin ι; let ePi := Equiv.piCongrLeft' α e
  let φ := euclideanEquiv ePi; let V' := V.map φ.toLinearEquiv.toLinearMap
  have hV'_ne : V' ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hV_ne
    exact (Submodule.ne_bot_iff _).mpr
      ⟨φ v, ⟨v, hv, rfl⟩, fun h0 ↦ hv0 (φ.injective (h0.trans (map_zero φ).symm))⟩
  have hV'_inv : ∀ k (g : G (e.symm k)), ∀ v ∈ V',
      (coordLiftUnitary (α := fun j ↦ α (e.symm j)) k (ρ (e.symm k) g) : Op _) v ∈ V' := by
    rintro k g _ ⟨v, hv, rfl⟩; refine ⟨_, hV_inv (e.symm k) g v hv, ?_⟩; ext y
    have h1 : (ePi.symm y) (e.symm k) = y k := Equiv.piCongrLeft'_symm_apply_apply α e y k
    have h2 : (fun z ↦ v (Function.update (ePi.symm y) (e.symm k) z)) =
        fun z ↦ v (ePi.symm (Function.update y k z)) :=
      funext fun z ↦ congrArg v (Function.piCongrLeft'_symm_update α e y k z).symm
    change ((ρ (e.symm k) g : Op _)
        (WithLp.toLp 2 fun z ↦ v (Function.update (ePi.symm y) (e.symm k) z)))
        ((ePi.symm y) (e.symm k)) =
      ((ρ (e.symm k) g : Op _) (WithLp.toLp 2 fun z ↦ v (ePi.symm (Function.update y k z)))) (y k)
    simp_rw [h1, h2]
  have hfin := finrank_le_of_isInvariant_fin (Fintype.card ι) (fun k ↦ ρ (e.symm k))
    (fun k ↦ d (e.symm k)) (fun k ↦ hd (e.symm k)) V' hV'_ne hV'_inv
  rw [φ.toLinearEquiv.finrank_map_eq V, Equiv.prod_comp e.symm d] at hfin; exact hfin

/-- Dimension lower bound for nonzero `H`-invariant subspaces of `weilRep q hq_odd hq_sq m`:
if `H ≤ Sp(2m, ZMod q)` lifts each single-factor subgroup `Hp p` (trivial at all `s ≠ p`) and
every nonzero invariant subspace of any dilation-twisted `modPWeilRep p` on `Hp p` has dimension
at least `d p`, then every nonzero `H`-invariant subspace `V` of
`EuclideanSpace ℂ (Fin m → ZMod q)` satisfies `∏ p : q.primeFactors, d p ≤ Module.finrank ℂ V`. -/
theorem finrank_le_of_isInvariant_weilRep (q : ℕ) [NeZero q] (hq_odd : Odd q)
    (hq_sq : Squarefree q) (m : ℕ)
    (H : Subgroup (Matrix.symplecticGroup (Fin m) (ZMod q)))
    (Hp : ∀ p : q.primeFactors, Subgroup (Matrix.symplecticGroup (Fin m) (ZMod (p : ℕ))))
    (hproj : ∀ p : q.primeFactors, ∀ gp ∈ Hp p, ∃ g ∈ H,
      symplecticMapRingHom (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) g =
        gp ∧ ∀ s : q.primeFactors, s ≠ p →
      symplecticMapRingHom (ZMod.castHom (Nat.dvd_of_mem_primeFactors s.2) (ZMod (s : ℕ))) g = 1)
    (d : q.primeFactors → ℕ)
    (hd : ∀ p : q.primeFactors, ∀ [Fact (p : ℕ).Prime] [NeZero (p : ℕ)]
      (hp2 : (p : ℕ) ≠ 2) (r : (ZMod (p : ℕ))ˣ)
      (M : Submodule ℂ (EuclideanSpace ℂ (Fin m → ZMod (p : ℕ)))), M ≠ ⊥ →
      (∀ gp ∈ Hp p, ∀ u ∈ M, (modPWeilRep (p : ℕ) hp2 m (symplecticDilate r gp) :
        EuclideanSpace ℂ (Fin m → ZMod (p : ℕ)) →L[ℂ]
        EuclideanSpace ℂ (Fin m → ZMod (p : ℕ))) u ∈ M) →
      d p ≤ Module.finrank ℂ M)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin m → ZMod q))) (hV_ne : V ≠ ⊥)
    (hV_inv : ∀ g ∈ H, ∀ v ∈ V, (weilRep q hq_odd hq_sq m g :
      EuclideanSpace ℂ (Fin m → ZMod q) →L[ℂ]
      EuclideanSpace ℂ (Fin m → ZMod q)) v ∈ V) :
    ∏ p : q.primeFactors, d p ≤ Module.finrank ℂ V := by
  classical
  let φ := euclideanEquiv (zmodPiEquiv q hq_sq m)
  let V' : Submodule ℂ (ES (∀ p : q.primeFactors, Vp (p : ℕ) m)) :=
    V.map φ.toLinearEquiv.toLinearMap
  have hV'_ne : V' ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hV_ne
    exact (Submodule.ne_bot_iff _).mpr
      ⟨φ v, ⟨v, hv, rfl⟩, fun h0 ↦ hv0 (φ.injective (h0.trans (map_zero φ).symm))⟩
  let ρ (p : q.primeFactors) : Hp p →* UE (Vp (p : ℕ) m) :=
    ((modPWeilRep (p : ℕ) (odd_primeFactor_ne_two hq_odd p) m).comp
      (symplecticDilate (crtCofactorUnit hq_sq p)⁻¹).toMonoidHom).comp (Hp p).subtype
  have hd' : ∀ (p : q.primeFactors) (M : Submodule ℂ (ES (Vp (p : ℕ) m))), M ≠ ⊥ →
      (∀ gp, ∀ u ∈ M, (ρ p gp : Op (Vp (p : ℕ) m)) u ∈ M) →
      d p ≤ Module.finrank ℂ M :=
    fun p M hM_ne hM_inv ↦ hd p (odd_primeFactor_ne_two hq_odd p)
      (crtCofactorUnit hq_sq p)⁻¹ M hM_ne fun gp hgp u hu ↦ hM_inv ⟨gp, hgp⟩ u hu
  let compHom (s : q.primeFactors) :
      Sp m (ZMod q) →* UE (∀ t : q.primeFactors, Vp (t : ℕ) m) :=
    (coordLiftUnitary s).comp <|
      (modPWeilRep (s : ℕ) (odd_primeFactor_ne_two hq_odd s) m).comp <|
        (symplecticDilate (crtCofactorUnit hq_sq s)⁻¹).toMonoidHom.comp
          (symplecticMapRingHom (crtCast s))
  have hV'_inv : ∀ (p : q.primeFactors) (gp : Hp p), ∀ w ∈ V',
      (coordLiftUnitary (α := fun t : q.primeFactors ↦ Vp (t : ℕ) m) p (ρ p gp) :
        Op (∀ s : q.primeFactors, Vp (s : ℕ) m)) w ∈ V' := by
    rintro p gp _ ⟨v, hv, rfl⟩
    obtain ⟨g, hgH, hgp, hother⟩ := hproj p gp.1 gp.2
    have hsingle : Finset.univ.noncommProd (fun s ↦ compHom s g)
        (fun _ _ _ _ hst ↦ coordLiftUnitary_commute hst _ _) =
        coordLiftUnitary (α := fun t : q.primeFactors ↦ Vp (t : ℕ) m) p (ρ p gp) := by
      refine (Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ p)
          (fun s ↦ compHom s g) _).symm.trans ?_
      refine (congrArg (· * compHom p g) <|
        (Finset.noncommProd_eq_pow_card (Finset.univ.erase p) (fun s ↦ compHom s g) _ 1
          (fun s hs ↦ by simp [compHom, hother s (Finset.ne_of_mem_erase hs)])).trans
          (one_pow _)).trans ?_
      rw [one_mul]; dsimp [compHom, ρ]; rw [hgp]
    have hconj :
        (coordLiftUnitary (α := fun t : q.primeFactors ↦ Vp (t : ℕ) m) p (ρ p gp) :
          Op (∀ s : q.primeFactors, Vp (s : ℕ) m)) (φ v) =
        φ ((weilRep q hq_odd hq_sq m g : Op (Fin m → ZMod q)) v) := by
      ext y
      change _ = ((weilRep q hq_odd hq_sq m g : Op (Fin m → ZMod q)) v)
        ((zmodPiEquiv q hq_sq m).symm y)
      have hweil : weilRep q hq_odd hq_sq m g =
          unitaryCongr (zmodPiEquiv q hq_sq m).symm
            (coordLiftUnitary (α := fun t : q.primeFactors ↦ Vp (t : ℕ) m) p (ρ p gp)) := by
        dsimp [weilRep]; exact congrArg (unitaryCongr (zmodPiEquiv q hq_sq m).symm) hsingle
      rw [hweil, coe_unitaryCongr_apply, Equiv.symm_symm, (zmodPiEquiv q hq_sq m).apply_symm_apply]
      rfl
    change (coordLiftUnitary (α := fun t : q.primeFactors ↦ Vp (t : ℕ) m) p (ρ p gp) :
      Op (∀ s : q.primeFactors, Vp (s : ℕ) m)) (φ v) ∈ V'
    rw [hconj]; exact ⟨_, hV_inv g hgH v hv, rfl⟩
  have hfin := finrank_le_of_isInvariant_pi ρ d hd' V' hV'_ne hV'_inv
  rwa [φ.toLinearEquiv.finrank_map_eq V] at hfin

end ProductRepDimBound

end TauCeti

