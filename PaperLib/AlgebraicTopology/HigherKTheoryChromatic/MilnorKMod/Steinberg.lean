module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory

import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Degree-$n$ Multilinear Steinberg Universal Property for Milnor $K$-Theory

Under standard Lean axioms, universal property of the degree-$n$ Milnor $K$-group
$K_n^{\mathrm{M}}(R)$
(`MilnorKTheory.MilnorKGroup R n`):

1. **Symbol generation and extensionality**: $K_n^{\mathrm{M}}(R)$ is generated as an additive
   group by degree-$n$ symbols $\{u_0, \dots, u_{n-1}\}$ (`span_symbol_eq_top`), yielding the
   extensionality principle `hom_ext_symbol`.
2. **Coordinatewise multilinearity and adjacent Steinberg vanishing**: `symbol_update_mul`,
   `symbol_update_one`, `symbol_update_pow`, and `symbol_eq_zero_of_add_eq_one`.
3. **Multilinear Steinberg universal property**: every degree-$n$ multilinear Steinberg map
   $\Phi : (R^\times)^n \to G$ (`IsMultilinearSteinbergMap`) descends uniquely to an additive
   homomorphism $K_n^{\mathrm{M}}(R) \to_+ G$ (`IsMultilinearSteinbergMap.liftMilnorK`,
   `liftMilnorK_symbol`, `liftMilnorK_unique`), witnessed on nontrivial targets over $\mathbb{Q}$.

## Main declarations

- `MilnorKTheory.span_symbol_eq_top`, `MilnorKTheory.hom_ext_symbol`.
- `MilnorKTheory.symbol_update_mul`, `MilnorKTheory.symbol_update_one`,
  `MilnorKTheory.symbol_update_pow`, `MilnorKTheory.symbol_eq_zero_of_add_eq_one`.
- `MilnorKTheory.IsMultilinearSteinbergMap`, `MilnorKTheory.isMultilinearSteinbergMap_iff`,
  `MilnorKTheory.isMultilinearSteinbergMap_symbol`,
  `MilnorKTheory.IsMultilinearSteinbergMap.liftMilnorK`,
  `MilnorKTheory.IsMultilinearSteinbergMap.liftMilnorK_symbol`,
  `MilnorKTheory.IsMultilinearSteinbergMap.liftMilnorK_unique`,
  `MilnorKTheory.exists_nontrivial_isMultilinearSteinbergMap`,
  `MilnorKTheory.exists_nontrivial_not_isMultilinearSteinbergMap`.
-/

public section

open scoped DirectSum

namespace MilnorKTheory

/-! ### Degree-$n$ Multilinear Steinberg Universal Property -/

section MultilinearSteinberg

variable {R : Type*} [CommRing R]

private theorem exists_closure_symbol_eq_mk :
    ∀ (n : ℕ) (y : TensorAlgebra ℤ (Additive Rˣ)), y ∈ tensorGrading R n →
      ∃ w ∈ AddSubgroup.closure (Set.range (symbol (R := R) (n := n))),
        (w : MilnorKAlgebra R) = Ideal.Quotient.mk (steinbergIdeal R) y
  | 0, y, hy => by
    change y ∈ LinearMap.range
      (TensorAlgebra.ι ℤ : Additive Rˣ →ₗ[ℤ] TensorAlgebra ℤ (Additive Rˣ)) ^ 0 at hy
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨m, rfl⟩ := hy
    have hmem : symbol (R := R) Fin.elim0 ∈
        AddSubgroup.closure (Set.range (symbol (R := R) (n := 0))) :=
      AddSubgroup.subset_closure ⟨Fin.elim0, rfl⟩
    refine ⟨m • symbol Fin.elim0, AddSubgroup.zsmul_mem _ hmem m, ?_⟩
    rw [SetLike.val_smul, coe_symbol_zero, zsmul_one, ← MilnorKAlgebra.mk_eq_quotientMk,
      AlgHom.commutes]
    rfl
  | n + 1, y, hy => by
    let ιR := LinearMap.range
      (TensorAlgebra.ι ℤ : Additive Rˣ →ₗ[ℤ] TensorAlgebra ℤ (Additive Rˣ))
    have hy' : y ∈ ιR * tensorGrading R n := by
      change y ∈ ιR ^ (n + 1) at hy
      simpa only [pow_succ'] using hy
    refine Submodule.mul_induction_on hy' ?_
      (fun a b ⟨wa, hwa, hea⟩ ⟨wb, hwb, heb⟩ ↦
        ⟨wa + wb, AddSubgroup.add_mem _ hwa hwb, by rw [Submodule.coe_add, hea, heb, map_add]⟩)
    rintro _ ⟨u, rfl⟩ z hz
    obtain ⟨w, hw, hweq⟩ := exists_closure_symbol_eq_mk n z hz
    let mulU : MilnorKGroup R n →+ MilnorKGroup R (n + 1) :=
      { toFun x := ⟨ofUnit (Additive.toMul u) * x.1, by
          simpa only [Nat.add_comm 1 n] using
            SetLike.GradedMul.mul_mem (ofUnit_mem_homogeneous_one (Additive.toMul u)) x.2⟩
        map_zero' := by ext; simp
        map_add' x₁ x₂ := by ext; simp [mul_add] }
    have hmul_mem : mulU w ∈ AddSubgroup.closure (Set.range (symbol (R := R) (n := n + 1))) := by
      clear hweq
      induction hw using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨v, rfl⟩ := hx
        refine AddSubgroup.subset_closure ⟨Fin.cons (Additive.toMul u) v, ?_⟩
        ext; exact coe_symbol_cons (Additive.toMul u) v
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact AddSubgroup.add_mem _ ih₁ ih₂
      | neg _ _ ih => rw [map_neg]; exact AddSubgroup.neg_mem _ ih
    refine ⟨mulU w, hmul_mem, ?_⟩
    change ofUnit (Additive.toMul u) * (w : MilnorKAlgebra R) = _
    rw [hweq, ofUnit_def, ofMul_toMul, MilnorKAlgebra.mk_eq_quotientMk, ← map_mul]

/-- The degree-$n$ Milnor $K$-group $K_n^{\mathrm{M}}(R)$ is generated as an additive group by the
symbols $\{u_0, \dots, u_{n-1}\}$. -/
theorem span_symbol_eq_top (n : ℕ) :
    AddSubgroup.closure (Set.range (symbol (R := R) (n := n))) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ -
  obtain ⟨y, hy, rfl⟩ :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff (tensorGrading R) (steinbergIdeal R)).mp hx
  obtain ⟨w, hw, hweq⟩ := exists_closure_symbol_eq_mk n y hy
  rwa [← (Subtype.ext hweq : w = ⟨Ideal.Quotient.mk (steinbergIdeal R) y, hx⟩)]

/-- Two additive group homomorphisms out of $K_n^{\mathrm{M}}(R)$ agree iff they agree on every
degree-$n$ symbol $\{u_0, \dots, u_{n-1}\}$. -/
@[ext] theorem hom_ext_symbol {B : Type*} [AddCommGroup B] {n : ℕ}
    {f g : MilnorKGroup R n →+ B} (h : ∀ u : Fin n → Rˣ, f (symbol u) = g (symbol u)) :
    f = g := by
  ext x
  have hmem : x ∈ AddSubgroup.closure (Set.range (symbol (R := R) (n := n))) := by
    rw [span_symbol_eq_top]; trivial
  induction hmem using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨u, rfl⟩ := hy; exact h u
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
  | neg _ _ ih => rw [map_neg, map_neg, ih]

private theorem list_prod_ofFn_update_mul :
    ∀ {n : ℕ} (u : Fin n → Rˣ) (i : Fin n) (a b : Rˣ),
      (List.ofFn fun k ↦ ofUnit (Function.update u i (a * b) k)).prod =
        (List.ofFn fun k ↦ ofUnit (Function.update u i a k)).prod +
          (List.ofFn fun k ↦ ofUnit (Function.update u i b k)).prod
  | 0, _, i, _, _ => i.elim0
  | n + 1, u, i, a, b => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · have htail (c : Rˣ) :
          (fun k : Fin n ↦ ofUnit (Function.update u 0 c k.succ)) = fun k ↦ ofUnit (u k.succ) :=
        funext fun k ↦ by simp
      simp only [List.ofFn_succ, List.prod_cons, Function.update_self, htail, ofUnit_mul, add_mul]
    · have hhead (c : Rˣ) : Function.update u i'.succ c 0 = u 0 :=
        Function.update_of_ne (Fin.succ_ne_zero i').symm c u
      have htail (c : Rˣ) :
          (fun k : Fin n ↦ ofUnit (Function.update u i'.succ c k.succ)) =
            fun k ↦ ofUnit (Function.update (u ∘ Fin.succ) i' c k) := funext fun k ↦ by
        by_cases hk : k = i'
        · subst hk; simp
        · have hne : k.succ ≠ i'.succ := fun h ↦ hk (Fin.succ_inj.mp h)
          simp [Function.update_of_ne hk, Function.update_of_ne hne]
      simp only [List.ofFn_succ, List.prod_cons, hhead, htail,
        list_prod_ofFn_update_mul (u ∘ Fin.succ) i' a b, mul_add]

/-- Multilinearity of `MilnorKTheory.symbol` in each coordinate. -/
theorem symbol_update_mul {n : ℕ} (u : Fin n → Rˣ) (i : Fin n) (a b : Rˣ) :
    symbol (Function.update u i (a * b)) =
      symbol (Function.update u i a) + symbol (Function.update u i b) := by
  ext
  rw [coe_symbol, Submodule.coe_add, coe_symbol, coe_symbol]
  exact list_prod_ofFn_update_mul u i a b

/-- A symbol with a coordinate equal to $1$ vanishes. -/
@[simp, grind =] theorem symbol_update_one {n : ℕ} (u : Fin n → Rˣ) (i : Fin n) :
    symbol (Function.update u i (1 : Rˣ)) = 0 := by
  have h := symbol_update_mul u i 1 1
  rw [mul_one] at h
  exact left_eq_add.mp h

/-- Natural-number power linearity of `MilnorKTheory.symbol` in each coordinate. -/
theorem symbol_update_pow {n : ℕ} (u : Fin n → Rˣ) (i : Fin n) (a : Rˣ) :
    ∀ k : ℕ, symbol (Function.update u i (a ^ k)) = k • symbol (Function.update u i a)
  | 0 => by simp
  | k + 1 => by rw [pow_succ, symbol_update_mul, symbol_update_pow u i a k, succ_nsmul]

private theorem list_prod_ofFn_eq_zero_of_add_eq_one :
    ∀ {n : ℕ} (u : Fin n → Rˣ) (j : ℕ) (hj : j + 1 < n),
      (u ⟨j, Nat.lt_of_succ_lt hj⟩ : R) + (u ⟨j + 1, hj⟩ : R) = 1 →
      (List.ofFn fun k ↦ ofUnit (u k)).prod = 0
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, u, 0, hj, huv => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    have h0 : ofUnit (u 0) * ofUnit (u (Fin.succ 0)) = 0 := ofUnit_mul_ofUnit_eq_zero huv
    rw [h0, zero_mul]
  | n + 1, u, j + 1, hj, huv => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact mul_eq_zero_of_right _
      (list_prod_ofFn_eq_zero_of_add_eq_one (u ∘ Fin.succ) j (Nat.lt_of_succ_lt_succ hj) huv)

/-- Adjacent Steinberg vanishing: if two adjacent entries of $u : \mathrm{Fin}\,n \to R^\times$ sum
to $1$ in $R$, then $\{u_0, \dots, u_{n-1}\} = 0$ in $K_n^{\mathrm{M}}(R)$. -/
theorem symbol_eq_zero_of_add_eq_one {n : ℕ} (u : Fin n → Rˣ) (j : ℕ) (hj : j + 1 < n)
    (huv : (u ⟨j, Nat.lt_of_succ_lt hj⟩ : R) + (u ⟨j + 1, hj⟩ : R) = 1) :
    symbol u = 0 := by
  ext
  rw [coe_symbol, ZeroMemClass.coe_zero]
  exact list_prod_ofFn_eq_zero_of_add_eq_one u j hj huv

/-- A map $\Phi : (R^\times)^n \to G$ into an additive commutative group $G$ is a **degree-$n$
multilinear Steinberg map** if it is additive in each unit coordinate and vanishes whenever two
adjacent coordinates sum to $1$ in $R$. -/
def IsMultilinearSteinbergMap {G : Type*} [AddCommGroup G] {n : ℕ}
    (Φ : (Fin n → Rˣ) → G) : Prop :=
  (∀ (u : Fin n → Rˣ) (i : Fin n) (a b : Rˣ),
      Φ (Function.update u i (a * b)) = Φ (Function.update u i a) + Φ (Function.update u i b)) ∧
    ∀ (u : Fin n → Rˣ) (j : ℕ) (hj : j + 1 < n),
      (u ⟨j, Nat.lt_of_succ_lt hj⟩ : R) + (u ⟨j + 1, hj⟩ : R) = 1 → Φ u = 0

/-- Characterization of `MilnorKTheory.IsMultilinearSteinbergMap` as coordinatewise
multiplicative-to-additive linearity together with vanishing on adjacent unit pairs summing to
$1$. -/
@[grind =] theorem isMultilinearSteinbergMap_iff {G : Type*} [AddCommGroup G] {n : ℕ}
    (Φ : (Fin n → Rˣ) → G) :
    IsMultilinearSteinbergMap Φ ↔
      (∀ (u : Fin n → Rˣ) (i : Fin n) (a b : Rˣ),
        Φ (Function.update u i (a * b)) = Φ (Function.update u i a) + Φ (Function.update u i b)) ∧
      ∀ (u : Fin n → Rˣ) (j : ℕ) (hj : j + 1 < n),
        (u ⟨j, Nat.lt_of_succ_lt hj⟩ : R) + (u ⟨j + 1, hj⟩ : R) = 1 → Φ u = 0 :=
  Iff.rfl

/-- The canonical degree-$n$ Milnor symbol is a multilinear Steinberg map. -/
theorem isMultilinearSteinbergMap_symbol (n : ℕ) :
    IsMultilinearSteinbergMap (symbol (R := R) (n := n)) :=
  ⟨fun u i a b ↦ symbol_update_mul u i a b, fun u j hj h ↦ symbol_eq_zero_of_add_eq_one u j hj h⟩

private theorem IsMultilinearSteinbergMap.update_one {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) (u : Fin n → Rˣ) (i : Fin n) :
    Φ (Function.update u i 1) = 0 := by
  have h := hΦ.1 u i 1 1; rw [mul_one] at h; exact left_eq_add.mp h

private theorem IsMultilinearSteinbergMap.update_inv {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) (u : Fin n → Rˣ) (i : Fin n)
    (a : Rˣ) : Φ (Function.update u i a⁻¹) = -Φ (Function.update u i a) := by
  have h := hΦ.1 u i a a⁻¹
  rw [mul_inv_cancel, hΦ.update_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem IsMultilinearSteinbergMap.update_pow {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) (u : Fin n → Rˣ) (i : Fin n)
    (a : Rˣ) : ∀ k : ℕ, Φ (Function.update u i (a ^ k)) = k • Φ (Function.update u i a)
  | 0 => by rw [pow_zero, zero_nsmul, hΦ.update_one]
  | k + 1 => by rw [pow_succ, hΦ.1, hΦ.update_pow u i a k, succ_nsmul]

private theorem IsMultilinearSteinbergMap.update_zpow {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) (u : Fin n → Rˣ) (i : Fin n)
    (a : Rˣ) (k : ℤ) : Φ (Function.update u i (a ^ k)) = k • Φ (Function.update u i a) := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, hΦ.update_pow]
  | negSucc k =>
    rw [zpow_negSucc, negSucc_zsmul, hΦ.update_inv, hΦ.update_pow]

private def IsMultilinearSteinbergMap.toMultilinearMap {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin n ↦ Additive Rˣ) G :=
  have hup [DecidableEq (Fin n)] (v : Fin n → Additive Rˣ) (i : Fin n) (z : Additive Rˣ) :
      (fun k ↦ Additive.toMul (Function.update v i z k)) =
        Function.update (fun k ↦ Additive.toMul (v k)) i (Additive.toMul z) :=
    funext fun k ↦ by by_cases hk : k = i <;> simp [hk]
  { toFun v := Φ (fun i ↦ Additive.toMul (v i))
    map_update_add' v i x y := by
      rw [hup v i (x + y), hup v i x, hup v i y, toMul_add]
      convert hΦ.1 (fun k ↦ Additive.toMul (v k)) i (Additive.toMul x) (Additive.toMul y)
    map_update_smul' v i c x := by
      rw [hup v i (c • x), hup v i x, toMul_zsmul]
      convert hΦ.update_zpow (fun k ↦ Additive.toMul (v k)) i (Additive.toMul x) c }

private noncomputable def tensorToDirectSumPower :
    TensorAlgebra ℤ (Additive Rˣ) →ₐ[ℤ] ⨁ k : ℕ, TensorPower ℤ k (Additive Rˣ) :=
  have hfun (x z : Additive Rˣ) : Function.update (fun _ : Fin 1 ↦ x) 0 z = fun _ ↦ z :=
    funext fun i ↦ by fin_cases i; simp
  let singleMap : Additive Rˣ →ₗ[ℤ] TensorPower ℤ 1 (Additive Rˣ) :=
    { toFun x := PiTensorProduct.tprod ℤ (fun _ : Fin 1 ↦ x)
      map_add' x y := by
        simpa [hfun] using (PiTensorProduct.tprod ℤ
          (s := fun _ : Fin 1 ↦ Additive Rˣ)).map_update_add (fun _ ↦ x) 0 x y
      map_smul' c x := by
        simpa [hfun] using (PiTensorProduct.tprod ℤ
          (s := fun _ : Fin 1 ↦ Additive Rˣ)).map_update_smul (fun _ ↦ x) 0 c x }
  TensorAlgebra.lift ℤ
    ((DirectSum.lof ℤ ℕ (fun k ↦ TensorPower ℤ k (Additive Rˣ)) 1).comp singleMap)

private theorem tensorToDirectSumPower_ι (x : Additive Rˣ) :
    tensorToDirectSumPower (R := R) (TensorAlgebra.ι ℤ x) =
      DirectSum.of (fun k ↦ TensorPower ℤ k (Additive Rˣ)) 1
        (PiTensorProduct.tprod ℤ (fun _ : Fin 1 ↦ x)) := by
  rw [tensorToDirectSumPower, TensorAlgebra.lift_ι_apply]; rfl

private theorem tensorToDirectSumPower_list_prod :
    ∀ {n : ℕ} (u : Fin n → Rˣ),
      tensorToDirectSumPower (R := R)
          (List.ofFn fun i ↦ TensorAlgebra.ι ℤ (Additive.ofMul (u i))).prod =
        DirectSum.of (fun k ↦ TensorPower ℤ k (Additive Rˣ)) n
          (PiTensorProduct.tprod ℤ (fun i ↦ Additive.ofMul (u i)))
  | 0, u => by
    rw [List.ofFn_zero, List.prod_nil, map_one]
    change DirectSum.of (fun k ↦ TensorPower ℤ k (Additive Rˣ)) 0
      (GradedMonoid.GOne.one (A := fun k ↦ TensorPower ℤ k (Additive Rˣ))) = _
    congr 1; rw [TensorPower.gOne_def]; congr 1; exact funext fun i ↦ i.elim0
  | n + 1, u => by
    rw [List.ofFn_succ, List.prod_cons, map_mul, tensorToDirectSumPower_ι]
    have htail := tensorToDirectSumPower_list_prod (u ∘ Fin.succ)
    change _ * tensorToDirectSumPower
      (List.ofFn fun i ↦ TensorAlgebra.ι ℤ (Additive.ofMul ((u ∘ Fin.succ) i))).prod = _
    rw [htail, DirectSum.of_mul_of, TensorPower.tprod_mul_tprod]
    refine DirectSum.of_eq_of_gradedMonoid_eq
      (TensorPower.gradedMonoid_eq_of_cast (Nat.add_comm 1 n) (by
        change TensorPower.cast ℤ (Additive Rˣ) (Nat.add_comm 1 n)
            (PiTensorProduct.tprod ℤ (Fin.append (fun _ : Fin 1 ↦ Additive.ofMul (u 0))
              (fun i : Fin n ↦ Additive.ofMul ((u ∘ Fin.succ) i)))) =
          PiTensorProduct.tprod ℤ (fun i ↦ Additive.ofMul (u i))
        rw [TensorPower.cast_tprod]; congr 1; funext k
        refine Fin.cases (by change Fin.append _ _ (Fin.castAdd n 0) = _; rw [Fin.append_left])
          (fun i ↦ ?_) k
        have hidx : (Fin.cast (Nat.add_comm 1 n).symm i.succ : Fin (1 + n)) = Fin.natAdd 1 i :=
          Fin.ext (by simp [Nat.add_comm])
        rw [Function.comp_apply, hidx, Fin.append_right]; rfl))

private theorem lift_comp_tensorToDirectSumPower_mul_steinberg {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ)
    (u v : Rˣ) (huv : (u : R) + (v : R) = 1)
    (A B : ⨁ k : ℕ, TensorPower ℤ k (Additive Rˣ)) :
    PiTensorProduct.lift hΦ.toMultilinearMap
      ((A * (DirectSum.of (fun k ↦ TensorPower ℤ k (Additive Rˣ)) 1
          (PiTensorProduct.tprod ℤ (fun _ : Fin 1 ↦ Additive.ofMul u)) *
        DirectSum.of (fun k ↦ TensorPower ℤ k (Additive Rˣ)) 1
          (PiTensorProduct.tprod ℤ (fun _ : Fin 1 ↦ Additive.ofMul v))) * B) n) = 0 := by
  let TP := fun k ↦ TensorPower ℤ k (Additive Rˣ)
  let mid := Fin.append (fun _ : Fin 1 ↦ Additive.ofMul u) (fun _ : Fin 1 ↦ Additive.ofMul v)
  have hmid : DirectSum.of TP 1 (PiTensorProduct.tprod ℤ (fun _ : Fin 1 ↦ Additive.ofMul u)) *
      DirectSum.of TP 1 (PiTensorProduct.tprod ℤ (fun _ : Fin 1 ↦ Additive.ofMul v)) =
      DirectSum.of TP 2 (PiTensorProduct.tprod ℤ mid) := by
    rw [DirectSum.of_mul_of, TensorPower.tprod_mul_tprod]
  rw [hmid]
  induction A using DirectSum.induction_on with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [add_mul, map_add, ih₁, ih₂]
  | of ja xa =>
    induction B using DirectSum.induction_on with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp [mul_add, map_add, ih₁, ih₂]
    | of jb yb =>
      induction xa using PiTensorProduct.induction_on with
      | add _ _ ih₁ ih₂ => simp only [map_add, add_mul, DirectSum.add_apply, ih₁, ih₂, add_zero]
      | smul_tprod ra fa =>
        induction yb using PiTensorProduct.induction_on with
        | add _ _ ih₁ ih₂ => simp only [map_add, mul_add, DirectSum.add_apply, ih₁, ih₂, add_zero]
        | smul_tprod rb fb =>
          have h1 : DirectSum.of TP ja (ra • PiTensorProduct.tprod ℤ fa) *
              DirectSum.of TP 2 (PiTensorProduct.tprod ℤ mid) *
              DirectSum.of TP jb (rb • PiTensorProduct.tprod ℤ fb) =
              (ra * rb) • DirectSum.of TP (ja + 2 + jb)
                (PiTensorProduct.tprod ℤ (Fin.append (Fin.append fa mid) fb)) := by
            rw [DirectSum.of_smul, DirectSum.of_smul, smul_mul_assoc, smul_mul_assoc,
              mul_smul_comm, smul_smul, DirectSum.of_mul_of, DirectSum.of_mul_of,
              TensorPower.tprod_mul_tprod, TensorPower.tprod_mul_tprod]
          rw [h1, DirectSum.smul_apply, map_zsmul]
          by_cases hdeg : ja + 2 + jb = n
          · subst hdeg
            rw [DirectSum.of_eq_same, PiTensorProduct.lift.tprod]
            have hzero : hΦ.toMultilinearMap (Fin.append (Fin.append fa mid) fb) = 0 := by
              refine hΦ.2 _ ja (by omega) ?_
              have hi0 : (⟨ja, by omega⟩ : Fin (ja + 2 + jb)) =
                  Fin.castAdd jb (Fin.natAdd ja (Fin.castAdd 1 (0 : Fin 1))) := rfl
              have hi1 : (⟨ja + 1, by omega⟩ : Fin (ja + 2 + jb)) =
                  Fin.castAdd jb (Fin.natAdd ja (Fin.natAdd 1 (0 : Fin 1))) := Fin.ext (by simp)
              change ((Additive.toMul (Fin.append (Fin.append fa mid) fb ⟨ja, _⟩) : Rˣ) : R) +
                ((Additive.toMul (Fin.append (Fin.append fa mid) fb ⟨ja + 1, _⟩) : Rˣ) : R) = 1
              rw [hi0, hi1, Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]
              simp only [mid, Fin.append_left, Fin.append_right, toMul_ofMul]; exact huv
            rw [hzero, smul_zero]
          · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdeg), map_zero, smul_zero]

private noncomputable def tensorSteinbergLift {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) :
    TensorAlgebra ℤ (Additive Rˣ) →+ G :=
  ((PiTensorProduct.lift hΦ.toMultilinearMap).toAddMonoidHom.comp
    (DirectSum.component ℤ ℕ (fun k ↦ TensorPower ℤ k (Additive Rˣ)) n).toAddMonoidHom).comp
      (tensorToDirectSumPower (R := R)).toAddMonoidHom

private theorem tensorSteinbergLift_eq_zero_of_mem_steinbergIdeal {G : Type*} [AddCommGroup G]
    {n : ℕ} {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ)
    {x : TensorAlgebra ℤ (Additive Rˣ)} (hx : x ∈ steinbergIdeal R) :
    tensorSteinbergLift hΦ x = 0 := by
  have hall : ∀ a b : TensorAlgebra ℤ (Additive Rˣ), tensorSteinbergLift hΦ (a * x * b) = 0 := by
    rw [steinbergIdeal_def, steinbergTwoSidedIdeal_def, TwoSidedIdeal.mem_asIdeal] at hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem z hz =>
      obtain ⟨u, v, huv, rfl⟩ := (mem_steinbergRelators_iff R).mp hz
      intro a b
      change PiTensorProduct.lift hΦ.toMultilinearMap
        ((tensorToDirectSumPower (a * (TensorAlgebra.ι ℤ (Additive.ofMul u) *
          TensorAlgebra.ι ℤ (Additive.ofMul v)) * b)) n) = 0
      rw [map_mul, map_mul, map_mul, tensorToDirectSumPower_ι, tensorToDirectSumPower_ι]
      exact lift_comp_tensorToDirectSumPower_mul_steinberg hΦ u v huv _ _
    | zero => intro _ _; simp
    | add _ _ _ _ ihx ihy => intro a b; rw [mul_add, add_mul, map_add, ihx a b, ihy a b, add_zero]
    | neg _ _ ih => intro a b; rw [mul_neg, neg_mul, map_neg, ih a b, neg_zero]
    | left_absorb c x _ ih => intro a b; rw [← mul_assoc a c x]; exact ih (a * c) b
    | right_absorb x c _ ih =>
      intro a b; rw [← mul_assoc a c x, mul_assoc (a * c) x b]; exact ih a (x * b)
  simpa using hall 1 1

private noncomputable def liftMilnorKAlgebra {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) :
    MilnorKAlgebra R →+ G :=
  QuotientAddGroup.lift (steinbergIdeal R).toAddSubgroup (tensorSteinbergLift hΦ)
    fun _ hx ↦ AddMonoidHom.mem_ker.mpr
      (tensorSteinbergLift_eq_zero_of_mem_steinbergIdeal hΦ hx)

private theorem liftMilnorKAlgebra_mk {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ)
    (y : TensorAlgebra ℤ (Additive Rˣ)) :
    liftMilnorKAlgebra hΦ (MilnorKAlgebra.mk R y) = tensorSteinbergLift hΦ y := by
  rw [MilnorKAlgebra.mk_eq_quotientMk]; rfl

/-- **Degree-$n$ multilinear Steinberg universal property**: any degree-$n$ multilinear Steinberg
map $\Phi : (R^\times)^n \to G$ descends to an additive homomorphism $K_n^{\mathrm{M}}(R) \to_+ G$
sending $\{u_0, \dots, u_{n-1}\} \mapsto \Phi(u)$. -/
noncomputable def IsMultilinearSteinbergMap.liftMilnorK {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) :
    MilnorKGroup R n →+ G :=
  (liftMilnorKAlgebra hΦ).comp (MilnorKAlgebra.homogeneous R n).subtype.toAddMonoidHom

/-- Evaluating the universal lift `hΦ.liftMilnorK` on the degree-$n$ symbol
$\{u_0, \dots, u_{n-1}\}$ recovers $\Phi(u)$. -/
@[simp, grind =] theorem IsMultilinearSteinbergMap.liftMilnorK_symbol {G : Type*} [AddCommGroup G]
    {n : ℕ} {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ) (u : Fin n → Rˣ) :
    hΦ.liftMilnorK (symbol u) = Φ u := by
  have hcoe : (symbol u : MilnorKAlgebra R) =
      MilnorKAlgebra.mk R (List.ofFn fun i ↦ TensorAlgebra.ι ℤ (Additive.ofMul (u i))).prod := by
    rw [coe_symbol, map_list_prod, List.map_ofFn]
    congr 2; funext i; exact ofUnit_def (u i)
  rw [IsMultilinearSteinbergMap.liftMilnorK, AddMonoidHom.comp_apply]
  change liftMilnorKAlgebra hΦ (symbol u : MilnorKAlgebra R) = Φ u
  rw [hcoe, liftMilnorKAlgebra_mk]
  change PiTensorProduct.lift hΦ.toMultilinearMap
    ((tensorToDirectSumPower
      (List.ofFn fun i ↦ TensorAlgebra.ι ℤ (Additive.ofMul (u i))).prod) n) = Φ u
  rw [tensorToDirectSumPower_list_prod, DirectSum.of_eq_same, PiTensorProduct.lift.tprod]
  change Φ (fun i ↦ Additive.toMul (Additive.ofMul (u i))) = Φ u
  simp

/-- Uniqueness of the universal $K_n^{\mathrm{M}}(R)$ lift of a multilinear Steinberg map. -/
theorem IsMultilinearSteinbergMap.liftMilnorK_unique {G : Type*} [AddCommGroup G] {n : ℕ}
    {Φ : (Fin n → Rˣ) → G} (hΦ : IsMultilinearSteinbergMap Φ)
    (ψ : MilnorKGroup R n →+ G) (hψ : ∀ u : Fin n → Rˣ, ψ (symbol u) = Φ u) :
    ψ = hΦ.liftMilnorK :=
  hom_ext_symbol fun u ↦ (hψ u).trans (hΦ.liftMilnorK_symbol u).symm

/-- Non-vacuity witness for `MilnorKTheory.IsMultilinearSteinbergMap` on the nontrivial target
$K_2^{\mathrm{M}}(\mathbb{Q})$. -/
theorem exists_nontrivial_isMultilinearSteinbergMap :
    ∃ (G : Type) (inst : AddCommGroup G),
      Nontrivial G ∧ ∃ Φ : (Fin 2 → ℚˣ) → G, @IsMultilinearSteinbergMap ℚ _ G inst 2 Φ :=
  ⟨MilnorKGroup ℚ 2, inferInstance, instNontrivialMilnorKGroupRatTwo,
    symbol, isMultilinearSteinbergMap_symbol 2⟩

/-- Non-tautology witness for `MilnorKTheory.IsMultilinearSteinbergMap` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isMultilinearSteinbergMap :
    ∃ (G : Type) (inst : AddCommGroup G),
      Nontrivial G ∧ ∃ Φ : (Fin 2 → ℚˣ) → G, ¬ @IsMultilinearSteinbergMap ℚ _ G inst 2 Φ := by
  refine ⟨ℤ, inferInstance, inferInstance, fun _ ↦ 1, fun h ↦ ?_⟩
  have h1 := h.1 (fun _ ↦ 1) 0 1 1
  norm_num at h1

end MultilinearSteinberg

end MilnorKTheory
