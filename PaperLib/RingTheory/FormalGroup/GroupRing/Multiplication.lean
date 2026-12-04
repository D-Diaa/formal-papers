module

public import PaperLib.RingTheory.FormalGroup.GroupRing.Basic
public import TauCeti.RingTheory.FormalGroup.AddInv

import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Formal-Group Multiplication, Ring Structure, and Substitution Transport

This module defines the bivariate duality pairing `FormalGroup.GroupRing.pairing₂` on
`F.GroupRing ⊗[R] F.GroupRing`, the formal-group multiplication `*` and linear antipode
`antipodeLinearMap` on `F.GroupRing`, substitution transport identities for both operations,
filtration and leading-binomial coordinate formulas, and the `Semiring`, `Algebra R`, `Ring`, and
(under `[F.IsComm]`) `CommRing` structures on `F.GroupRing`.

## Main declarations

- `FormalGroup.GroupRing.pairing₂`, `FormalGroup.GroupRing.pairing₂_X_pow_mul`,
  `FormalGroup.GroupRing.ext_pairing₂_X_pow`, `FormalGroup.GroupRing.pairing₂_eq_zero_iff_left`:
  bivariate coefficient pairing on `R[F] ⊗[R] R[F]` and separation by bivariate monomials and power
  series.
- `FormalGroup.GroupRing.instOne`, `FormalGroup.GroupRing.mulLinearMap`,
  `FormalGroup.GroupRing.instMul`, `FormalGroup.GroupRing.basisElem_mul_basisElem`,
  `FormalGroup.GroupRing.antipodeLinearMap`: multiplicative unit `1 = β_0`, formal-group
  multiplication `β_i * β_j = ∑_{n ≤ i + j} ([X^i Y^j] F^n) • β_n`, and the linear antipode
  `S_F(β_k) = ∑_{n ≤ k} ([X^k] i_F^n) • β_n`.
- `FormalGroup.GroupRing.pairing_mul`, `FormalGroup.GroupRing.pairing_antipodeLinearMap`:
  bivariate and univariate substitution transport identities `⟨x * y, f⟩ = ⟨x ⊗ y, f(F(X, Y))⟩` and
  `⟨S_F(x), f⟩ = ⟨x, f(i_F(X))⟩`.
- `FormalGroup.GroupRing.coeff_basisElem_mul`, `FormalGroup.GroupRing.coeff_basisElem_mul_of_lt`,
  `FormalGroup.GroupRing.coeff_add_basisElem_mul`, `FormalGroup.GroupRing.coeff_one_basisElem_mul`:
  coordinate formula, filtration vanishing above degree `i + j`, leading binomial coefficient
  `(i + j).choose i`, and degree-`1` structure-constant recovery.
- `FormalGroup.GroupRing.instSemiring`, `FormalGroup.GroupRing.instAlgebra`,
  `FormalGroup.GroupRing.instRing`, `FormalGroup.GroupRing.instCommRing`: associative unital
  `R`-algebra and ring structures on `F.GroupRing`, upgrading to `CommRing` under `[F.IsComm]`.
-/

@[expose] public section

open scoped TensorProduct

namespace FormalGroup

noncomputable section

section SubstHelpers

variable {R : Type*} [CommRing R]

private lemma monomial_X0_pow_X1_pow {A : Type*} [CommSemiring A] (a b : ℕ) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) ^ a * MvPowerSeries.X 1 ^ b =
      MvPowerSeries.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  ext d
  rw [MvPowerSeries.coeff_monomial,
    show (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) ^ a * MvPowerSeries.X 1 ^ b =
      ((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) A) :
        MvPowerSeries (Fin 2) A) by simp,
    MvPolynomial.coeff_coe]
  have hp : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) A) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hp, MvPolynomial.coeff_monomial]
  by_cases hd : d = Finsupp.single 0 a + Finsupp.single 1 b
  · subst hd; simp
  · rw [ite_eq_right hd, ite_eq_right (Ne.symm hd)]

private lemma finsum_finTwo_eq_sum_range (H : MvPowerSeries (Fin 2) R) (c : ℕ → R) (N k : ℕ)
    (hc : ∀ n, N ≤ n → c n = 0) :
    (∑ᶠ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d H * (if d 1 = k then c (d 0) else 0)) =
      ∑ n ∈ Finset.range N,
        MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) H * c n := by
  let emb : ℕ ↪ (Fin 2 →₀ ℕ) := ⟨fun n ↦ Finsupp.single 0 n + Finsupp.single 1 k,
    fun a b hab ↦ by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hab⟩
  have hemb (n : ℕ) : emb n = Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k := rfl
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range N).map emb)]
  · simp [Finset.sum_map, hemb]
  · intro d hd
    rw [Function.mem_support] at hd
    by_cases hdk : d 1 = k
    · rw [ite_eq_left hdk] at hd
      have hn : d 0 < N := by
        by_contra! hle
        exact hd (by rw [hc (d 0) hle, mul_zero])
      rw [Finset.coe_map, Set.mem_image]
      refine ⟨d 0, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), ?_⟩
      ext s; fin_cases s <;> simp [hemb, hdk]
    · exact (hd (by rw [ite_eq_right hdk, mul_zero])).elim

private lemma coeff_subst_cons_left (F : FormalGroup R) (H : MvPowerSeries (Fin 2) R)
    (i j k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 k)
      (H.subst ![F.toPowerSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1],
        MvPowerSeries.X 2]) =
    ∑ n ∈ Finset.range (i + j + 1),
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) H *
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (F.toPowerSeries ^ n) := by
  have ha := MvPowerSeries.HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 F.zero_constantCoeff
  have h01 : MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1] :=
    MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1)
  rw [MvPowerSeries.coeff_subst ha]
  set e : Fin 3 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k
  have hterm (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff e (d.prod fun s m ↦
        ![F.toPowerSeries.subst ![MvPowerSeries.X (0 : Fin 3), MvPowerSeries.X 1],
          MvPowerSeries.X (2 : Fin 3)] s ^ m) =
      if d 1 = k then
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (F.toPowerSeries ^ d 0)
      else 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← MvPowerSeries.subst_pow h01, MvPowerSeries.coeff_mul]
    by_cases hdk : d 1 = k
    · subst hdk
      rw [Finset.sum_eq_single (Finsupp.single 0 i + Finsupp.single 1 j, Finsupp.single 2 (d 1))]
      · simp [MvPowerSeries.coeff_subst_X_zero_X_one, MvPowerSeries.coeff_X_pow]
      · intro pq hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        rw [MvPowerSeries.coeff_X_pow]
        split_ifs with hq
        · exact (hne (Prod.ext
            (by rw [hq] at hpq; simpa [e, add_assoc] using add_right_cancel hpq) hq)).elim
        · exact mul_zero _
      · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr rfl)).elim
    · rw [ite_eq_right hdk]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      rw [MvPowerSeries.coeff_subst_X_zero_X_one, MvPowerSeries.coeff_X_pow]
      split_ifs with hp2 hq
      · exact (hdk (by simpa [e, hp2, hq] using congrArg (fun u : Fin 3 →₀ ℕ ↦ u 2) hpq)).elim
      all_goals simp
  simp_rw [hterm, smul_eq_mul]
  refine finsum_finTwo_eq_sum_range H _ (i + j + 1) k fun n hn ↦
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero n F.zero_constantCoeff))
  simpa using (show (i + j : ℕ∞) < n by exact_mod_cast hn)

private lemma coeff_subst_cons_right (F : FormalGroup R) (H : MvPowerSeries (Fin 2) R)
    (i j k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 k)
      (H.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R),
        F.toPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]]) =
    ∑ n ∈ Finset.range (j + k + 1),
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 n) H *
        MvPowerSeries.coeff (Finsupp.single 0 j + Finsupp.single 1 k) (F.toPowerSeries ^ n) := by
  let σ : Fin 3 ≃ Fin 3 :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := fun s ↦ by fin_cases s <;> rfl
      right_inv := fun s ↦ by fin_cases s <;> rfl }
  have ha1 := MvPowerSeries.HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 F.zero_constantCoeff
  have h01 : MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1] :=
    MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1)
  have hren : MvPowerSeries.HasSubst (MvPowerSeries.X (R := R) ∘ σ.symm.toEmbedding) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  have hH : H.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R),
      F.toPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] =
      MvPowerSeries.rename (R := R) σ.symm.toEmbedding
        ((H.subst ![(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 0]).subst
          ![F.toPowerSeries.subst
            ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1],
            MvPowerSeries.X 2]) := by
    have hcomp : MvPowerSeries.HasSubst
        (fun s : Fin 2 ↦ MvPowerSeries.subst
          ![F.toPowerSeries.subst
            ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1],
            MvPowerSeries.X (2 : Fin 3)]
          (![(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 0] s)) := by
      refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
      fin_cases s
      · simp [MvPowerSeries.subst_X ha1]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          MvPowerSeries.subst_X ha1, Matrix.cons_val_zero]
        rw [MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero h01
          (fun t ↦ by fin_cases t <;> simp) F.toPowerSeries, F.zero_constantCoeff, map_zero]
    rw [MvPowerSeries.subst_comp_subst_apply MvPowerSeries.HasSubst.X_X ha1,
      MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply hcomp hren]
    congr 1; funext s; fin_cases s
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Function.comp_apply, MvPowerSeries.subst_X ha1,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPowerSeries.subst_X hren]
      rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        MvPowerSeries.subst_X ha1, Matrix.cons_val_zero,
        MvPowerSeries.subst_comp_subst_apply h01 hren]
      congr 1; funext t; fin_cases t <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, MvPowerSeries.subst_X hren, Function.comp_apply] <;> rfl
  have hemb : Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 k =
      (Finsupp.single (0 : Fin 3) j + Finsupp.single 1 k + Finsupp.single 2 i).embDomain
        σ.symm.toEmbedding := by
    ext s; fin_cases s <;> simp [σ]
  rw [hH, hemb, MvPowerSeries.coeff_embDomain_rename, coeff_subst_cons_left]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [MvPowerSeries.coeff_subst_X_one_X_zero]; simp

end SubstHelpers

namespace GroupRing

variable {R : Type*} [CommRing R]

private theorem constr_basisElem (F : FormalGroup R) {M : Type*} [AddCommMonoid M] [Module R M]
    (v : ℕ → M) (k : ℕ) :
    (basis F).constr R v (basisElem F k) = v k := by
  rw [← basis_apply, Module.Basis.constr_basis]

/-! ### 1. Bivariate Pairing, Formal-Group Multiplication, and Linear Antipode -/

/-- Bivariate coefficient pairing `(R[F] ⊗[R] R[F]) →ₗ[R] MvPowerSeries (Fin 2) R →ₗ[R] R`
determined on basis tensors by `⟨β_i ⊗ β_j, H⟩ = [X^i Y^j] H(X, Y)`. -/
def pairing₂ (F : FormalGroup R) :
    (F.GroupRing ⊗[R] F.GroupRing) →ₗ[R] MvPowerSeries (Fin 2) R →ₗ[R] R :=
  TensorProduct.lift ((basis F).constr R fun i ↦ (basis F).constr R fun j ↦
    MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j))

/-- Definitional formula for the bivariate pairing `pairing₂ F`. -/
theorem pairing₂_def (F : FormalGroup R) :
    pairing₂ F = TensorProduct.lift ((basis F).constr R fun i ↦ (basis F).constr R fun j ↦
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) := rfl

/-- Evaluating `pairing₂ F` on a basis tensor `β_i ⊗ β_j` extracts the `(i, j)`-coefficient of a
bivariate power series. -/
@[simp, grind =]
theorem pairing₂_basisElem_tmul (F : FormalGroup R) (i j : ℕ) (H : MvPowerSeries (Fin 2) R) :
    pairing₂ F (basisElem F i ⊗ₜ[R] basisElem F j) H =
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H := by
  simp [pairing₂, constr_basisElem]

/-- Pairing a tensor `z ∈ R[F] ⊗[R] R[F]` against `X_0^a X_1^b` extracts its `(a, b)`-coordinate
in the tensor-square basis `{β_i ⊗ β_j}` (equivalently `(⟨-, X^a⟩ ⊗ ⟨-, X^b⟩)(z)`). -/
@[simp, grind =]
theorem pairing₂_X_pow_mul (F : FormalGroup R) (z : F.GroupRing ⊗[R] F.GroupRing) (a b : ℕ) :
    pairing₂ F z ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b) =
      (((basis F).tensorProduct (basis F)).repr z) (a, b) := by
  let b₂ : Module.Basis (ℕ × ℕ) R (F.GroupRing ⊗[R] F.GroupRing) :=
    (basis F).tensorProduct (basis F)
  let L : (F.GroupRing ⊗[R] F.GroupRing) →ₗ[R] R :=
    (pairing₂ F).flip ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b)
  let Rmap : (F.GroupRing ⊗[R] F.GroupRing) →ₗ[R] R :=
    (Finsupp.lapply (a, b)).comp b₂.repr.toLinearMap
  change L z = Rmap z
  refine LinearMap.congr_fun (b₂.ext fun ⟨i, j⟩ ↦ ?_) z
  simp only [L, Rmap, b₂, Module.Basis.tensorProduct_apply, basis_apply, LinearMap.flip_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, pairing₂_basisElem_tmul,
    monomial_X0_pow_X1_pow, MvPowerSeries.coeff_monomial,
    Module.Basis.tensorProduct_repr_tmul_apply, repr_basis_apply, coeff_basisElem, smul_eq_mul]
  have heq : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j =
      Finsupp.single 0 a + Finsupp.single 1 b) ↔ i = a ∧ j = b := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha', hb'⟩ ↦ by subst ha' hb'; rfl⟩
    · simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    · simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
  simp only [heq]; split_ifs <;> simp_all

/-- Separation of `R[F] ⊗[R] R[F]` by bivariate monomials `X_0^a X_1^b`. -/
theorem ext_pairing₂_X_pow {F : FormalGroup R} {z w : F.GroupRing ⊗[R] F.GroupRing}
    (h : ∀ a b : ℕ,
      pairing₂ F z ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b) =
        pairing₂ F w ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b)) :
    z = w := by
  apply ((basis F).tensorProduct (basis F)).repr.injective
  ext ⟨a, b⟩
  rw [← pairing₂_X_pow_mul, ← pairing₂_X_pow_mul]
  exact h a b

/-- Separation of `R[F] ⊗[R] R[F]` by all bivariate power series in `R⟦X, Y⟧`. -/
theorem pairing₂_eq_zero_iff_left {F : FormalGroup R} {z : F.GroupRing ⊗[R] F.GroupRing} :
    (∀ H : MvPowerSeries (Fin 2) R, pairing₂ F z H = 0) ↔ z = 0 := by
  refine ⟨fun h ↦ ext_pairing₂_X_pow fun a b ↦ ?_, fun hz H ↦ by simp [hz]⟩
  rw [h ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b),
    map_zero, LinearMap.zero_apply]

/-- Multiplicative identity `1 = β_0` on `F.GroupRing`. -/
instance instOne (F : FormalGroup R) : One F.GroupRing := ⟨basisElem F 0⟩

/-- The multiplicative identity of `F.GroupRing` is the zeroth basis element `basisElem F 0`. -/
theorem one_def (F : FormalGroup R) : (1 : F.GroupRing) = basisElem F 0 := rfl

/-- The `k`-th coordinate of `1 : F.GroupRing` is `1` if `k = 0` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_one (F : FormalGroup R) (k : ℕ) :
    coeff F k (1 : F.GroupRing) = if k = 0 then 1 else 0 := by
  simp [one_def, eq_comm]

/-- `R`-bilinear formal-group multiplication map on `F.GroupRing`, sending `(β_i, β_j)` to
`∑_{n = 0}^{i + j} ([X^i Y^j] F(X, Y)^n) • β_n`. -/
def mulLinearMap (F : FormalGroup R) : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] F.GroupRing :=
  (basis F).constr R fun i ↦ (basis F).constr R fun j ↦
    ∑ n ∈ Finset.range (i + j + 1),
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (F.toPowerSeries ^ n) •
        basisElem F n

/-- Definitional formula for the `R`-bilinear multiplication map `mulLinearMap F`. -/
theorem mulLinearMap_def (F : FormalGroup R) :
    mulLinearMap F = (basis F).constr R fun i ↦ (basis F).constr R fun j ↦
      ∑ n ∈ Finset.range (i + j + 1),
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (F.toPowerSeries ^ n) •
          basisElem F n := rfl

/-- Formal-group multiplication `*` on `F.GroupRing`. -/
instance instMul (F : FormalGroup R) : Mul F.GroupRing := ⟨fun x y ↦ mulLinearMap F x y⟩

/-- Multiplication in `F.GroupRing` is given by `mulLinearMap F`. -/
theorem mul_def (F : FormalGroup R) (x y : F.GroupRing) : x * y = mulLinearMap F x y := rfl

/-- Evaluating `mulLinearMap F` computes multiplication in `F.GroupRing`. -/
@[simp, grind =]
theorem mulLinearMap_apply (F : FormalGroup R) (x y : F.GroupRing) :
    mulLinearMap F x y = x * y := rfl

/-- Explicit basis expansion of the product `basisElem F i * basisElem F j` in `F.GroupRing`. -/
theorem basisElem_mul_basisElem (F : FormalGroup R) (i j : ℕ) :
    basisElem F i * basisElem F j =
      ∑ n ∈ Finset.range (i + j + 1),
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (F.toPowerSeries ^ n) •
          basisElem F n := by
  simp [← mulLinearMap_apply, mulLinearMap, constr_basisElem]

/-- `R`-linear antipode map `S_F : R[F] →ₗ[R] R[F]` sending `β_k` to
`∑_{n = 0}^k ([X^k] i_F(X)^n) • β_n`. -/
def antipodeLinearMap (F : FormalGroup R) : F.GroupRing →ₗ[R] F.GroupRing :=
  (basis F).constr R fun k ↦
    ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (F.addInvX ^ n) • basisElem F n

/-- Definitional formula for the `R`-linear antipode map `antipodeLinearMap F`. -/
theorem antipodeLinearMap_def (F : FormalGroup R) :
    antipodeLinearMap F = (basis F).constr R fun k ↦
      ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (F.addInvX ^ n) • basisElem F n := rfl

/-- Explicit basis expansion of `antipodeLinearMap F (basisElem F k)`. -/
theorem antipodeLinearMap_basisElem (F : FormalGroup R) (k : ℕ) :
    antipodeLinearMap F (basisElem F k) =
      ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (F.addInvX ^ n) • basisElem F n := by
  simp [antipodeLinearMap, constr_basisElem]

/-! ### 2. Substitution Transport, Filtration Bounds, and Ring/Algebra Structures -/

/-- **Bivariate substitution transport**: pairing `x * y` against `f ∈ R⟦X⟧` equals pairing
`x ⊗ y` against `f(F(X, Y)) ∈ R⟦X, Y⟧`. -/
theorem pairing_mul (F : FormalGroup R) (x y : F.GroupRing) (f : PowerSeries R) :
    pairing F (x * y) f = pairing₂ F (x ⊗ₜ[R] y) (PowerSeries.subst F.toPowerSeries f) := by
  let L : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] R :=
    (mulLinearMap F).compr₂ ((pairing F).flip f)
  let Rmap : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] R :=
    (TensorProduct.mk R F.GroupRing F.GroupRing).compr₂
      ((pairing₂ F).flip (PowerSeries.subst F.toPowerSeries f))
  change L x y = Rmap x y
  refine LinearMap.congr_fun
    (LinearMap.congr_fun (linearMap_ext fun i ↦ linearMap_ext fun j ↦ ?_) x) y
  simp only [L, Rmap, LinearMap.compr₂_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, mulLinearMap, constr_basisElem, map_sum, map_smul,
    pairing_basisElem, pairing₂_basisElem_tmul, smul_eq_mul]
  rw [PowerSeries.coeff_subst_eq_sum_range_degree F.zero_constantCoeff f
    (Finsupp.single 0 i + Finsupp.single 1 j)]
  have hdeg : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).degree = i + j := by simp
  rw [hdeg]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul, mul_comm]

/-- **Univariate substitution transport** (linear-map form): pairing `S_F(x)` against `f ∈ R⟦X⟧`
equals pairing `x` against `f(i_F(X))`. -/
theorem pairing_antipodeLinearMap (F : FormalGroup R) (x : F.GroupRing) (f : PowerSeries R) :
    pairing F (antipodeLinearMap F x) f = pairing F x (PowerSeries.subst F.addInvX f) := by
  refine LinearMap.congr_fun (linearMap_ext (F := F) (M := R)
    (φ := ((pairing F).flip f).comp (antipodeLinearMap F))
    (ψ := (pairing F).flip (PowerSeries.subst F.addInvX f)) fun k ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, antipodeLinearMap, constr_basisElem,
    map_sum, map_smul, pairing_basisElem, smul_eq_mul]
  rw [PowerSeries.coeff_subst_eq_sum_range f F.constantCoeff_addInvX k]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Coordinate formula for `β_i * β_j` at index `n`. -/
theorem coeff_basisElem_mul (F : FormalGroup R) (i j n : ℕ) :
    coeff F n (basisElem F i * basisElem F j) =
      if n ≤ i + j then
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (F.toPowerSeries ^ n)
      else 0 := by
  rw [basisElem_mul_basisElem, map_sum]
  simp only [map_smul, coeff_basisElem, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : n ≤ i + j
  · rw [ite_eq_left h, Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).elim
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    simp [show m ≠ n by omega]

/-- **Filtration bound**: `[n](β_i * β_j) = 0` whenever `i + j < n`. -/
@[simp, grind =]
theorem coeff_basisElem_mul_of_lt {F : FormalGroup R} {i j n : ℕ} (h : i + j < n) :
    coeff F n (basisElem F i * basisElem F j) = 0 := by
  rw [coeff_basisElem_mul, ite_eq_right (by omega)]

/-- **Leading binomial term**: `[i + j](β_i * β_j) = (i + j).choose i` over any commutative ring
`R` and for any (not necessarily commutative) formal group law `F`. -/
@[simp, grind =]
theorem coeff_add_basisElem_mul (F : FormalGroup R) (i j : ℕ) :
    coeff F (i + j) (basisElem F i * basisElem F j) = (i + j).choose i := by
  rw [coeff_basisElem_mul, ite_eq_left le_rfl]
  have hdeg : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).degree = i + j := by simp
  have hhom := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j))
    (MvPowerSeries.homogeneousComponent_pow_of_constantCoeff_eq_zero F.zero_constantCoeff (i + j))
  rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left hdeg,
    MvPowerSeries.homogeneousComponent_one_eq_X_add_X F.lin_coeff_X F.lin_coeff_Y] at hhom
  rw [hhom, show (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X 1) ^ (i + j) =
    (((MvPolynomial.X 0 + MvPolynomial.X 1) ^ (i + j) : MvPolynomial (Fin 2) R) :
      MvPowerSeries (Fin 2) R) by simp, MvPolynomial.coeff_coe, MvPolynomial.coeff_add_pow]
  simp

/-- **Degree-one structure constant**: for `1 ≤ i` and `1 ≤ j`,
`[1](β_i * β_j) = [X^i Y^j] F(X, Y)`. -/
theorem coeff_one_basisElem_mul (F : FormalGroup R) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    coeff F 1 (basisElem F i * basisElem F j) =
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) F.toPowerSeries := by
  rw [coeff_basisElem_mul, ite_eq_left (by omega), pow_one]

/-- Associative unital semiring structure on `F.GroupRing`. -/
instance instSemiring (F : FormalGroup R) : Semiring F.GroupRing where
  left_distrib a b c := map_add (mulLinearMap F a) b c
  right_distrib a b c := LinearMap.map_add₂ (mulLinearMap F) a b c
  zero_mul a := LinearMap.map_zero₂ (mulLinearMap F) a
  mul_zero a := map_zero (mulLinearMap F a)
  mul_assoc x y z := by
    let L : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] F.GroupRing :=
      LinearMap.mk₂ R (fun a b ↦ mulLinearMap F (mulLinearMap F a b))
        (fun a₁ a₂ b ↦ by rw [LinearMap.map_add₂, map_add])
        (fun r a b ↦ by rw [LinearMap.map_smul₂, map_smul])
        (fun a b₁ b₂ ↦ by rw [map_add, map_add])
        (fun r a b ↦ by rw [map_smul, map_smul])
    let Rmap : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] F.GroupRing :=
      LinearMap.mk₂ R (fun a b ↦ (mulLinearMap F a).comp (mulLinearMap F b))
        (fun a₁ a₂ b ↦ LinearMap.ext fun c ↦ by simp only [LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.map_add₂])
        (fun r a b ↦ LinearMap.ext fun c ↦ by simp only [LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.map_smul₂])
        (fun a b₁ b₂ ↦ LinearMap.ext fun c ↦ by simp only [LinearMap.add_apply,
          LinearMap.comp_apply, map_add])
        (fun r a b ↦ LinearMap.ext fun c ↦ by simp only [LinearMap.smul_apply,
          LinearMap.comp_apply, map_smul])
    change L x y z = Rmap x y z
    refine LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      (linearMap_ext fun i ↦ linearMap_ext fun j ↦ linearMap_ext fun k ↦ ?_) x) y) z
    apply ext_pairing; intro f
    change pairing F (basisElem F i * basisElem F j * basisElem F k) f =
      pairing F (basisElem F i * (basisElem F j * basisElem F k)) f
    rw [pairing_mul, pairing_mul]
    have hL : pairing₂ F ((basisElem F i * basisElem F j) ⊗ₜ[R] basisElem F k)
        (PowerSeries.subst F.toPowerSeries f) =
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 k)
          ((PowerSeries.subst F.toPowerSeries f).subst
            ![F.toPowerSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1],
              MvPowerSeries.X 2]) := by
      rw [coeff_subst_cons_left, basisElem_mul_basisElem, TensorProduct.sum_tmul, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply, pairing₂_basisElem_tmul,
        smul_eq_mul, mul_comm]
    have hR : pairing₂ F (basisElem F i ⊗ₜ[R] (basisElem F j * basisElem F k))
        (PowerSeries.subst F.toPowerSeries f) =
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 k)
          ((PowerSeries.subst F.toPowerSeries f).subst
            ![MvPowerSeries.X 0,
              F.toPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]]) := by
      rw [coeff_subst_cons_right, basisElem_mul_basisElem, TensorProduct.tmul_sum, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, pairing₂_basisElem_tmul,
        smul_eq_mul, mul_comm]
    rw [hL, hR]
    have haL := MvPowerSeries.HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 F.zero_constantCoeff
    have haR := MvPowerSeries.HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 F.zero_constantCoeff
    have hF : PowerSeries.HasSubst F.toPowerSeries := .of_constantCoeff_zero F.zero_constantCoeff
    rw [MvPowerSeries.subst_powerSeriesSubst haL hF, MvPowerSeries.subst_powerSeriesSubst haR hF,
      F.assoc' (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1) (PowerSeries.HasSubst.X 2)]
  one_mul x := by
    refine LinearMap.congr_fun (linearMap_ext (F := F) (M := F.GroupRing)
      (φ := mulLinearMap F (basisElem F 0)) (ψ := LinearMap.id) fun j ↦ ?_) x
    apply ext_pairing; intro f
    change pairing F (basisElem F 0 * basisElem F j) f = pairing F (basisElem F j) f
    rw [pairing_mul, pairing₂_basisElem_tmul, pairing_basisElem]
    have h0 := MvPowerSeries.coeff_subst_zero_X (PowerSeries.subst F.toPowerSeries f) j
    have hsub := MvPowerSeries.subst_powerSeriesSubst
      (b := ![(0 : PowerSeries R), PowerSeries.X]) MvPowerSeries.HasSubst.zero_X
      (.of_constantCoeff_zero F.zero_constantCoeff) f
    rw [F.zero_add PowerSeries.HasSubst.X', PowerSeries.X_subst] at hsub
    rw [hsub] at h0; simpa using h0.symm
  mul_one x := by
    refine LinearMap.congr_fun (linearMap_ext (F := F) (M := F.GroupRing)
      (φ := (mulLinearMap F).flip (basisElem F 0)) (ψ := LinearMap.id) fun i ↦ ?_) x
    apply ext_pairing; intro f
    change pairing F (basisElem F i * basisElem F 0) f = pairing F (basisElem F i) f
    rw [pairing_mul, pairing₂_basisElem_tmul, pairing_basisElem]
    have h0 := MvPowerSeries.coeff_subst_X_zero (PowerSeries.subst F.toPowerSeries f) i
    have hsub := MvPowerSeries.subst_powerSeriesSubst
      (b := ![(PowerSeries.X : PowerSeries R), 0]) MvPowerSeries.HasSubst.X_zero
      (.of_constantCoeff_zero F.zero_constantCoeff) f
    rw [F.add_zero PowerSeries.HasSubst.X', PowerSeries.X_subst] at hsub
    rw [hsub] at h0; simpa using h0.symm

/-- `R`-algebra structure on `F.GroupRing` with `algebraMap R F.GroupRing r = single F 0 r`. -/
instance instAlgebra (F : FormalGroup R) : Algebra R F.GroupRing :=
  Algebra.ofModule
    (fun r x y ↦ LinearMap.map_smul₂ (mulLinearMap F) r x y)
    (fun r x y ↦ map_smul (mulLinearMap F x) r y)

/-- Associative unital ring structure on `F.GroupRing`. -/
instance instRing (F : FormalGroup R) : Ring F.GroupRing where
  __ := instSemiring F
  __ := instAddCommGroup F
  intCast z := algebraMap R F.GroupRing z
  intCast_ofNat z := by simp only [Int.cast_natCast, map_natCast]
  intCast_negSucc z := by simp

/-- The algebra map `R →+* F.GroupRing` sends `r` to `single F 0 r`. -/
theorem algebraMap_apply (F : FormalGroup R) (r : R) :
    algebraMap R F.GroupRing r = single F 0 r := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_basisElem]

/-- The `k`-th coordinate of `algebraMap R F.GroupRing r` is `r` if `k = 0` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_algebraMap (F : FormalGroup R) (k : ℕ) (r : R) :
    coeff F k (algebraMap R F.GroupRing r) = if k = 0 then r else 0 := by
  simp [algebraMap_apply, eq_comm]

/-- When `F` is a commutative formal group law, `F.GroupRing` is a commutative ring. -/
instance instCommRing (F : FormalGroup R) [F.IsComm] : CommRing F.GroupRing where
  mul_comm x y := by
    apply ext_pairing; intro f
    rw [pairing_mul, pairing_mul]
    let L : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] R :=
      (TensorProduct.mk R F.GroupRing F.GroupRing).compr₂
        ((pairing₂ F).flip (PowerSeries.subst F.toPowerSeries f))
    change L x y = L.flip x y
    refine LinearMap.congr_fun
      (LinearMap.congr_fun (linearMap_ext fun i ↦ linearMap_ext fun j ↦ ?_) x) y
    simp only [L, LinearMap.compr₂_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      pairing₂_basisElem_tmul]
    have hcomm : PowerSeries.subst F.toPowerSeries f =
        (PowerSeries.subst F.toPowerSeries f).subst
          ![(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 0] := by
      rw [MvPowerSeries.subst_powerSeriesSubst MvPowerSeries.HasSubst.X_X
        (.of_constantCoeff_zero F.zero_constantCoeff), ← FormalGroup.IsComm.comm (F := F)]
    conv_lhs => rw [hcomm]
    rw [MvPowerSeries.coeff_subst_X_one_X_zero]; simp

end GroupRing

end

end FormalGroup
