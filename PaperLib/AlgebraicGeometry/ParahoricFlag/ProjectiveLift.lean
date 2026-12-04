module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteHomog
public import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth
public import PaperLib.AlgebraicGeometry.ParahoricFlag.ProjQuotient

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Projective Coordinate Lifts, Rational Point Ideals, and Jacobian Transfers

This module provides the projective algebraic-geometry infrastructure for the inductive
construction of normal, Cohen–Macaulay, integral projective complete intersections with
prescribed dimension and `k`-rational point count over a finite field `k`:

1. Admissible `(d, N)` pairs (`ValidDimCard`), ambient dimensions (`schubertAmbientDim`), and a
   compatible global family of pairwise distinct projective `k`-points (`globalPoint`).
2. Homogeneous prime ideals of `k`-rational projective points (`pointHomogIdeal`), their
   vanishing characterization, and affine chart dimension bound `≤ 0`.
3. Coordinate lifts (`liftIdeal`, `liftEqns`) along `ℙ^{M₁} ↪ ℙ^{M₂}`, affine chart
   isomorphisms (`liftChartEquiv`), and block-diagonal Jacobian minor transfer.
4. Jacobian row-drop via Laplace expansion (`exists_dropLast_jacobianMinor_notMem`) and
   gradient-congruence minor preservation (`jacobianMinor_notMem_of_pderiv_congr`).
-/

public section

namespace AlgebraicGeometry.Parahoric

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### 1. Admissible Dimension-Cardinality Pairs and Global `k`-Points -/

/-- A pair `(d, N)` of dimension `d` and `k`-rational point count `N` over a field of size `q`
is admissible if `(d, N) = (0, 1)`, `(d, N) = (1, q + 1)`, or `2 ≤ d` and `q + 2 ≤ N`. -/
@[expose] def ValidDimCard (q d N : ℕ) : Prop :=
  (d = 0 ∧ N = 1) ∨ (d = 1 ∧ N = q + 1) ∨ (2 ≤ d ∧ q + 2 ≤ N)

/-- Ambient projective space dimension for the finite-field Schubert model of `(d, N)`. -/
@[expose] def schubertAmbientDim (d N : ℕ) : ℕ :=
  if d = 0 then 0 else if d = 1 then 1 else d + N

@[simp]
theorem schubertAmbientDim_zero (N : ℕ) : schubertAmbientDim 0 N = 0 := by
  simp [schubertAmbientDim]

@[simp]
theorem schubertAmbientDim_one (N : ℕ) : schubertAmbientDim 1 N = 1 := by
  simp [schubertAmbientDim]

theorem schubertAmbientDim_of_two_le {d N : ℕ} (hd : 2 ≤ d) :
    schubertAmbientDim d N = d + N := by
  have h0 : d ≠ 0 := by omega
  have h1 : d ≠ 1 := by omega
  simp [schubertAmbientDim, h0, h1]

theorem schubertAmbientDim_le_of_lt {q d₁ N₁ d₂ N₂ : ℕ}
    (h₁ : ValidDimCard q d₁ N₁) (h₂ : ValidDimCard q d₂ N₂)
    (hd : d₁ < d₂) (hN : N₁ < N₂) :
    schubertAmbientDim d₁ N₁ ≤ schubertAmbientDim d₂ N₂ := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hd₁, hN₁⟩
  · simp
  · rcases h₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hd₂, hN₂⟩
    · omega
    · omega
    · rw [schubertAmbientDim_one, schubertAmbientDim_of_two_le hd₂]
      omega
  · rcases h₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hd₂, hN₂⟩
    · omega
    · omega
    · rw [schubertAmbientDim_of_two_le hd₁, schubertAmbientDim_of_two_le hd₂]
      omega

/-- Index validity for `globalPoint k M n`: `n = 0`, `1 ≤ n ≤ q` (requiring `1 ≤ M`), or
`q + 1 ≤ n ≤ M`. -/
def ValidPointIndex (q M n : ℕ) : Prop :=
  n = 0 ∨ (1 ≤ n ∧ n ≤ q ∧ 1 ≤ M) ∨ (q + 1 ≤ n ∧ n ≤ M)

@[simp]
theorem validPointIndex_zero (q M : ℕ) : ValidPointIndex q M 0 :=
  Or.inl rfl

theorem validPointIndex_mono {q M₁ M₂ n : ℕ} (h : M₁ ≤ M₂) (hn : ValidPointIndex q M₁ n) :
    ValidPointIndex q M₂ n := by
  rcases hn with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨h1, h2, h3.trans h⟩)
  · exact Or.inr (Or.inr ⟨h1, h2.trans h⟩)

theorem validPointIndex_of_validDimCard {q d N n : ℕ}
    (hvalid : ValidDimCard q d N) (hn : n < N) :
    ValidPointIndex q (schubertAmbientDim d N) n := by
  rcases hvalid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hd, hN⟩
  · exact Or.inl (by omega)
  · by_cases h0 : n = 0
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨by omega, by omega, by simp⟩)
  · rw [schubertAmbientDim_of_two_le hd]
    by_cases h0 : n = 0
    · exact Or.inl h0
    · by_cases hq : n ≤ q
      · exact Or.inr (Or.inl ⟨by omega, hq, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

section GlobalPoints

/-- Coordinate vector of the `n`-th canonical `k`-point in `ℙ^M(k)`:
`n = 0 ↦ e₀`, `1 ≤ n ≤ q ↦ [e_k (n-1) : 1 : 0 : …]`, `q + 1 ≤ n ≤ M ↦ e_n`. -/
noncomputable def globalPointVec (k : Type u) [Field k] [Finite k] (M n : ℕ)
    (_hn : ValidPointIndex (Nat.card k) M n) : Fin (M + 1) → k :=
  let ek : Fin (Nat.card k) ≃ k := (Finite.equivFin k).symm
  fun i =>
    if h0 : n = 0 then
      if i.1 = 0 then 1 else 0
    else if hle : n ≤ Nat.card k then
      if i.1 = 0 then ek ⟨n - 1, by omega⟩
      else if i.1 = 1 then 1
      else 0
    else
      if i.1 = n then 1 else 0

theorem globalPointVec_ne_zero {k : Type u} [Field k] [Finite k] {M n : ℕ}
    (hn : ValidPointIndex (Nat.card k) M n) :
    globalPointVec k M n hn ≠ 0 := by
  intro h0
  rcases hn with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have := congrFun h0 ⟨0, Nat.succ_pos M⟩
    simp [globalPointVec] at this
  · have := congrFun h0 ⟨1, by omega⟩
    have hn0 : n ≠ 0 := by omega
    simp [globalPointVec, hn0, h2] at this
  · have := congrFun h0 ⟨n, by omega⟩
    have hn0 : n ≠ 0 := by omega
    have hnot : ¬ n ≤ Nat.card k := by omega
    simp [globalPointVec, hn0, hnot] at this

/-- The `n`-th canonical `k`-rational point in `ℙ^M(k)`. -/
noncomputable def globalPoint (k : Type u) [Field k] [Finite k] (M n : ℕ)
    (hn : ValidPointIndex (Nat.card k) M n) : ProjPt k M :=
  ProjPt.mk (globalPointVec k M n hn) (globalPointVec_ne_zero hn)

variable {k : Type u} [Field k]

/-- Coordinate padding `ℙ^{M₁}(k) ↪ ℙ^{M₂}(k)` preserves `globalPoint`. -/
theorem embed_globalPoint [Finite k] {M₁ M₂ n : ℕ} (h : M₁ ≤ M₂)
    (hn : ValidPointIndex (Nat.card k) M₁ n) :
    ProjPt.embed h (globalPoint k M₁ n hn) =
      globalPoint k M₂ n (validPointIndex_mono h hn) := by
  simp only [globalPoint, ProjPt.embed_mk, ProjPt.mk_eq_mk_iff]
  refine ⟨1, fun i => ?_⟩
  rw [Units.val_one, one_mul]
  by_cases hi : i.1 < M₁ + 1
  · rw [padVec_of_lt h _ i hi]
    simp only [globalPointVec]
  · rw [padVec_of_ge h _ i hi]
    simp only [globalPointVec]
    rcases hn with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have hi0 : i.1 ≠ 0 := by omega
      simp [hi0]
    · have hn0 : n ≠ 0 := by omega
      have hi0 : i.1 ≠ 0 := by omega
      have hi1 : i.1 ≠ 1 := by omega
      simp [hn0, h2, hi0, hi1]
    · have hn0 : n ≠ 0 := by omega
      have hnot : ¬ n ≤ Nat.card k := by omega
      have hin : i.1 ≠ n := by omega
      simp [hn0, hnot, hin]

/-- Distinct valid indices yield distinct points `globalPoint k M n`. -/
theorem globalPoint_injective [Finite k] {M n₁ n₂ : ℕ}
    (h₁ : ValidPointIndex (Nat.card k) M n₁) (h₂ : ValidPointIndex (Nat.card k) M n₂)
    (heq : globalPoint k M n₁ h₁ = globalPoint k M n₂ h₂) : n₁ = n₂ := by
  have hq : 2 ≤ Nat.card k := Finite.one_lt_card
  rw [globalPoint, globalPoint, ProjPt.mk_eq_mk_iff] at heq
  obtain ⟨c, hc⟩ := heq
  rcases h₁ with rfl | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b⟩
  · rcases h₂ with rfl | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩
    · rfl
    · have h := hc ⟨1, by omega⟩
      have hn2 : n₂ ≠ 0 := by omega
      simp [globalPointVec, hn2, h2b] at h
      exact absurd h.symm c.ne_zero
    · have h := hc ⟨n₂, by omega⟩
      have hn2 : n₂ ≠ 0 := by omega
      have hnot : ¬ n₂ ≤ Nat.card k := by omega
      simp [globalPointVec, hn2, hnot] at h
      exact absurd h.symm c.ne_zero
  · have hn1 : n₁ ≠ 0 := by omega
    rcases h₂ with rfl | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩
    · have h := hc ⟨1, by omega⟩
      simp [globalPointVec, hn1, h1b] at h
    · have h_one := hc ⟨1, by omega⟩
      have hn2 : n₂ ≠ 0 := by omega
      simp only [globalPointVec, hn1, h1b, hn2, h2b, ↓reduceIte, ↓reduceDIte,
        Nat.one_ne_zero, mul_one] at h_one
      have h_zero := hc ⟨0, by omega⟩
      simp only [globalPointVec, hn1, h1b, hn2, h2b, ↓reduceIte, ↓reduceDIte, ← h_one,
        one_mul] at h_zero
      have hfin := (Finite.equivFin k).symm.injective h_zero
      have hval : n₁ - 1 = n₂ - 1 := congrArg Fin.val hfin
      omega
    · have h := hc ⟨n₂, by omega⟩
      have hn2 : n₂ ≠ 0 := by omega
      have hnot : ¬ n₂ ≤ Nat.card k := by omega
      have hgt1 : n₂ ≠ 1 := by omega
      simp [globalPointVec, hn1, h1b, hn2, hnot, hgt1] at h
      exact absurd h.symm c.ne_zero
  · have hn1 : n₁ ≠ 0 := by omega
    have hnot1 : ¬ n₁ ≤ Nat.card k := by omega
    rcases h₂ with rfl | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩
    · have h := hc ⟨n₁, by omega⟩
      simp [globalPointVec, hn1, hnot1] at h
    · have h := hc ⟨n₁, by omega⟩
      have hn2 : n₂ ≠ 0 := by omega
      have hgt1 : n₁ ≠ 1 := by omega
      simp [globalPointVec, hn1, hnot1, hn2, h2b, hgt1] at h
    · have h := hc ⟨n₁, by omega⟩
      have hn2 : n₂ ≠ 0 := by omega
      have hnot2 : ¬ n₂ ≤ Nat.card k := by omega
      simp only [globalPointVec, hn1, hnot1, hn2, hnot2, ↓reduceIte, ↓reduceDIte] at h
      by_contra hne
      simp [hne] at h

/-- Every point of `ℙ⁰(k)` is `globalPoint k 0 0`. -/
theorem exists_globalPoint_zero [Finite k] (P : ProjPt k 0) :
    ∃ n : Fin 1, P = globalPoint k 0 n.1
      (by
        simpa only [schubertAmbientDim_zero] using
          validPointIndex_of_validDimCard (q := Nat.card k) (d := 0) (N := 1)
            (Or.inl ⟨rfl, rfl⟩) n.2) := by
  refine ⟨0, ?_⟩
  exact projPtZeroEquivUnit.injective (Subsingleton.elim _ _)

/-- Every point of `ℙ¹(k)` is `globalPoint k 1 n` for some `n < Nat.card k + 1`. -/
theorem exists_globalPoint_one [Finite k] (P : ProjPt k 1) :
    ∃ n : Fin (Nat.card k + 1), P = globalPoint k 1 n.1
      (by
        simpa only [schubertAmbientDim_one] using
          validPointIndex_of_validDimCard (q := Nat.card k) (d := 1) (N := Nat.card k + 1)
            (Or.inr (Or.inl ⟨rfl, rfl⟩)) n.2) := by
  obtain ⟨v, hv, rfl⟩ := P.exists_rep
  by_cases hv1 : v 1 = 0
  · refine ⟨0, ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> assumption)
    rw [globalPoint, ProjPt.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 0) hv0, fun i => ?_⟩
    fin_cases i
    · simp [globalPointVec]
    · simp [globalPointVec, hv1]
  · let a : k := v 0 * (v 1)⁻¹
    let j : Fin (Nat.card k) := Finite.equivFin k a
    refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
    rw [globalPoint, ProjPt.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 1) hv1, fun i => ?_⟩
    have hle : j.1 + 1 ≤ Nat.card k := by omega
    have hne0 : j.1 + 1 ≠ 0 := by omega
    have heq : (Finite.equivFin k).symm ⟨j.1 + 1 - 1, by omega⟩ = a := by
      have hfin : (⟨j.1 + 1 - 1, by omega⟩ : Fin (Nat.card k)) = j := Fin.ext (by simp)
      rw [hfin]
      exact (Finite.equivFin k).symm_apply_apply a
    fin_cases i
    · simp only [globalPointVec, hne0, hle, ↓reduceIte, ↓reduceDIte, heq, a, Units.val_mk0]
      field_simp [hv1]
      rfl
    · simp [globalPointVec, hle]

end GlobalPoints

/-! ### 2. Homogeneous Prime Ideal of a `k`-Rational Projective Point -/

section PointIdeal

variable {k : Type u} [Field k]

/-- For a nonzero vector `v : Fin (M + 1) → k` with `v r ≠ 0`, evaluation at the affine
coordinates `j ↦ (v r)⁻¹ * v (r.succAbove j)` agrees with scaling `v` by `(v r)⁻¹`. -/
private theorem insertNth_affineCoords {M : ℕ} (v : Fin (M + 1) → k) (r : Fin (M + 1))
    (hvr : v r ≠ 0) :
    r.insertNth (1 : k) (fun j : Fin M => (v r)⁻¹ * v (r.succAbove j)) = (v r)⁻¹ • v := by
  ext i
  refine Fin.succAboveCases r ?_ (fun j => ?_) i
  · simp [inv_mul_cancel₀ hvr]
  · simp

/-- The homogeneous ideal of a `k`-rational point `P = [v₀ : … : v_M] ∈ ℙ^M(k)`: all polynomials
whose homogeneous components vanish at `v`. -/
noncomputable def pointHomogIdeal {M : ℕ} (P : ProjPt k M) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) :=
  let v := P.exists_rep.choose
  have hv : v ≠ 0 := P.exists_rep.choose_spec.choose
  have hex : ∃ r : Fin (M + 1), v r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  let r := hex.choose
  let a : Fin M → k := fun j => (v r)⁻¹ * v (r.succAbove j)
  homogIdeal r (RingHom.ker (eval a))

/-- Evaluation `eval a : k[Y₀, …, Y_{M-1}] →+* k` has maximal kernel with residue degree 1. -/
private theorem isMaximal_ker_eval {M : ℕ} (a : Fin M → k) :
    (RingHom.ker (eval a)).IsMaximal ∧
      Module.finrank k (MvPolynomial (Fin M) k ⧸ RingHom.ker (eval a)) = 1 := by
  let φ : MvPolynomial (Fin M) k →ₐ[k] k := aeval a
  have hsurj : Function.Surjective φ := fun c => ⟨C c, by simp [φ]⟩
  have hker : RingHom.ker (eval a) = RingHom.ker φ := rfl
  let e : (MvPolynomial (Fin M) k ⧸ RingHom.ker (eval a)) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  refine ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    (e.toRingEquiv.isField (Field.toIsField k)), ?_⟩
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- `pointHomogIdeal P` is equal to `homogIdeal r m` for a maximal ideal `m` of residue degree 1. -/
theorem pointHomogIdeal_eq_homogIdeal_finrank_one {M : ℕ} (P : ProjPt k M) :
    ∃ (r : Fin (M + 1)) (m : Ideal (MvPolynomial (Fin M) k)),
      m.IsMaximal ∧ Module.finrank k (MvPolynomial (Fin M) k ⧸ m) = 1 ∧
      pointHomogIdeal P = homogIdeal r m := by
  let v := P.exists_rep.choose
  have hv : v ≠ 0 := P.exists_rep.choose_spec.choose
  have hex : ∃ r : Fin (M + 1), v r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  let r := hex.choose
  let a : Fin M → k := fun j => (v r)⁻¹ * v (r.succAbove j)
  obtain ⟨hmax, hfin⟩ := isMaximal_ker_eval a
  exact ⟨r, RingHom.ker (eval a), hmax, hfin, rfl⟩

/-- `pointHomogIdeal P` is a prime homogeneous ideal. -/
theorem isPrime_pointHomogIdeal {M : ℕ} (P : ProjPt k M) :
    (pointHomogIdeal P).toIdeal.IsPrime := by
  obtain ⟨r, m, hm, _, heq⟩ := pointHomogIdeal_eq_homogIdeal_finrank_one P
  rw [heq]
  exact isPrime_homogIdeal r m

/-- A homogeneous polynomial lies in `pointHomogIdeal [v]` iff it vanishes at `v`. -/
theorem mem_pointHomogIdeal_iff_of_isHomogeneous {M d : ℕ} {v : Fin (M + 1) → k} (hv : v ≠ 0)
    {F : MvPolynomial (Fin (M + 1)) k} (hF : F.IsHomogeneous d) :
    F ∈ (pointHomogIdeal (ProjPt.mk v hv)).toIdeal ↔ eval v F = 0 := by
  let P := ProjPt.mk v hv
  let u := P.exists_rep.choose
  have hu : u ≠ 0 := P.exists_rep.choose_spec.choose
  have hPu : P = ProjPt.mk u hu := P.exists_rep.choose_spec.choose_spec
  have hex : ∃ r : Fin (M + 1), u r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  let r := hex.choose
  have hur : u r ≠ 0 := hex.choose_spec
  let a : Fin M → k := fun j => (u r)⁻¹ * u (r.succAbove j)
  have hmem : F ∈ (pointHomogIdeal P).toIdeal ↔ eval a (TauCeti.dehomogenize r F) = 0 := by
    change F ∈ (homogIdeal r (RingHom.ker (eval a))).toIdeal ↔ _
    rw [mem_homogIdeal_iff_of_isHomogeneous r (RingHom.ker (eval a)) hF, RingHom.mem_ker]
  rw [hmem, TauCeti.eval_dehomogenize, insertNth_affineCoords u r hur, hF.eval_smul]
  obtain ⟨c, hc⟩ := (ProjPt.mk_eq_mk_iff hv hu).mp hPu
  have hv_eq : v = (c : k) • u := funext hc
  rw [hv_eq, hF.eval_smul]
  have hinv_ne : ((u r)⁻¹) ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero hur)
  have hc_ne : (c : k) ^ d ≠ 0 := pow_ne_zero d c.ne_zero
  simp only [mul_eq_zero, hinv_ne, hc_ne, false_or]

/-- A point `P` vanishes on a homogeneous ideal `I` iff `I ≤ pointHomogIdeal P`. -/
theorem vanishes_iff_le_pointHomogIdeal {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) (P : ProjPt k M) :
    P.Vanishes I ↔ I.toIdeal ≤ (pointHomogIdeal P).toIdeal := by
  obtain ⟨v, hv, rfl⟩ := P.exists_rep
  rw [ProjPt.vanishes_mk]
  constructor
  · intro h F hF
    rw [← sum_homogeneousComponent F]
    refine (pointHomogIdeal (ProjPt.mk v hv)).toIdeal.sum_mem fun n _ => ?_
    have hFn : homogeneousComponent n F ∈ I.toIdeal :=
      homogeneousComponent_mem_of_mem I.isHomogeneous hF n
    exact (mem_pointHomogIdeal_iff_of_isHomogeneous hv
      (homogeneousComponent_isHomogeneous n F)).mpr (h _ hFn)
  · intro hle F hF
    rw [← sum_homogeneousComponent F, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hFn : homogeneousComponent n F ∈ (pointHomogIdeal (ProjPt.mk v hv)).toIdeal :=
      hle (homogeneousComponent_mem_of_mem I.isHomogeneous hF n)
    exact (mem_pointHomogIdeal_iff_of_isHomogeneous hv
      (homogeneousComponent_isHomogeneous n F)).mp hFn

/-- `Q` vanishes on `pointHomogIdeal P` iff `Q = P`. -/
theorem vanishes_pointHomogIdeal_iff {M : ℕ} (P Q : ProjPt k M) :
    Q.Vanishes (pointHomogIdeal P) ↔ Q = P := by
  obtain ⟨v, hv, rfl⟩ := P.exists_rep
  obtain ⟨w, hw, rfl⟩ := Q.exists_rep
  constructor
  · intro hQ
    rw [ProjPt.vanishes_mk] at hQ
    have hex : ∃ r : Fin (M + 1), v r ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨r, hvr⟩ := hex
    have hlin : ∀ i : Fin (M + 1),
        C (v r) * X i - C (v i) * X r ∈ (pointHomogIdeal (ProjPt.mk v hv)).toIdeal := fun i => by
      have hhom : (C (v r) * X i - C (v i) * X r : MvPolynomial (Fin (M + 1)) k).IsHomogeneous 1 :=
        ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).sub
          ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
      rw [mem_pointHomogIdeal_iff_of_isHomogeneous hv hhom]
      simp [mul_comm]
    have hrel : ∀ i : Fin (M + 1), v r * w i = v i * w r := fun i => by
      have h0 := hQ _ (hlin i)
      simpa only [map_sub, map_mul, eval_C, eval_X, sub_eq_zero] using h0
    have hwr : w r ≠ 0 := by
      intro h0
      apply hw
      ext i
      have hi := hrel i
      rw [h0, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hvr
    rw [ProjPt.mk_eq_mk_iff]
    refine ⟨Units.mk0 (w r * (v r)⁻¹) (mul_ne_zero hwr (inv_ne_zero hvr)), fun i => ?_⟩
    have hi := hrel i
    simp only [Units.val_mk0]
    field_simp [hvr]
    linear_combination hi
  · intro h
    rw [h]
    exact (vanishes_iff_le_pointHomogIdeal _ _).mpr le_rfl

/-- Every standard affine chart of `pointHomogIdeal P` has Krull dimension `≤ 0`. -/
theorem ringKrullDim_chart_pointHomogIdeal_le {M : ℕ} (P : ProjPt k M) (r : Fin (M + 1)) :
    ringKrullDim (MvPolynomial (Fin M) k ⧸
      (pointHomogIdeal P).toIdeal.map (TauCeti.dehomogenize r)) ≤ (0 : WithBot ℕ∞) := by
  obtain ⟨v, hv, rfl⟩ := P.exists_rep
  let I_r := (pointHomogIdeal (ProjPt.mk v hv)).toIdeal.map (TauCeti.dehomogenize r)
  by_cases hvr : v r = 0
  · have hX : X r ∈ (pointHomogIdeal (ProjPt.mk v hv)).toIdeal :=
      (mem_pointHomogIdeal_iff_of_isHomogeneous hv (isHomogeneous_X k r)).mpr (by simpa using hvr)
    have h1 : (1 : MvPolynomial (Fin M) k) ∈ I_r := by
      have := Ideal.mem_map_of_mem (TauCeti.dehomogenize r) hX
      simpa using this
    have htop : I_r = ⊤ := Ideal.eq_top_of_isUnit_mem I_r h1 isUnit_one
    have _ : Subsingleton (MvPolynomial (Fin M) k ⧸ I_r) := by
      rw [htop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · let a : Fin M → k := fun j => (v r)⁻¹ * v (r.succAbove j)
    have hker_le : RingHom.ker (eval a) ≤ I_r := by
      have hspan :
          Ideal.span (Set.range fun j : Fin M => X j - C (a j)) = RingHom.ker (eval a) := by
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨j, rfl⟩
          simp
        · intro f hf
          rw [RingHom.mem_ker] at hf
          have hsub : f = (f - C (eval a f)) + C (eval a f) := by ring
          rw [hf, map_zero, add_zero] at hsub
          have hmem_span : ∀ p : MvPolynomial (Fin M) k,
              p - C (eval a p) ∈ Ideal.span (Set.range fun j : Fin M => X j - C (a j)) := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C c => simp
            | add p q hp hq =>
              have heq : (p + q) - C (eval a (p + q)) =
                  (p - C (eval a p)) + (q - C (eval a q)) := by
                simp; ring
              rw [heq]
              exact Ideal.add_mem _ hp hq
            | mul_X p j hp =>
              have heq : p * X j - C (eval a (p * X j)) =
                  (p - C (eval a p)) * X j + C (eval a p) * (X j - C (a j)) := by
                simp; ring
              rw [heq]
              exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
                (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
          simpa [hf] using hmem_span f
      rw [← hspan, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      let L : MvPolynomial (Fin (M + 1)) k := X (r.succAbove j) - C (a j) * X r
      have hL_hom : L.IsHomogeneous 1 :=
        (isHomogeneous_X _ _).sub ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
      have hL_mem : L ∈ (pointHomogIdeal (ProjPt.mk v hv)).toIdeal := by
        rw [mem_pointHomogIdeal_iff_of_isHomogeneous hv hL_hom]
        simp only [L, a, map_sub, map_mul, eval_X, eval_C]
        field_simp [hvr]
        ring
      have hmap := Ideal.mem_map_of_mem (TauCeti.dehomogenize r) hL_mem
      simpa [L] using hmap
    have hmax : (RingHom.ker (eval a)).IsMaximal := (isMaximal_ker_eval a).1
    change ringKrullDim (MvPolynomial (Fin M) k ⧸ I_r) ≤ (0 : WithBot ℕ∞)
    by_cases htop : I_r = ⊤
    · have _ : Subsingleton (MvPolynomial (Fin M) k ⧸ I_r) :=
        Ideal.Quotient.subsingleton_iff.mpr htop
      rw [ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    · have heq := hmax.eq_of_le htop hker_le
      rw [← heq]
      let _ : Field (MvPolynomial (Fin M) k ⧸ RingHom.ker (eval a)) :=
        Ideal.Quotient.field (RingHom.ker (eval a))
      rw [ringKrullDim_eq_zero_of_field]

end PointIdeal

/-! ### 3. Coordinate Lifting of Homogeneous Ideals, Equations, Charts, and Jacobians -/

section CoordinateLift

variable {k : Type u} [Field k]

/-- Coordinate inclusion `k[X₀, …, X_{M₁}] →ₐ[k] k[X₀, …, X_{M₂}]` for `M₁ ≤ M₂`. -/
noncomputable def coordEmbedHom {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    MvPolynomial (Fin (M₁ + 1)) k →ₐ[k] MvPolynomial (Fin (M₂ + 1)) k :=
  MvPolynomial.rename (Fin.castLE (Nat.succ_le_succ h))

@[simp]
theorem projCoordProjHom_comp_coordEmbedHom {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (f : MvPolynomial (Fin (M₁ + 1)) k) :
    projCoordProjHom h (coordEmbedHom h f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    change projCoordProjHom h (coordEmbedHom h (algebraMap k _ a)) = algebraMap k _ a
    rw [AlgHom.commutes, AlgHom.commutes]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    rw [coordEmbedHom, rename_X, projCoordProjHom_X_of_lt h _ i.2]
    rfl

theorem coordEmbedHom_isHomogeneous {M₁ M₂ n : ℕ} (h : M₁ ≤ M₂)
    {f : MvPolynomial (Fin (M₁ + 1)) k} (hf : f.IsHomogeneous n) :
    (coordEmbedHom h f).IsHomogeneous n :=
  hf.rename_isHomogeneous

private theorem homogeneousComponent_projCoordProjHom {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (f : MvPolynomial (Fin (M₂ + 1)) k) (n : ℕ) :
    homogeneousComponent n (projCoordProjHom h f) =
      projCoordProjHom h (homogeneousComponent n f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  by_cases hn : n ∈ Finset.range (f.totalDegree + 1)
  · rw [Finset.sum_eq_single n]
    · exact homogeneousComponent_eq_self
        (projCoordProjHom_isHomogeneous h (homogeneousComponent_isHomogeneous n f))
    · intro m _ hmn
      rw [homogeneousComponent_of_mem
        (projCoordProjHom_isHomogeneous h (homogeneousComponent_isHomogeneous m f))]
      simp [Ne.symm hmn]
    · intro hnot; exact absurd hn hnot
  · have h0 : homogeneousComponent n f = 0 :=
      homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmn : m ≠ n := fun heq => hn (heq ▸ hm)
    rw [homogeneousComponent_of_mem
      (projCoordProjHom_isHomogeneous h (homogeneousComponent_isHomogeneous m f))]
    simp [Ne.symm hmn]

/-- Pullback of a homogeneous ideal along the coordinate projection `ℙ^{M₁} ↪ ℙ^{M₂}`. -/
noncomputable def liftIdeal {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (M₂ + 1)) k) where
  carrier := {f | projCoordProjHom h f ∈ I₁.toIdeal}
  add_mem' {a b} ha hb := by
    change projCoordProjHom h (a + b) ∈ I₁.toIdeal
    rw [map_add]
    exact I₁.toIdeal.add_mem ha hb
  zero_mem' := by
    change projCoordProjHom h 0 ∈ I₁.toIdeal
    rw [map_zero]
    exact I₁.toIdeal.zero_mem
  smul_mem' c {f} hf := by
    change projCoordProjHom h (c * f) ∈ I₁.toIdeal
    rw [map_mul]
    exact I₁.toIdeal.mul_mem_left _ hf
  is_homogeneous' n f hf := by
    have hproj : GradedRing.proj (homogeneousSubmodule (Fin (M₂ + 1)) k) n f =
        homogeneousComponent n f := by
      rw [GradedRing.proj_apply]
      exact MvPolynomial.decomposition.decompose'_apply f n
    change projCoordProjHom h (GradedRing.proj (homogeneousSubmodule (Fin (M₂ + 1)) k) n f) ∈
      I₁.toIdeal
    rw [hproj, ← homogeneousComponent_projCoordProjHom h f n]
    exact homogeneousComponent_mem_of_mem I₁.isHomogeneous hf n

@[simp]
theorem liftIdeal_toIdeal {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)) :
    (liftIdeal h I₁).toIdeal = I₁.toIdeal.comap (projCoordProjHom h).toRingHom := by
  ext f; rfl

theorem X_mem_liftIdeal_of_ge {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k))
    {r : Fin (M₂ + 1)} (hr : ¬ r.1 < M₁ + 1) :
    X r ∈ (liftIdeal h I₁).toIdeal := by
  rw [liftIdeal_toIdeal, Ideal.mem_comap]
  change projCoordProjHom h (X r) ∈ I₁.toIdeal
  rw [projCoordProjHom_X_of_ge h r hr]
  exact I₁.toIdeal.zero_mem

/-- `P ∈ ℙ^{M₂}(k)` vanishes on `liftIdeal h I₁` iff `P = ProjPt.embed h P₁` with `P₁` on `I₁`. -/
theorem vanishes_liftIdeal_iff {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)) (P : ProjPt k M₂) :
    P.Vanishes (liftIdeal h I₁) ↔ ∃ P₁ : ProjPt k M₁, P = ProjPt.embed h P₁ ∧ P₁.Vanishes I₁ := by
  obtain ⟨v, hv, rfl⟩ := P.exists_rep
  constructor
  · intro hP
    rw [ProjPt.vanishes_mk] at hP
    have htrail : ∀ i : Fin (M₂ + 1), ¬ i.1 < M₁ + 1 → v i = 0 := fun i hi => by
      simpa using hP (X i) (X_mem_liftIdeal_of_ge h I₁ hi)
    let v₁ : Fin (M₁ + 1) → k := fun j => v ⟨j.1, by omega⟩
    have hv_eq : padVec h v₁ = v := by
      ext i
      by_cases hi : i.1 < M₁ + 1
      · rw [padVec_of_lt h v₁ i hi]
      · rw [padVec_of_ge h v₁ i hi, htrail i hi]
    have hv₁ : v₁ ≠ 0 := fun h0 => hv (by
      rw [← hv_eq, h0]
      ext i
      by_cases hi : i.1 < M₁ + 1
      · rw [padVec_of_lt h 0 i hi]; rfl
      · rw [padVec_of_ge h 0 i hi]; rfl)
    refine ⟨ProjPt.mk v₁ hv₁, ?_, ?_⟩
    · rw [ProjPt.embed_mk, ProjPt.mk_eq_mk_iff]
      exact ⟨1, fun i => by simp [hv_eq]⟩
    · rw [ProjPt.vanishes_mk]
      intro F hF
      have hmem : coordEmbedHom h F ∈ (liftIdeal h I₁).toIdeal := by
        rw [liftIdeal_toIdeal, Ideal.mem_comap]
        change projCoordProjHom h (coordEmbedHom h F) ∈ I₁.toIdeal
        rwa [projCoordProjHom_comp_coordEmbedHom]
      have h0 := hP _ hmem
      rw [← hv_eq, ← eval_projCoordProjHom h v₁, projCoordProjHom_comp_coordEmbedHom] at h0
      exact h0
  · rintro ⟨P₁, hP, hP₁⟩
    obtain ⟨v₁, hv₁, rfl⟩ := P₁.exists_rep
    rw [ProjPt.embed_mk] at hP
    rw [hP, ProjPt.vanishes_mk]
    rw [ProjPt.vanishes_mk] at hP₁
    intro F hF
    rw [← eval_projCoordProjHom h v₁ F]
    exact hP₁ _ hF

/-- Lift `c₁` homogeneous equations on `ℙ^{M₁}` to `c₁ + (M₂ - M₁)` equations on `ℙ^{M₂}` by
appending the trailing coordinates `X_{M₁+1}, …, X_{M₂}`. -/
noncomputable def liftEqns {M₁ M₂ c₁ : ℕ} (h : M₁ ≤ M₂)
    (fs₁ : Fin c₁ → MvPolynomial (Fin (M₁ + 1)) k) :
    Fin (c₁ + (M₂ - M₁)) → MvPolynomial (Fin (M₂ + 1)) k :=
  fun i =>
    if hi : i.1 < c₁ then
      coordEmbedHom h (fs₁ ⟨i.1, hi⟩)
    else
      X ⟨M₁ + 1 + (i.1 - c₁), by omega⟩

theorem liftEqns_isHomogeneous {M₁ M₂ c₁ : ℕ} (h : M₁ ≤ M₂)
    (fs₁ : Fin c₁ → MvPolynomial (Fin (M₁ + 1)) k)
    (hdeg : ∀ j, ∃ e : ℕ, 0 < e ∧ (fs₁ j).IsHomogeneous e)
    (i : Fin (c₁ + (M₂ - M₁))) :
    ∃ e : ℕ, 0 < e ∧ (liftEqns h fs₁ i).IsHomogeneous e := by
  dsimp only [liftEqns]
  split_ifs with hi
  · obtain ⟨e, he, hhom⟩ := hdeg ⟨i.1, hi⟩
    exact ⟨e, he, coordEmbedHom_isHomogeneous h hhom⟩
  · exact ⟨1, one_pos, isHomogeneous_X k _⟩

/-- If `I₁ = (fs₁)`, then `liftIdeal h I₁ = (liftEqns h fs₁)`. -/
theorem liftIdeal_eq_span_liftEqns {M₁ M₂ c₁ : ℕ} (h : M₁ ≤ M₂)
    (I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k))
    (fs₁ : Fin c₁ → MvPolynomial (Fin (M₁ + 1)) k)
    (hI₁ : I₁.toIdeal = Ideal.span (Set.range fs₁)) :
    (liftIdeal h I₁).toIdeal = Ideal.span (Set.range (liftEqns h fs₁)) := by
  let J := Ideal.span (Set.range (liftEqns h fs₁))
  apply le_antisymm
  · intro f hf
    have hdiff : ∀ p : MvPolynomial (Fin (M₂ + 1)) k,
        p - coordEmbedHom h (projCoordProjHom h p) ∈ J := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have hC : coordEmbedHom h (projCoordProjHom h (C a)) = C a := by
          change coordEmbedHom h (projCoordProjHom h (algebraMap k _ a)) = algebraMap k _ a
          rw [AlgHom.commutes, AlgHom.commutes]
        rw [hC, sub_self]
        exact J.zero_mem
      | add p q hp hq =>
        have heq : (p + q) - coordEmbedHom h (projCoordProjHom h (p + q)) =
            (p - coordEmbedHom h (projCoordProjHom h p)) +
              (q - coordEmbedHom h (projCoordProjHom h q)) := by
          simp [map_add]; ring
        rw [heq]
        exact J.add_mem hp hq
      | mul_X p i hp =>
        by_cases hi : i.1 < M₁ + 1
        · have hX : coordEmbedHom h (projCoordProjHom h (X i)) =
              (X i : MvPolynomial (Fin (M₂ + 1)) k) := by
            rw [projCoordProjHom_X_of_lt h i hi]
            simp [coordEmbedHom]
          have heq : p * X i - coordEmbedHom h (projCoordProjHom h (p * X i)) =
              (p - coordEmbedHom h (projCoordProjHom h p)) * X i := by
            rw [map_mul, map_mul, hX]; ring
          rw [heq]
          exact J.mul_mem_right _ hp
        · have hX : coordEmbedHom h (projCoordProjHom h (X i)) =
              (0 : MvPolynomial (Fin (M₂ + 1)) k) := by
            rw [projCoordProjHom_X_of_ge h i hi, map_zero]
          have heq : p * X i - coordEmbedHom h (projCoordProjHom h (p * X i)) = p * X i := by
            rw [map_mul, map_mul, hX, mul_zero, sub_zero]
          rw [heq]
          refine J.mul_mem_left p (Ideal.subset_span ?_)
          refine ⟨⟨c₁ + (i.1 - (M₁ + 1)), by omega⟩, ?_⟩
          have hnot : ¬ c₁ + (i.1 - (M₁ + 1)) < c₁ := by omega
          simp only [liftEqns, hnot, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp only; omega)
    have hproj : projCoordProjHom h f ∈ Ideal.span (Set.range fs₁) := by
      rw [← hI₁]; exact hf
    have hmap : coordEmbedHom h (projCoordProjHom h f) ∈ J := by
      have hle : (Ideal.span (Set.range fs₁)).map (coordEmbedHom h).toRingHom ≤ J := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        refine Ideal.subset_span ⟨⟨j.1, by omega⟩, ?_⟩
        simp [liftEqns, j.2]
      exact hle (Ideal.mem_map_of_mem _ hproj)
    have hsum := J.add_mem (hdiff f) hmap
    rwa [sub_add_cancel] at hsum
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only [liftEqns]
    split_ifs with hi
    · change projCoordProjHom h (coordEmbedHom h (fs₁ ⟨i.1, hi⟩)) ∈ I₁.toIdeal
      rw [projCoordProjHom_comp_coordEmbedHom, hI₁]
      exact Ideal.subset_span ⟨⟨i.1, hi⟩, rfl⟩
    · exact X_mem_liftIdeal_of_ge h I₁ (by dsimp only; omega)

/-- Affine coordinate projection `k[Y₀, …, Y_{M₂-1}] →ₐ[k] k[Y₀, …, Y_{M₁-1}]`. -/
private noncomputable def affCoordProj {M₁ M₂ : ℕ} (_h : M₁ ≤ M₂) :
    MvPolynomial (Fin M₂) k →ₐ[k] MvPolynomial (Fin M₁) k :=
  aeval fun j : Fin M₂ => if hj : j.1 < M₁ then X ⟨j.1, hj⟩ else 0

private theorem dehomogenize_coordEmbedHom {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (r : Fin (M₂ + 1)) (hr : r.1 < M₁ + 1) (f : MvPolynomial (Fin (M₁ + 1)) k) :
    TauCeti.dehomogenize r (coordEmbedHom h f) =
      MvPolynomial.rename (Fin.castLE h) (TauCeti.dehomogenize ⟨r.1, hr⟩ f) := by
  let r₁ : Fin (M₁ + 1) := ⟨r.1, hr⟩
  induction f using MvPolynomial.induction_on with
  | C a =>
    change TauCeti.dehomogenize r (coordEmbedHom h (algebraMap k _ a)) =
      MvPolynomial.rename (Fin.castLE h) (TauCeti.dehomogenize r₁ (algebraMap k _ a))
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    refine Fin.succAboveCases r₁ ?_ (fun j => ?_) i
    · have hcast : Fin.castLE (Nat.succ_le_succ h) r₁ = r := Fin.ext rfl
      have hX : coordEmbedHom h (X r₁) = (X r : MvPolynomial (Fin (M₂ + 1)) k) := by
        simp only [coordEmbedHom, rename_X, hcast]
      rw [hX]
      simp [r₁]
    · have hcast : Fin.castLE (Nat.succ_le_succ h) (r₁.succAbove j) =
          r.succAbove (Fin.castLE h j) := by
        apply Fin.ext
        simp only [Fin.val_castLE, Fin.succAbove, r₁]
        split_ifs with h1 h2 h2 <;>
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_castLE, Fin.lt_def] at h1 h2 ⊢ <;>
          omega
      have hX : coordEmbedHom h (X (r₁.succAbove j)) =
          (X (r.succAbove (Fin.castLE h j)) : MvPolynomial (Fin (M₂ + 1)) k) := by
        simp only [coordEmbedHom, rename_X, hcast]
      rw [hX]
      simp [r₁]

private theorem affCoordProj_dehomogenize {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (r : Fin (M₂ + 1)) (hr : r.1 < M₁ + 1) (f : MvPolynomial (Fin (M₂ + 1)) k) :
    affCoordProj h (TauCeti.dehomogenize r f) =
      TauCeti.dehomogenize ⟨r.1, hr⟩ (projCoordProjHom h f) := by
  let r₁ : Fin (M₁ + 1) := ⟨r.1, hr⟩
  induction f using MvPolynomial.induction_on with
  | C a =>
    change affCoordProj h (TauCeti.dehomogenize r (algebraMap k _ a)) =
      TauCeti.dehomogenize r₁ (projCoordProjHom h (algebraMap k _ a))
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    refine Fin.succAboveCases r ?_ (fun j => ?_) i
    · rw [projCoordProjHom_X_of_lt h r hr]
      simp
    · by_cases hj : j.1 < M₁
      · have hsucc : r.succAbove j = Fin.castLE (Nat.succ_le_succ h) (r₁.succAbove ⟨j.1, hj⟩) := by
          apply Fin.ext
          simp only [Fin.val_castLE, Fin.succAbove, r₁]
          split_ifs with h1 h2 h2 <;>
            simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at h1 h2 ⊢ <;>
            omega
        have hlt : (r.succAbove j).1 < M₁ + 1 := by rw [hsucc]; exact (r₁.succAbove ⟨j.1, hj⟩).2
        rw [projCoordProjHom_X_of_lt h _ hlt]
        have hfin : (⟨(r.succAbove j).1, hlt⟩ : Fin (M₁ + 1)) = r₁.succAbove ⟨j.1, hj⟩ :=
          Fin.ext (by simp [hsucc])
        rw [hfin]
        change affCoordProj h (TauCeti.dehomogenize r (X (r.succAbove j))) =
          TauCeti.dehomogenize r₁ (X (r₁.succAbove ⟨j.1, hj⟩))
        simp [affCoordProj, hj]
      · have hge : ¬ (r.succAbove j).1 < M₁ + 1 := by
          simp only [Fin.succAbove]
          split_ifs with hlt
          · have : j.1 < r.1 := hlt
            omega
          · simp; omega
        rw [projCoordProjHom_X_of_ge h _ hge]
        simp [affCoordProj, hj]

private theorem affCoordProj_rename {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (g : MvPolynomial (Fin M₁) k) :
    affCoordProj h (MvPolynomial.rename (Fin.castLE h) g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    change affCoordProj h (MvPolynomial.rename (Fin.castLE h) (algebraMap k _ a)) = algebraMap k _ a
    rw [AlgHom.commutes, AlgHom.commutes]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp]
    simp [affCoordProj, j.2]

/-- On charts `r < M₁ + 1`, the affine chart ring of `liftIdeal h I₁` is `k`-algebra isomorphic
to the corresponding affine chart ring of `I₁`. -/
noncomputable def liftChartEquiv {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k))
    (r : Fin (M₂ + 1)) (hr : r.1 < M₁ + 1) :
    (MvPolynomial (Fin M₂) k ⧸ (liftIdeal h I₁).toIdeal.map (TauCeti.dehomogenize r)) ≃ₐ[k]
      (MvPolynomial (Fin M₁) k ⧸ I₁.toIdeal.map (TauCeti.dehomogenize ⟨r.1, hr⟩)) := by
  let r₁ : Fin (M₁ + 1) := ⟨r.1, hr⟩
  let J₂ := (liftIdeal h I₁).toIdeal.map (TauCeti.dehomogenize r)
  let J₁ := I₁.toIdeal.map (TauCeti.dehomogenize r₁)
  have hmap_le₁ : J₂ ≤ J₁.comap (affCoordProj h).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change affCoordProj h (TauCeti.dehomogenize r f) ∈ J₁
    rw [affCoordProj_dehomogenize h r hr f]
    exact Ideal.mem_map_of_mem _ hf
  have hmap_le₂ : J₁ ≤ J₂.comap (MvPolynomial.rename (Fin.castLE h)).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change MvPolynomial.rename (Fin.castLE h) (TauCeti.dehomogenize r₁ f) ∈ J₂
    rw [← dehomogenize_coordEmbedHom h r hr f]
    refine Ideal.mem_map_of_mem _ ?_
    rw [liftIdeal_toIdeal, Ideal.mem_comap]
    change projCoordProjHom h (coordEmbedHom h f) ∈ I₁.toIdeal
    rwa [projCoordProjHom_comp_coordEmbedHom]
  have hker_le : RingHom.ker (affCoordProj h).toRingHom ≤ J₂ := by
    intro g hg
    have hg0 : affCoordProj h g = 0 := hg
    have hdiff : ∀ p : MvPolynomial (Fin M₂) k,
        p - MvPolynomial.rename (Fin.castLE h) (affCoordProj h p) ∈ J₂ := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [affCoordProj]
      | add p q hp hq =>
        have heq : (p + q) - MvPolynomial.rename (Fin.castLE h) (affCoordProj h (p + q)) =
            (p - MvPolynomial.rename (Fin.castLE h) (affCoordProj h p)) +
              (q - MvPolynomial.rename (Fin.castLE h) (affCoordProj h q)) := by
          simp [map_add]; ring
        rw [heq]; exact J₂.add_mem hp hq
      | mul_X p j hp =>
        by_cases hj : j.1 < M₁
        · have hX : MvPolynomial.rename (Fin.castLE h) (affCoordProj h (X j)) =
              (X j : MvPolynomial (Fin M₂) k) := by
            simp [affCoordProj, hj]
          have heq : p * X j - MvPolynomial.rename (Fin.castLE h) (affCoordProj h (p * X j)) =
              (p - MvPolynomial.rename (Fin.castLE h) (affCoordProj h p)) * X j := by
            rw [map_mul, map_mul, hX]; ring
          rw [heq]; exact J₂.mul_mem_right _ hp
        · have hX : MvPolynomial.rename (Fin.castLE h) (affCoordProj h (X j)) =
              (0 : MvPolynomial (Fin M₂) k) := by
            simp [affCoordProj, hj]
          have heq : p * X j - MvPolynomial.rename (Fin.castLE h) (affCoordProj h (p * X j)) =
              p * X j := by
            rw [map_mul, map_mul, hX, mul_zero, sub_zero]
          rw [heq]
          refine J₂.mul_mem_left p ?_
          have hge : ¬ (r.succAbove j).1 < M₁ + 1 := by
            simp only [Fin.succAbove]
            split_ifs with hlt
            · have : j.1 < r.1 := hlt
              omega
            · simp; omega
          have hm := Ideal.mem_map_of_mem (TauCeti.dehomogenize r)
            (X_mem_liftIdeal_of_ge h I₁ hge)
          have hdx : TauCeti.dehomogenize r (X (r.succAbove j)) =
              (X j : MvPolynomial (Fin M₂) k) := by simp
          rw [hdx] at hm
          exact hm
    simpa [hg0] using hdiff g
  let toFun : (MvPolynomial (Fin M₂) k ⧸ J₂) →ₐ[k] (MvPolynomial (Fin M₁) k ⧸ J₁) :=
    Ideal.Quotient.liftₐ J₂ ((Ideal.Quotient.mkₐ k J₁).comp (affCoordProj h))
      fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hmap_le₁ hg)
  let invFun : (MvPolynomial (Fin M₁) k ⧸ J₁) →ₐ[k] (MvPolynomial (Fin M₂) k ⧸ J₂) :=
    Ideal.Quotient.liftₐ J₁
      ((Ideal.Quotient.mkₐ k J₂).comp (MvPolynomial.rename (Fin.castLE h)))
      fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hmap_le₂ hg)
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply AlgHom.ext; intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J₁ (affCoordProj h (MvPolynomial.rename (Fin.castLE h) g)) =
      Ideal.Quotient.mk J₁ g
    rw [affCoordProj_rename]
  · apply AlgHom.ext; intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J₂ (MvPolynomial.rename (Fin.castLE h) (affCoordProj h g)) =
      Ideal.Quotient.mk J₂ g
    symm
    rw [Ideal.Quotient.eq]
    refine hker_le ?_
    change affCoordProj h (g - MvPolynomial.rename (Fin.castLE h) (affCoordProj h g)) = 0
    rw [map_sub, affCoordProj_rename, sub_self]

/-- On charts `r ≥ M₁ + 1`, the affine chart of `liftIdeal h I₁` is empty (`ringKrullDim = ⊥`). -/
theorem ringKrullDim_chart_liftIdeal_of_ge {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k))
    (r : Fin (M₂ + 1)) (hr : ¬ r.1 < M₁ + 1) :
    ringKrullDim (MvPolynomial (Fin M₂) k ⧸
      (liftIdeal h I₁).toIdeal.map (TauCeti.dehomogenize r)) = ⊥ := by
  have h1 : (1 : MvPolynomial (Fin M₂) k) ∈
      (liftIdeal h I₁).toIdeal.map (TauCeti.dehomogenize r) := by
    simpa using Ideal.mem_map_of_mem (TauCeti.dehomogenize r) (X_mem_liftIdeal_of_ge h I₁ hr)
  have htop : (liftIdeal h I₁).toIdeal.map (TauCeti.dehomogenize r) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have _ : Subsingleton (MvPolynomial (Fin M₂) k ⧸
      (liftIdeal h I₁).toIdeal.map (TauCeti.dehomogenize r)) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact ringKrullDim_eq_bot_of_subsingleton

/-- Block-diagonal Jacobian minor transfer along `liftEqns`: a nonvanishing Jacobian minor of
`fs₁` on chart `r₁` lifts to a nonvanishing Jacobian minor of `liftEqns h fs₁` on chart `r`. -/
theorem exists_jacobianMinor_liftEqns_notMem {M₁ M₂ c₁ : ℕ} (h : M₁ ≤ M₂)
    (I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k))
    (fs₁ : Fin c₁ → MvPolynomial (Fin (M₁ + 1)) k)
    (r : Fin (M₂ + 1)) (hr : r.1 < M₁ + 1)
    (col₁ : Fin c₁ ↪ Fin M₁)
    (hjac : jacobianMinor (fun i => TauCeti.dehomogenize ⟨r.1, hr⟩ (fs₁ i)) col₁ ∉
      I₁.toIdeal.map (TauCeti.dehomogenize ⟨r.1, hr⟩)) :
    ∃ col₂ : Fin (c₁ + (M₂ - M₁)) ↪ Fin M₂,
      jacobianMinor (fun i => TauCeti.dehomogenize r (liftEqns h fs₁ i)) col₂ ∉
        (liftIdeal h I₁).toIdeal.map (TauCeti.dehomogenize r) := by
  let col₂ : Fin (c₁ + (M₂ - M₁)) ↪ Fin M₂ :=
    { toFun := fun i =>
        if hi : i.1 < c₁ then Fin.castLE h (col₁ ⟨i.1, hi⟩)
        else ⟨M₁ + (i.1 - c₁), by omega⟩
      inj' := by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · have hcol_eq : col₁ ⟨a.1, ha⟩ = col₁ ⟨b.1, hb⟩ :=
            Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val hab)
          have hinj : (⟨a.1, ha⟩ : Fin c₁) = ⟨b.1, hb⟩ := col₁.injective hcol_eq
          exact Fin.ext (congrArg (Fin.val (n := c₁)) hinj)
        · have h1 := (col₁ ⟨a.1, ha⟩).2
          have h2 : (Fin.castLE h (col₁ ⟨a.1, ha⟩)).1 = M₁ + (b.1 - c₁) := congrArg Fin.val hab
          simp only [Fin.val_castLE] at h2
          omega
        · have h1 := (col₁ ⟨b.1, hb⟩).2
          have h2 : M₁ + (a.1 - c₁) = (Fin.castLE h (col₁ ⟨b.1, hb⟩)).1 := congrArg Fin.val hab
          simp only [Fin.val_castLE] at h2
          omega
        · have h2 : M₁ + (a.1 - c₁) = M₁ + (b.1 - c₁) := congrArg Fin.val hab
          exact Fin.ext (by omega) }
  refine ⟨col₂, ?_⟩
  let A : Matrix (Fin c₁) (Fin c₁) (MvPolynomial (Fin M₂) k) :=
    Matrix.of fun i j =>
      MvPolynomial.rename (Fin.castLE h)
        (pderiv (col₁ i) (TauCeti.dehomogenize ⟨r.1, hr⟩ (fs₁ j)))
  let M_mat : Matrix (Fin (c₁ + (M₂ - M₁))) (Fin (c₁ + (M₂ - M₁))) (MvPolynomial (Fin M₂) k) :=
    Matrix.of fun i j => pderiv (col₂ i) (TauCeti.dehomogenize r (liftEqns h fs₁ j))
  have hcol_inl : ∀ i₁ : Fin c₁,
      col₂ (finSumFinEquiv (Sum.inl i₁ : Fin c₁ ⊕ Fin (M₂ - M₁))) = Fin.castLE h (col₁ i₁) := by
    intro i₁
    have hi_lt : (finSumFinEquiv (Sum.inl i₁ : Fin c₁ ⊕ Fin (M₂ - M₁))).1 < c₁ := by
      simp [finSumFinEquiv]
    change col₂.toFun _ = _
    dsimp only [col₂]
    simp only [hi_lt, ↓reduceDIte]
    rfl
  have hcol_inr : ∀ i₂ : Fin (M₂ - M₁),
      col₂ (finSumFinEquiv (Sum.inr i₂ : Fin c₁ ⊕ Fin (M₂ - M₁))) = ⟨M₁ + i₂.1, by omega⟩ := by
    intro i₂
    have hi_ge : ¬ (finSumFinEquiv (Sum.inr i₂ : Fin c₁ ⊕ Fin (M₂ - M₁))).1 < c₁ := by
      simp [finSumFinEquiv]
    change col₂.toFun _ = _
    dsimp only [col₂]
    simp only [hi_ge, ↓reduceDIte]
    exact Fin.ext (by simp)
  have hdehom_inl : ∀ j₁ : Fin c₁,
      TauCeti.dehomogenize r
        (liftEqns h fs₁ (finSumFinEquiv (Sum.inl j₁ : Fin c₁ ⊕ Fin (M₂ - M₁)))) =
        MvPolynomial.rename (Fin.castLE h) (TauCeti.dehomogenize ⟨r.1, hr⟩ (fs₁ j₁)) := by
    intro j₁
    have hj_lt : (finSumFinEquiv (Sum.inl j₁ : Fin c₁ ⊕ Fin (M₂ - M₁))).1 < c₁ := by
      simp [finSumFinEquiv]
    simp only [liftEqns, hj_lt, ↓reduceDIte]
    have hfin : (⟨(finSumFinEquiv (Sum.inl j₁ : Fin c₁ ⊕ Fin (M₂ - M₁))).1, hj_lt⟩ : Fin c₁) =
        j₁ := Fin.ext (by simp)
    rw [hfin, dehomogenize_coordEmbedHom h r hr]
  have hdehom_inr : ∀ j₂ : Fin (M₂ - M₁),
      TauCeti.dehomogenize r
        (liftEqns h fs₁ (finSumFinEquiv (Sum.inr j₂ : Fin c₁ ⊕ Fin (M₂ - M₁)))) =
        X ⟨M₁ + j₂.1, by omega⟩ := by
    intro j₂
    have hj_ge : ¬ (finSumFinEquiv (Sum.inr j₂ : Fin c₁ ⊕ Fin (M₂ - M₁))).1 < c₁ := by
      simp [finSumFinEquiv]
    simp only [liftEqns, hj_ge, ↓reduceDIte]
    have hval : (finSumFinEquiv (Sum.inr j₂ : Fin c₁ ⊕ Fin (M₂ - M₁))).1 = c₁ + j₂.1 := by
      simp [finSumFinEquiv]
    have hsucc : (⟨M₁ + 1 + ((finSumFinEquiv (Sum.inr j₂ : Fin c₁ ⊕ Fin (M₂ - M₁))).1 - c₁),
        by omega⟩ : Fin (M₂ + 1)) = r.succAbove ⟨M₁ + j₂.1, by omega⟩ := by
      apply Fin.ext
      dsimp only
      rw [hval, add_tsub_cancel_left]
      simp only [Fin.succAbove]
      split_ifs with hlt
      · have : M₁ + j₂.1 < r.1 := hlt
        omega
      · simp; omega
    rw [hsucc]
    simp
  have hreindex : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M_mat =
      Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (M₂ - M₁)) (Fin (M₂ - M₁)) _) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, M_mat, A, Matrix.of_apply, hcol_inl, hdehom_inl]
        exact pderiv_rename (Fin.castLE_injective h) (col₁ i₁) _
      | inr j₂ =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M_mat, Matrix.of_apply, hcol_inl,
          hdehom_inr, pderiv_X]
        have hne : (⟨M₁ + j₂.1, by omega⟩ : Fin M₂) ≠ Fin.castLE h (col₁ i₁) := by
          intro heq
          have h1 := (col₁ i₁).2
          have h2 := congrArg Fin.val heq
          simp only [Fin.val_castLE] at h2
          omega
        simp [hne]
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M_mat, Matrix.of_apply, hcol_inr,
          hdehom_inl]
        let g := TauCeti.dehomogenize ⟨r.1, hr⟩ (fs₁ j₁)
        change pderiv ⟨M₁ + i₂.1, by omega⟩ (MvPolynomial.rename (Fin.castLE h) g) = 0
        induction g using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p l hp =>
          rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, rename_X, pderiv_X]
          have hne : (Fin.castLE h l : Fin M₂) ≠ ⟨M₁ + i₂.1, by omega⟩ := by
            intro heq
            have h1 := l.2
            have h2 := congrArg Fin.val heq
            simp only [Fin.val_castLE] at h2
            omega
          simp [hne]
      | inr j₂ =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, M_mat, Matrix.of_apply, hcol_inr,
          hdehom_inr, pderiv_X, Pi.single_apply]
        by_cases hij : i₂ = j₂
        · subst hij; simp
        · have hne : (⟨M₁ + j₂.1, by omega⟩ : Fin M₂) ≠ ⟨M₁ + i₂.1, by omega⟩ := fun heq =>
            hij (Fin.ext (by have h := congrArg Fin.val heq; dsimp only at h; omega))
          simp [hij, hne]
  have hdet_eq : jacobianMinor (fun i => TauCeti.dehomogenize r (liftEqns h fs₁ i)) col₂ =
      MvPolynomial.rename (Fin.castLE h)
        (jacobianMinor (fun i => TauCeti.dehomogenize ⟨r.1, hr⟩ (fs₁ i)) col₁) := by
    rw [jacobianMinor_def, jacobianMinor_def]
    change M_mat.det = _
    rw [← Matrix.det_reindex_self finSumFinEquiv.symm M_mat, hreindex,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    change A.det = (MvPolynomial.rename (Fin.castLE h)).toRingHom _
    rw [RingHom.map_det]
    rfl
  intro hmem
  apply hjac
  rw [hdet_eq] at hmem
  have haff : affCoordProj h (MvPolynomial.rename (Fin.castLE h)
      (jacobianMinor (fun i => TauCeti.dehomogenize ⟨r.1, hr⟩ (fs₁ i)) col₁)) ∈
      I₁.toIdeal.map (TauCeti.dehomogenize ⟨r.1, hr⟩) := by
    have hle : ((liftIdeal h I₁).toIdeal.map (TauCeti.dehomogenize r)).map
        (affCoordProj h).toRingHom ≤ I₁.toIdeal.map (TauCeti.dehomogenize ⟨r.1, hr⟩) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, Ideal.mem_comap]
      change affCoordProj h (TauCeti.dehomogenize r f) ∈ _
      rw [affCoordProj_dehomogenize h r hr f]
      exact Ideal.mem_map_of_mem _ hf
    exact hle (Ideal.mem_map_of_mem _ hmem)
  rwa [affCoordProj_rename] at haff

end CoordinateLift

/-! ### 4. Jacobian Row-Drop and Gradient-Congruence Lemmas -/

section JacobianTransfer

variable {k : Type u} [Field k]

/-- Laplace expansion along the last equation: if an `(N + 1) × (N + 1)` Jacobian minor is outside
an ideal `m`, then some `N × N` Jacobian minor of the first `N` polynomials is also outside `m`. -/
theorem exists_dropLast_jacobianMinor_notMem {M N : ℕ}
    (fs : Fin (N + 1) → MvPolynomial (Fin M) k) (col : Fin (N + 1) ↪ Fin M)
    {m : Ideal (MvPolynomial (Fin M) k)}
    (hnot : jacobianMinor fs col ∉ m) :
    ∃ col' : Fin N ↪ Fin M,
      jacobianMinor (fun j : Fin N => fs j.castSucc) col' ∉ m := by
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) (MvPolynomial (Fin M) k) :=
    Matrix.of fun i j => pderiv (col i) (fs j)
  have hexp := Matrix.det_succ_row A.transpose (Fin.last N)
  by_contra hall
  push Not at hall
  apply hnot
  rw [jacobianMinor_def]
  change A.det ∈ m
  rw [← Matrix.det_transpose A, hexp]
  refine m.sum_mem fun l _ => m.mul_mem_left _ ?_
  have hminor := hall ((Fin.succAboveEmb l).trans col)
  rw [jacobianMinor_def] at hminor
  have hsub : (A.transpose.submatrix (Fin.last N).succAbove l.succAbove).det =
      (Matrix.of fun i j =>
        pderiv (((Fin.succAboveEmb l).trans col) i) (fs (Fin.castSucc j))).det := by
    rw [← Matrix.det_transpose]
    congr 1
    apply Matrix.ext
    intro i j
    simp [A, Fin.succAbove_last]
  rwa [hsub]

/-- If the gradients of `fs` are nonzero scalar multiples of the gradients of `gs` modulo a prime
ideal `m`, then any `N × N` Jacobian minor nonvanishing for `gs` modulo `m` also does not vanish
for `fs` modulo `m`. -/
theorem jacobianMinor_notMem_of_pderiv_congr {M N : ℕ}
    {fs gs : Fin N → MvPolynomial (Fin M) k} {col : Fin N ↪ Fin M}
    {m : Ideal (MvPolynomial (Fin M) k)} [m.IsPrime]
    (u : Fin N → MvPolynomial (Fin M) k) (hu : ∀ j, u j ∉ m)
    (hcongr : ∀ (j : Fin N) (ℓ : Fin M), pderiv ℓ (fs j) - u j * pderiv ℓ (gs j) ∈ m)
    (hg : jacobianMinor gs col ∉ m) :
    jacobianMinor fs col ∉ m := by
  let π := Ideal.Quotient.mk m
  have _ : IsDomain (MvPolynomial (Fin M) k ⧸ m) := Ideal.Quotient.isDomain m
  let Mf : Matrix (Fin N) (Fin N) (MvPolynomial (Fin M) k) :=
    Matrix.of fun i j => pderiv (col i) (fs j)
  let Mg : Matrix (Fin N) (Fin N) (MvPolynomial (Fin M) k) :=
    Matrix.of fun i j => pderiv (col i) (gs j)
  have hmat : Mf.map π = Mg.map π * Matrix.diagonal (fun j => π (u j)) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Mf, Mg, Matrix.of_apply, Matrix.mul_diagonal]
    rw [mul_comm, ← map_mul, Ideal.Quotient.eq]
    exact hcongr j (col i)
  intro hf
  have h0 : π (jacobianMinor fs col) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  rw [jacobianMinor_def] at h0
  change π Mf.det = 0 at h0
  rw [RingHom.map_det] at h0
  change (Mf.map π).det = 0 at h0
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal] at h0
  change (π.mapMatrix Mg).det * ∏ x, π (u x) = 0 at h0
  rw [← RingHom.map_det] at h0
  rcases mul_eq_zero.mp h0 with hg0 | hprod
  · rw [jacobianMinor_def] at hg
    exact hg (Ideal.Quotient.eq_zero_iff_mem.mp hg0)
  · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact hu j (Ideal.Quotient.eq_zero_iff_mem.mp hj)

end JacobianTransfer

end AlgebraicGeometry.Parahoric
