module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.KostkaFoulkes
public import PaperLib.RepresentationTheory.HallAlgebra.BosonicVertex

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.LinearCombination

/-!
# Jing Hall–Littlewood Vertex and Half-Vertex Operators on Bosonic Fock Space

Concrete Jing Hall–Littlewood vertex operators $Q_n(x; q)$ and elementary half-vertex operators
$E_n(x), E_r^*(x; q)$ on the multi-color bosonic Fock space `MvPolynomial (ℕ+ × X) K` over a
characteristic-zero field `K`: quadratic and adjacent $q$-commutation relations, exact Fock-space
adjointness, rectangular power action, and the dual vertical-strip Pieri action indexed by Young
diagrams.

## Main declarations

- `BosonicVertex.hlRaiseSeq`, `BosonicVertex.hlLowerSeq`, `BosonicVertex.hlVertexMode`,
  `BosonicVertex.hlHalfE`, `BosonicVertex.hlHalfEStar`, `BosonicVertex.hlVertexMode_vac`.
- `BosonicVertex.hlVertexMode_quad_comm`, `BosonicVertex.hlVertexMode_adj_comm`,
  `BosonicVertex.bosonicFockInner_hlHalfE_left`, `BosonicVertex.hlHalfEStar_mul_hlVertexMode`,
  `BosonicVertex.hlHalfEStar_hlVertexModeProd_vac`,
  `BosonicVertex.hlHalfEStar_hlVertexMode_pow_vac`.
- `BosonicVertex.hlVertexModeDiagram`, `BosonicVertex.decIsVerticalStrip`,
  `BosonicVertex.verticalStripSubdiagrams`, `BosonicVertex.mem_verticalStripSubdiagrams`,
  `BosonicVertex.hlHalfEStar_hlVertexModeDiagram_vac`,
  `BosonicVertex.hlVertexMode_zero_mul_one_ne_comm`.
-/

@[expose] public section

namespace BosonicVertex

open FockSpaceHeisenberg

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Concrete Jing Hall–Littlewood vertex and half-vertex operators -/

section HallLittlewoodVertex

variable {K : Type*} [Field K] [CharZero K] {X : Type*}

/-- Raising sequence $(q^m - 1)\,p_m(x)$ for Jing's Hall–Littlewood vertex operator $Q(z; q)$. -/
noncomputable def hlRaiseSeq (x : X) (q : K) (m : ℕ) :
    Module.End K (MvPolynomial (ℕ+ × X) K) :=
  if h : 0 < m then (q ^ m - 1) • bosonCreate ⟨m, h⟩ x else 0

omit [CharZero K] in
theorem hlRaiseSeq_def (x : X) (q : K) (m : ℕ) :
    hlRaiseSeq x q m = if h : 0 < m then (q ^ m - 1) • bosonCreate ⟨m, h⟩ x else 0 := rfl

/-- Lowering sequence $-m q^{-m}\,\partial_{p_m(x)}$ for Jing's Hall–Littlewood vertex operator
$Q(z; q)$. -/
noncomputable def hlLowerSeq (x : X) (q : K) (m : ℕ) :
    Module.End K (MvPolynomial (ℕ+ × X) K) :=
  if h : 0 < m then (-(m : K) * q⁻¹ ^ m) • bosonDiff ⟨m, h⟩ x else 0

omit [CharZero K] in
theorem hlLowerSeq_def (x : X) (q : K) (m : ℕ) :
    hlLowerSeq x q m = if h : 0 < m then (-(m : K) * q⁻¹ ^ m) • bosonDiff ⟨m, h⟩ x else 0 := rfl

/-- Jing's Hall–Littlewood vertex operator mode $Q_n(x; q)$ on `MvPolynomial (ℕ+ × X) K`. -/
noncomputable def hlVertexMode [DecidableEq X] (x : X) (q : K) (n : ℤ) :
    Module.End K (MvPolynomial (ℕ+ × X) K) :=
  normalVertexMode (fockExp (hlRaiseSeq x q)) (fockExp (hlLowerSeq x q)) x n

theorem hlVertexMode_def [DecidableEq X] (x : X) (q : K) (n : ℤ) :
    hlVertexMode x q n =
      normalVertexMode (fockExp (hlRaiseSeq x q)) (fockExp (hlLowerSeq x q)) x n := rfl

/-- Elementary half-vertex creation operator $E_n(x)$ (multiplication by $e_n(x)$). -/
noncomputable def hlHalfE (x : X) (n : ℕ) : Module.End K (MvPolynomial (ℕ+ × X) K) :=
  fockExp (fun m ↦ if h : 0 < m then ((-1 : K) ^ (m - 1)) • bosonCreate ⟨m, h⟩ x else 0) n

theorem hlHalfE_def (x : X) (n : ℕ) :
    hlHalfE (K := K) x n =
      fockExp (fun m ↦ if h : 0 < m then ((-1 : K) ^ (m - 1)) • bosonCreate ⟨m, h⟩ x else 0) n :=
  rfl

/-- Dual elementary half-vertex annihilation operator $E_r^*(x; q)$ on Fock space. -/
noncomputable def hlHalfEStar (x : X) (q : K) (r : ℕ) :
    Module.End K (MvPolynomial (ℕ+ × X) K) :=
  fockExp (fun m ↦ if h : 0 < m then
    ((-1 : K) ^ (m - 1) * (m : K) / (q ^ m - 1)) • bosonDiff ⟨m, h⟩ x else 0) r

theorem hlHalfEStar_def (x : X) (q : K) (r : ℕ) :
    hlHalfEStar x q r =
      fockExp (fun m ↦ if h : 0 < m then
        ((-1 : K) ^ (m - 1) * (m : K) / (q ^ m - 1)) • bosonDiff ⟨m, h⟩ x else 0) r := rfl

/-- Vacuum evaluation $Q_n(x; q) \cdot 1 = E_n((q^\bullet - 1) p_\bullet(x)) \cdot 1$ for $n \ge 0$
and $0$ for $n < 0$. -/
theorem hlVertexMode_vac [DecidableEq X] (x : X) (q : K) (n : ℤ) :
    hlVertexMode x q n 1 =
      if 0 ≤ n then fockExp (hlRaiseSeq x q) n.toNat 1 else 0 :=
  normalVertexMode_vac _ _ x n (fockExp_zero _)

private theorem lowersColorWeight_hlLower [DecidableEq X] (x : X) (q : K) (e : ℕ) :
    LowersColorWeight x e (fockExp (hlLowerSeq (K := K) x q) e) :=
  lowersColorWeight_fockExp_diffSeq x (fun m ↦ -(m : K) * q⁻¹ ^ m) e

private theorem hl_fockExp_exchange (x : X) {q : K} (hq : q ≠ 0) (e d : ℕ) :
    fockExp (hlLowerSeq x q) e * fockExp (hlRaiseSeq x q) d =
      ∑ r ∈ Finset.range (d + 1), if r ≤ e then
        (if r = 0 then (1 : K) else (q⁻¹ - 1) * q⁻¹ ^ (r - 1)) •
          (fockExp (hlRaiseSeq x q) (d - r) * fockExp (hlLowerSeq x q) (e - r)) else 0 := by
  have h := fockExp_exchange_field (K := K) (A := Module.End K (MvPolynomial (ℕ+ × X) K))
    (X := hlRaiseSeq x q) (Y := hlLowerSeq x q) (γ := fun m ↦ -(1 - q⁻¹ ^ m))
    (fun _ _ hi hj ↦ commute_diffSeq x (fun m ↦ -(m : K) * q⁻¹ ^ m)
      (fun m ↦ -(m : K) * q⁻¹ ^ m) hi hj)
    (fun m j hm hj ↦ by
      rw [hlLowerSeq, hlRaiseSeq, lie_diffSeq_createSeq x (fun k ↦ -(k : K) * q⁻¹ ^ k)
        (fun k ↦ q ^ k - 1) hm hj]
      split_ifs
      · congr 1
        have hpow : q⁻¹ ^ m * q ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hq)]
        linear_combination -(m : K) * hpow
      · rfl) e d
  rw [h]; exact Finset.sum_congr rfl fun r _ ↦ by rw [fockExp_one_sub_pow_neg]

/-- Jing's quadratic commutation relation for Hall–Littlewood vertex modes:
$Q_n(x; q) Q_{m + 1}(x; q) - q^{-1} Q_{n + 1}(x; q) Q_m(x; q) =
q^{-1} Q_{m + 1}(x; q) Q_n(x; q) - Q_m(x; q) Q_{n + 1}(x; q)$ for $q \neq 0$. -/
theorem hlVertexMode_quad_comm [DecidableEq X] (x : X) {q : K} (hq : q ≠ 0) (n m : ℤ) :
    hlVertexMode x q n * hlVertexMode x q (m + 1) -
      q⁻¹ • (hlVertexMode x q (n + 1) * hlVertexMode x q m) =
    q⁻¹ • (hlVertexMode x q (m + 1) * hlVertexMode x q n) -
      hlVertexMode x q m * hlVertexMode x q (n + 1) := by
  refine LinearMap.ext fun f ↦ ?_
  set D := colorDeg x f
  let A (a b : ℤ) (u v : ℕ) := if 0 ≤ a + (u : ℤ) ∧ 0 ≤ b + (v : ℤ) then
    (fockExp (hlRaiseSeq x q) (a + (u : ℤ)).toNat * fockExp (hlRaiseSeq x q) (b + (v : ℤ)).toNat *
      (fockExp (hlLowerSeq x q) u * fockExp (hlLowerSeq x q) v)) f else 0
  have hAsym : ∀ a b u v, A a b u v = A b a v u := fun a b u v ↦ by
    simp only [A, and_comm]; split_ifs
    · have hcR := commute_fockExp (M := hlRaiseSeq x q) (N := hlRaiseSeq x q)
        (fun _ _ hi hj ↦ commute_createSeq x (fun k ↦ q ^ k - 1) (fun k ↦ q ^ k - 1) hi hj)
        (a + (u : ℤ)).toNat (b + (v : ℤ)).toNat
      have hcL := commute_fockExp (M := hlLowerSeq x q) (N := hlLowerSeq x q)
        (fun _ _ hi hj ↦ commute_diffSeq x (fun k ↦ -(k : K) * q⁻¹ ^ k)
          (fun k ↦ -(k : K) * q⁻¹ ^ k) hi hj) u v
      rw [hcR.eq, hcL.eq]
    · rfl
  let c (r : ℕ) : K := if r = 0 then 1 else (q⁻¹ - 1) * q⁻¹ ^ (r - 1)
  have hrel : ∀ (a b : ℤ) (u v : ℕ),
      (if 0 ≤ b + 1 + (v : ℤ) then ∑ r ∈ Finset.range ((b + 1 + (v : ℤ)).toNat + 1),
        c r • A (a + (r : ℤ)) (b + 1 - (r : ℤ)) u v else 0) -
      q⁻¹ • (if 0 ≤ b + (v : ℤ) then ∑ r ∈ Finset.range ((b + (v : ℤ)).toNat + 1),
        c r • A (a + 1 + (r : ℤ)) (b - (r : ℤ)) u v else 0) =
      A a (b + 1) u v - A (a + 1) b u v := fun a b u v ↦ by
    by_cases hbv1 : 0 ≤ b + 1 + (v : ℤ)
    · simp only [hbv1, ↓reduceIte]
      rcases hd : (b + 1 + (v : ℤ)).toNat with _ | d'
      · have hnb : ¬ 0 ≤ b + (v : ℤ) := by omega
        simp [hnb, c, show A (a + 1) b u v = 0 by simp [A, hnb], show b + 1 - 0 = b + 1 by ring]
      · simp only [show 0 ≤ b + (v : ℤ) by omega, ↓reduceIte,
          show (b + (v : ℤ)).toNat = d' by omega]
        rw [Finset.sum_range_succ' _ (d' + 1), Finset.sum_range_succ' _ d',
          Finset.sum_range_succ' _ d', smul_add, Finset.smul_sum, Finset.sum_congr rfl fun k _ ↦ by
            rw [show c (k + 1 + 1) = q⁻¹ * c (k + 1) by simp [c, pow_succ']; ring,
              show a + ((k + 1 + 1 : ℕ) : ℤ) = a + 1 + ((k + 1 : ℕ) : ℤ) by push_cast; ring,
              show b + 1 - ((k + 1 + 1 : ℕ) : ℤ) = b - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
              mul_smul]]
        simp only [c, ↓reduceIte, Nat.succ_ne_zero, Nat.sub_self, pow_zero, mul_one, Nat.cast_zero,
          add_zero, sub_zero, Nat.zero_add, Nat.cast_one, one_smul, sub_smul,
          show b + 1 - 1 = b by ring]; abel
    · have hnb : ¬ 0 ≤ b + (v : ℤ) := by omega
      simp [hbv1, hnb, show A a (b + 1) u v = 0 by simp [A, hbv1],
        show A (a + 1) b u v = 0 by simp [A, hnb]]
  have hexpand : ∀ a b : ℤ, (hlVertexMode x q a * hlVertexMode x q (b + 1) -
        q⁻¹ • (hlVertexMode x q (a + 1) * hlVertexMode x q b)) f =
      ∑ u ∈ Finset.range (D + 1), ∑ v ∈ Finset.range (D + 1),
        (A a (b + 1) u v - A (a + 1) b u v) := fun a b ↦ by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]; unfold hlVertexMode
    rw [normalVertexMode_mul_apply_of_exchange (lowersColorWeight_hlLower x q)
        (lowersColorWeight_hlLower x q) (hl_fockExp_exchange x hq),
      normalVertexMode_mul_apply_of_exchange (lowersColorWeight_hlLower x q)
        (lowersColorWeight_hlLower x q) (hl_fockExp_exchange x hq),
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← hrel a b u v]; congr 1
    · by_cases h1 : 0 ≤ b + 1 + (v : ℤ)
      · simp only [h1, ↓reduceIte]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        simp only [c, A, show 0 ≤ b + 1 - (r : ℤ) + (v : ℤ) by omega, and_true,
          show (b + 1 + (v : ℤ)).toNat - r = (b + 1 - (r : ℤ) + (v : ℤ)).toNat by omega,
          show a + (u : ℤ) + (r : ℤ) = a + (r : ℤ) + (u : ℤ) by ring]
        split_ifs <;> simp
      · simp [h1]
    · congr 1; by_cases h2 : 0 ≤ b + (v : ℤ)
      · simp only [h2, ↓reduceIte]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        simp only [c, A, show 0 ≤ b - (r : ℤ) + (v : ℤ) by omega, and_true,
          show (b + (v : ℤ)).toNat - r = (b - (r : ℤ) + (v : ℤ)).toNat by omega,
          show a + 1 + (u : ℤ) + (r : ℤ) = a + 1 + (r : ℤ) + (u : ℤ) by ring]
        split_ifs <;> simp
      · simp [h2]
  have hneg : (q⁻¹ • (hlVertexMode x q (m + 1) * hlVertexMode x q n) -
        hlVertexMode x q m * hlVertexMode x q (n + 1)) f =
      -((hlVertexMode x q m * hlVertexMode x q (n + 1) -
        q⁻¹ • (hlVertexMode x q (m + 1) * hlVertexMode x q n)) f) := by
    simp only [LinearMap.sub_apply]; abel
  rw [hexpand n m, hneg, hexpand m n,
    Finset.sum_comm (f := fun u v ↦ A m (n + 1) u v - A (m + 1) n u v),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hAsym m (n + 1) v u, hAsym (m + 1) n v u]; abel

/-- Adjacent $q$-commutation for Jing's Hall–Littlewood vertex operators:
$Q_m(x; q) Q_{m + 1}(x; q) = q^{-1} Q_{m + 1}(x; q) Q_m(x; q)$ for $q \neq 0$. -/
theorem hlVertexMode_adj_comm [DecidableEq X] (x : X) {q : K} (hq : q ≠ 0) (m : ℤ) :
    hlVertexMode x q m * hlVertexMode x q (m + 1) =
      q⁻¹ • (hlVertexMode x q (m + 1) * hlVertexMode x q m) := by
  have hquad := hlVertexMode_quad_comm (K := K) x hq m m
  set D := hlVertexMode x q m * hlVertexMode x q (m + 1) -
    q⁻¹ • (hlVertexMode x q (m + 1) * hlVertexMode x q m)
  have h2 : (2 : K) • D = 0 := by
    rw [show (2 : K) = 1 + 1 by ring, add_smul, one_smul]
    exact add_eq_zero_iff_eq_neg.mpr (hquad.trans (by simp only [D]; abel))
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Exact adjointness between `hlHalfE x r` and `hlHalfEStar x q r` under `bosonicFockInner γ`
when $\gamma(m, x) = m / (q^m - 1)$ along color $x$. -/
theorem bosonicFockInner_hlHalfE_left {γ : ℕ+ → X → K} {x : X} {q : K}
    (hγ : ∀ m : ℕ+, γ m x = ((m : ℕ) : K) / (q ^ (m : ℕ) - 1)) (r : ℕ)
    (u v : MvPolynomial (ℕ+ × X) K) :
    bosonicFockInner γ (hlHalfE x r u) v = bosonicFockInner γ u (hlHalfEStar x q r v) := by
  refine bosonicFockInner_fockExp_left γ (fun m hm u' v' ↦ ?_)
    (fun _ _ hi hj ↦ commute_diffSeq x (fun k ↦ (-1 : K) ^ (k - 1) * k / (q ^ k - 1))
      (fun k ↦ (-1 : K) ^ (k - 1) * k / (q ^ k - 1)) hi hj) r u v
  have hm0 : 0 < m := hm; let pm : ℕ+ := ⟨m, hm0⟩; simp only [hm0, ↓reduceDIte]
  have hcoeff : (-1 : K) ^ (m - 1) * (m : K) / (q ^ m - 1) =
      (-1 : K) ^ (m - 1) * γ pm x := by rw [hγ pm, PNat.mk_coe, mul_div_assoc]
  rw [hcoeff, mul_smul]
  change bosonicFockInner γ (((-1 : K) ^ (m - 1)) • bosonCreate pm x u') v' =
    bosonicFockInner γ u' (((-1 : K) ^ (m - 1)) • bosonAnnihilate γ pm x v')
  simp only [map_smul, LinearMap.smul_apply, bosonicFockInner_bosonCreate_left]

private theorem hlHalfEStar_exchange_hlRaise (x : X) {q : K}
    (hq : ∀ m, 1 ≤ m → q ^ m ≠ 1) (r d : ℕ) :
    hlHalfEStar x q r * fockExp (hlRaiseSeq x q) d =
      fockExp (hlRaiseSeq x q) d * hlHalfEStar x q r +
        if 1 ≤ d ∧ 1 ≤ r then
          fockExp (hlRaiseSeq x q) (d - 1) * hlHalfEStar x q (r - 1) else 0 := by
  have hex := fockExp_exchange_field (K := K) (A := Module.End K (MvPolynomial (ℕ+ × X) K))
    (X := hlRaiseSeq x q)
    (Y := fun m ↦ if h : 0 < m then ((-1 : K) ^ (m - 1) * m / (q ^ m - 1)) • bosonDiff ⟨m, h⟩ x
      else 0) (γ := fun m ↦ (-1 : K) ^ (m - 1))
    (fun _ _ hi hj ↦ commute_diffSeq x (fun k ↦ (-1 : K) ^ (k - 1) * k / (q ^ k - 1))
      (fun k ↦ (-1 : K) ^ (k - 1) * k / (q ^ k - 1)) hi hj)
    (fun m j hm hj ↦ by
      rw [hlRaiseSeq, lie_diffSeq_createSeq x (fun k ↦ (-1 : K) ^ (k - 1) * k / (q ^ k - 1))
        (fun k ↦ q ^ k - 1) hm hj]
      split_ifs
      · congr 1; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hq m hm)), mul_comm]
      · rfl) r d
  change fockExp _ r * fockExp (hlRaiseSeq x q) d = _
  rw [hex, Finset.sum_congr rfl fun k _ ↦ by rw [fockExp_alt_one]]
  rcases d with _ | d; · simp [hlHalfEStar]
  rw [Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add]
  simp only [Nat.zero_le, ↓reduceIte, one_smul, Nat.sub_zero, Nat.succ_ne_zero,
    Nat.add_sub_cancel, Nat.succ_le_succ_iff, true_and]
  by_cases hr : 1 ≤ r <;> simp [hr, add_comm, hlHalfEStar]

/-- Exchange identity between $E_r^*(x; q)$ and $Q_n(x; q)$:
$E_r^*(x; q) Q_n(x; q) = Q_n(x; q) E_r^*(x; q) + \mathbf{1}_{r \ge 1}\, Q_{n - 1}(x; q)
E_{r - 1}^*(x; q)$ when $q^m \neq 1$ for all $m \ge 1$. -/
theorem hlHalfEStar_mul_hlVertexMode [DecidableEq X] (x : X) {q : K}
    (hq : ∀ m, 1 ≤ m → q ^ m ≠ 1) (r : ℕ) (n : ℤ) :
    hlHalfEStar x q r * hlVertexMode x q n =
      hlVertexMode x q n * hlHalfEStar x q r +
        if 1 ≤ r then hlVertexMode x q (n - 1) * hlHalfEStar x q (r - 1) else 0 := by
  refine LinearMap.ext fun f ↦ ?_
  have hcomm_En : ∀ a e, Commute (hlHalfEStar x q a) (fockExp (hlLowerSeq x q) e) :=
    fun a e ↦ commute_fockExp (fun _ _ hi hj ↦ commute_diffSeq x
      (fun k ↦ (-1 : K) ^ (k - 1) * k / (q ^ k - 1)) (fun k ↦ -(k : K) * q⁻¹ ^ k) hi hj) a e
  have hlow : ∀ k, LowersColorWeight x k (hlHalfEStar x q k) := fun k ↦
    lowersColorWeight_fockExp_diffSeq x (fun m ↦ (-1 : K) ^ (m - 1) * m / (q ^ m - 1)) k
  simp only [LinearMap.add_apply, mul_apply_eq_comp]; unfold hlVertexMode
  rw [normalVertexMode_apply_eq_sum_of_le (lowersColorWeight_hlLower x q) n f le_rfl,
    map_sum, normalVertexMode_apply_eq_sum_of_le (lowersColorWeight_hlLower x q) n _
      ((hlow r).colorDeg_le f)]
  by_cases hr : 1 ≤ r
  · simp only [hr, ↓reduceIte, mul_apply_eq_comp]
    rw [normalVertexMode_apply_eq_sum_of_le (lowersColorWeight_hlLower x q) (n - 1) _
        ((hlow (r - 1)).colorDeg_le f), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hc1 := LinearMap.congr_fun (hcomm_En r e).eq f
    have hc2 := LinearMap.congr_fun (hcomm_En (r - 1) e).eq f
    simp only [mul_apply_eq_comp] at hc1 hc2
    by_cases hne : 0 ≤ n + (e : ℤ)
    · simp only [hne, ↓reduceIte]
      have hex := LinearMap.congr_fun
        (hlHalfEStar_exchange_hlRaise x hq r (n + (e : ℤ)).toNat) (fockExp (hlLowerSeq x q) e f)
      simp only [mul_apply_eq_comp, LinearMap.add_apply, hr, and_true] at hex
      rw [hex, hc1]; congr 1
      by_cases hne1 : 0 ≤ n - 1 + (e : ℤ)
      · simp [hne1, show 1 ≤ (n + (e : ℤ)).toNat by omega,
          show (n + (e : ℤ)).toNat - 1 = (n - 1 + (e : ℤ)).toNat by omega, hc2]
      · simp [hne1, show ¬ 1 ≤ (n + (e : ℤ)).toNat by omega]
    · simp [hne, show ¬ 0 ≤ n - 1 + (e : ℤ) by omega]
  · simp only [hr, ↓reduceIte, LinearMap.zero_apply, add_zero]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hne : 0 ≤ n + (e : ℤ)
    · simp only [hne, ↓reduceIte]
      have hex := LinearMap.congr_fun (by
        simpa [hr] using hlHalfEStar_exchange_hlRaise x hq r (n + (e : ℤ)).toNat)
        (fockExp (hlLowerSeq x q) e f)
      have hc1 := LinearMap.congr_fun (hcomm_En r e).eq f
      simp only [mul_apply_eq_comp] at hex hc1; rw [hex, hc1]
    · simp [hne]

/-- Half-vertex annihilation on products of Hall–Littlewood vertex modes:
$E_r^*(x; q)(Q_{\nu_0}(x; q) \cdots Q_{\nu_{l - 1}}(x; q) \cdot 1) =
\sum_{s \in \binom{[l]}{r}} Q_{\nu_0 - \mathbf{1}_{0 \in s}}(x; q) \cdots
Q_{\nu_{l - 1} - \mathbf{1}_{l - 1 \in s}}(x; q) \cdot 1$ when $q^m \neq 1$ ($m \ge 1$). -/
theorem hlHalfEStar_hlVertexModeProd_vac [DecidableEq X] (x : X) {q : K}
    (hq : ∀ m, 1 ≤ m → q ^ m ≠ 1) :
    ∀ (l : ℕ) (ν : Fin l → ℤ) (r : ℕ),
      hlHalfEStar x q r ((List.ofFn (fun i ↦ hlVertexMode x q (ν i))).prod 1) =
        ∑ s ∈ Finset.powersetCard r (Finset.univ : Finset (Fin l)),
          (List.ofFn (fun i ↦ hlVertexMode x q (ν i - if i ∈ s then 1 else 0))).prod 1
  | 0, _, 0 => by simp [hlHalfEStar]
  | 0, _, r + 1 => by
    have h0 := (lowersColorWeight_fockExp_diffSeq (K := K) x
      (fun m ↦ (-1 : K) ^ (m - 1) * m / (q ^ m - 1)) (r + 1)).apply_eq_zero (f := 1) (by simp)
    simpa [hlHalfEStar] using h0
  | _ + 1, _, 0 => by simp [hlHalfEStar]
  | l + 1, ν, r + 1 => by
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
    have hex := LinearMap.congr_fun (hlHalfEStar_mul_hlVertexMode x hq (r + 1) (ν 0))
      ((List.ofFn (fun i : Fin l ↦ hlVertexMode x q (ν i.succ))).prod 1)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, Nat.le_add_left, ↓reduceIte,
      Nat.add_sub_cancel] at hex
    rw [hex, hlHalfEStar_hlVertexModeProd_vac x hq l (fun i ↦ ν i.succ) (r + 1),
      hlHalfEStar_hlVertexModeProd_vac x hq l (fun i ↦ ν i.succ) r, map_sum, map_sum,
      sum_powersetCard_fin_succ l r]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;>
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp] <;> simp

private theorem hlHalfEStar_mul_hlVertexMode_pow [DecidableEq X] (x : X) {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m, 1 ≤ m → q ^ m ≠ 1) (n : ℤ) :
    ∀ (k a : ℕ) (f : MvPolynomial (ℕ+ × X) K),
      hlHalfEStar x q a ((hlVertexMode x q n ^ k) f) =
        ∑ b ∈ Finset.range (k + 1), if b ≤ a then
          QAnalogue.qBinom q⁻¹ k b •
            ((hlVertexMode x q n ^ (k - b) * hlVertexMode x q (n - 1) ^ b)
              (hlHalfEStar x q (a - b) f)) else 0
  | 0, _, _ => by simp
  | _ + 1, 0, _ => by rw [Finset.sum_range_succ']; simp [hlHalfEStar]
  | k + 1, a + 1, f => by
    let Q := hlVertexMode x q; let E := hlHalfEStar x q; let qb := QAnalogue.qBinom q⁻¹
    rw [pow_succ', mul_apply_eq_comp]
    have hex := LinearMap.congr_fun (hlHalfEStar_mul_hlVertexMode x hq (a + 1) n) ((Q n ^ k) f)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, Nat.le_add_left, ↓reduceIte,
      Nat.add_sub_cancel] at hex
    rw [hex, hlHalfEStar_mul_hlVertexMode_pow x hq0 hq n k (a + 1) f,
      hlHalfEStar_mul_hlVertexMode_pow x hq0 hq n k a f, map_sum, map_sum]
    have hadj_pow : ∀ p : ℕ, Q (n - 1) * Q n ^ p = (q⁻¹ ^ p) • (Q n ^ p * Q (n - 1)) := fun p ↦ by
      have h1 : Q (n - 1) * Q n = q⁻¹ • (Q n * Q (n - 1)) := by
        simpa [sub_add_cancel] using hlVertexMode_adj_comm x hq0 (n - 1)
      induction p with
      | zero => simp
      | succ p ihp =>
        rw [pow_succ, ← mul_assoc, ihp, smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul,
          ← pow_succ, ← mul_assoc, ← pow_succ]
    have hL : (∑ b ∈ Finset.range (k + 1), Q n (if b ≤ a + 1 then
          qb k b • ((Q n ^ (k - b) * Q (n - 1) ^ b) (E (a + 1 - b) f)) else 0)) =
        (Q n ^ (k + 1) * Q (n - 1) ^ 0) (E (a + 1) f) + ∑ b ∈ Finset.range (k + 1),
          if b + 1 ≤ a + 1 then qb k (b + 1) • ((Q n ^ (k - b) * Q (n - 1) ^ (b + 1)) (E (a - b) f))
          else 0 := by
      rw [Finset.sum_subset (Finset.range_mono (Nat.le_succ (k + 1))) fun b hb hnot ↦ by
        rw [Finset.mem_range] at hb hnot; obtain rfl : b = k + 1 := by omega
        dsimp only [qb]; rw [QAnalogue.qBinom_eq_zero_of_lt q⁻¹ (Nat.lt_succ_self k)]
        split_ifs <;> simp, Finset.sum_range_succ' _ (k + 1), add_comm]; congr 1
      · simp [qb, pow_succ', mul_apply_eq_comp]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_; rw [Finset.mem_range] at hb
        by_cases hba : b + 1 ≤ a + 1
        · simp only [hba, ↓reduceIte, map_smul, Nat.add_sub_add_right]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hb) with rfl | hlt
          · dsimp only [qb]
            rw [QAnalogue.qBinom_eq_zero_of_lt q⁻¹ (Nat.lt_succ_self b), zero_smul, zero_smul]
          · congr 1; have hsub : k - b = (k - (b + 1)) + 1 := by omega
            simpa only [mul_apply_eq_comp] using LinearMap.congr_fun
              (by rw [hsub, pow_succ' _ (k - (b + 1)), mul_assoc] :
                Q n * (Q n ^ (k - (b + 1)) * Q (n - 1) ^ (b + 1)) =
                Q n ^ (k - b) * Q (n - 1) ^ (b + 1)) (E (a - b) f)
        · simp [hba]
    have hR : (∑ b ∈ Finset.range (k + 1), Q (n - 1) (if b ≤ a then
          qb k b • ((Q n ^ (k - b) * Q (n - 1) ^ b) (E (a - b) f)) else 0)) =
        ∑ b ∈ Finset.range (k + 1), if b + 1 ≤ a + 1 then (q⁻¹ ^ (k - b) * qb k b) •
          ((Q n ^ (k - b) * Q (n - 1) ^ (b + 1)) (E (a - b) f)) else 0 :=
      Finset.sum_congr rfl fun b _ ↦ by
        by_cases hba : b ≤ a
        · simp only [hba, Nat.succ_le_succ hba, ↓reduceIte, map_smul]
          have happ := LinearMap.congr_fun (hadj_pow (k - b)) ((Q (n - 1) ^ b) (E (a - b) f))
          rw [show Q (n - 1) ((Q n ^ (k - b) * Q (n - 1) ^ b) (E (a - b) f)) =
            (q⁻¹ ^ (k - b)) • ((Q n ^ (k - b) * Q (n - 1) ^ (b + 1)) (E (a - b) f)) by
              simpa [mul_apply_eq_comp, mul_assoc, pow_succ'] using happ, smul_smul, mul_comm]
        · simp [hba, show ¬ b + 1 ≤ a + 1 by omega]
    rw [hL, hR, add_assoc, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (k + 1), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hba : b + 1 ≤ a + 1
      · simp only [hba, ↓reduceIte, Nat.add_sub_add_right, ← add_smul, qb,
          ← QAnalogue.qBinom_succ_succ', Q, E]
      · simp [hba]
    · simp [Q, E]

/-- Repeated Hall–Littlewood vertex modes under $E_r^*(x; q)$:
$E_r^*(x; q)(Q_n(x; q)^m \cdot 1) = \binom{m}{r}_{q^{-1}}\, Q_n(x; q)^{m - r} Q_{n - 1}(x; q)^r
\cdot 1$ when $q \neq 0$ and $q^k \neq 1$ ($k \ge 1$). -/
theorem hlHalfEStar_hlVertexMode_pow_vac [DecidableEq X] (x : X) {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m, 1 ≤ m → q ^ m ≠ 1) (n : ℤ) (m r : ℕ) :
    hlHalfEStar x q r ((hlVertexMode x q n ^ m) 1) =
      QAnalogue.qBinom q⁻¹ m r • ((hlVertexMode x q n ^ (m - r) *
        hlVertexMode x q (n - 1) ^ r) 1) := by
  rw [hlHalfEStar_mul_hlVertexMode_pow x hq0 hq n m r 1]
  have hcongr : ∀ b ∈ Finset.range (m + 1), (if b ≤ r then QAnalogue.qBinom q⁻¹ m b •
        ((hlVertexMode x q n ^ (m - b) * hlVertexMode x q (n - 1) ^ b)
          (hlHalfEStar x q (r - b) 1)) else 0) =
      if b = r then QAnalogue.qBinom q⁻¹ m r •
        ((hlVertexMode x q n ^ (m - r) * hlVertexMode x q (n - 1) ^ r) 1) else 0 := fun b _ ↦ by
    by_cases hbr : b = r
    · subst hbr; simp [hlHalfEStar]
    · by_cases hle : b ≤ r
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - b ≠ 0)
        have h0 : hlHalfEStar (K := K) x q (k + 1) 1 = 0 :=
          (lowersColorWeight_fockExp_diffSeq x _ (k + 1)).apply_eq_zero (by simp)
        simp [hbr, hle, hk, h0]
      · simp [hbr, hle]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  by_cases hr : r < m + 1
  · simp [Finset.mem_range.mpr hr]
  · simp [Finset.mem_range, hr, QAnalogue.qBinom_eq_zero_of_lt q⁻¹ (by omega : m < r)]

/-- Hall–Littlewood vertex-operator polynomial $Q_\nu(x; q) \cdot 1 :=
Q_{\nu_1}(x; q) \cdots Q_{\nu_\ell}(x; q) \cdot 1$ indexed by a Young diagram $\nu$. -/
noncomputable def hlVertexModeDiagram [DecidableEq X] (x : X) (q : K) (ν : YoungDiagram) :
    MvPolynomial (ℕ+ × X) K :=
  ((ν.rowLens.map fun k : ℕ ↦ hlVertexMode x q (k : ℤ)).prod) 1

theorem hlVertexModeDiagram_def [DecidableEq X] (x : X) (q : K) (ν : YoungDiagram) :
    hlVertexModeDiagram x q ν = ((ν.rowLens.map fun k : ℕ ↦ hlVertexMode x q (k : ℤ)).prod) 1 :=
  rfl

/-- Constructive decidability of `YoungDiagram.IsVerticalStrip` via bounded row-length checks. -/
def decIsVerticalStrip (μ ν : YoungDiagram) : Decidable (μ.IsVerticalStrip ν) :=
  decidable_of_iff
    (∀ i < max (μ.colLen 0) (ν.colLen 0), ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1)
    (by
      rw [YoungDiagram.isVerticalStrip_iff]; refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
      by_cases hi : i < max (μ.colLen 0) (ν.colLen 0); · exact h i hi
      rw [not_lt, max_le_iff] at hi
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi.1,
        YoungDiagram.rowLen_eq_zero_of_colLen_le hi.2]; omega)

/-- Finite set of subdiagrams $\mu \le \nu$ with $\nu / \mu$ a vertical strip of size $r$. -/
noncomputable def verticalStripSubdiagrams (ν : YoungDiagram) (r : ℕ) : Finset YoungDiagram :=
  @Finset.filter YoungDiagram (fun μ ↦ ν.IsVerticalStrip μ ∧ ν.card = μ.card + r)
    (fun μ ↦ @instDecidableAnd _ _ (decIsVerticalStrip ν μ) (Nat.decEq _ _))
    (YoungDiagram.finite_Iic ν).toFinset

@[simp] theorem mem_verticalStripSubdiagrams {ν μ : YoungDiagram} {r : ℕ} :
    μ ∈ verticalStripSubdiagrams ν r ↔ ν.IsVerticalStrip μ ∧ ν.card = μ.card + r := by
  simp only [verticalStripSubdiagrams, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_Iic]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.le, h⟩⟩

private theorem hlVertexMode_zero_pow_vac [DecidableEq X] (x : X) (q : K) (k : ℕ) :
    (hlVertexMode x q 0 ^ k) 1 = 1 := by
  induction k with
  | zero => simp
  | succ _ ih => rw [pow_succ', mul_apply_eq_comp, ih, hlVertexMode_vac]; simp

private noncomputable def hlAscProd [DecidableEq X] (x : X) (q : K) (s : ℕ) :
    ∀ {L : ℕ}, (Fin L → ℕ) → Module.End K (MvPolynomial (ℕ+ × X) K)
  | 0, _ => 1
  | _ + 1, m => hlAscProd x q (s + 1) (fun i ↦ m i.succ) *
      hlVertexMode x q ((s + 1 : ℕ) : ℤ) ^ m 0

private theorem hlVertexModeDiagram_eq_hlAscProd [DecidableEq X] (x : X) (q : K)
    (ν : YoungDiagram) {M : ℕ} (hM : ν.rowLen 0 ≤ M) :
    hlVertexModeDiagram x q ν =
      hlAscProd x q 0 (fun j : Fin M ↦ ν.colLen j - ν.colLen (j + 1)) 1 := by
  let g (k : ℕ) := hlVertexMode (K := K) x q (k : ℤ)
  have haux : ∀ (L s : ℕ), ν.colLen (s + L) = 0 →
      ((List.range (ν.colLen s)).map fun i ↦ g (ν.rowLen i)).prod =
        hlAscProd x q s (fun j : Fin L ↦ ν.colLen (s + j) - ν.colLen (s + j + 1)) := fun L ↦ by
    induction L with
    | zero => intro s hs; rw [Nat.add_zero] at hs; simp [hlAscProd, hs]
    | succ L ih =>
      intro s hs
      have hle : ν.colLen (s + 1) ≤ ν.colLen s := ν.colLen_anti s (s + 1) (Nat.le_succ s)
      have hconst : ((List.range (ν.colLen s - ν.colLen (s + 1))).map
          fun k ↦ g (ν.rowLen (ν.colLen (s + 1) + k))) =
          List.replicate (ν.colLen s - ν.colLen (s + 1)) (g (s + 1)) := by
        refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
        simp only [List.length_map, List.length_range] at hk1
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        have hlt1 := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (by omega) : (ν.colLen (s + 1) + k, s) ∈ ν)
        have hlt2 : ¬ s + 1 < ν.rowLen (ν.colLen (s + 1) + k) := fun h ↦ by
          have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); omega
        exact congrArg g (by omega)
      have hrange : ((List.range (ν.colLen s)).map fun i ↦ g (ν.rowLen i)).prod =
          ((List.range (ν.colLen (s + 1))).map fun i ↦ g (ν.rowLen i)).prod *
            g (s + 1) ^ (ν.colLen s - ν.colLen (s + 1)) := by
        have hsp : ν.colLen s = ν.colLen (s + 1) + (ν.colLen s - ν.colLen (s + 1)) := by omega
        conv_lhs => rw [hsp]
        rw [List.range_add, List.map_append, List.prod_append, List.map_map]; congr 1
        exact (congrArg List.prod hconst).trans (List.prod_replicate _ _)
      rw [hrange, ih (s + 1) (by rwa [show s + 1 + L = s + (L + 1) by omega])]
      simp only [hlAscProd, Fin.val_zero, add_zero, g]
      congr 2; ext i; simp only [Fin.val_succ, show s + 1 + (i : ℕ) = s + ((i : ℕ) + 1) by omega]
  have h0 := haux M 0 (by simpa using TauCeti.colLen_eq_zero_of_rowLen_le hM)
  simp only [zero_add] at h0; unfold hlVertexModeDiagram; rw [YoungDiagram.rowLens, List.map_map]
  exact congrArg (fun T : Module.End K _ ↦ T 1) h0

private theorem hlHalfEStar_hlAscProd [DecidableEq X] (x : X) {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m, 1 ≤ m → q ^ m ≠ 1) :
    ∀ (L s : ℕ) (m : Fin L → ℕ) (a : ℕ) (f : MvPolynomial (ℕ+ × X) K),
      hlHalfEStar x q a (hlAscProd x q s m f) =
        ∑ d ∈ Fintype.piFinset (fun j : Fin L ↦ Finset.range (m j + 1)),
          if (∑ j : Fin L, d j) ≤ a then
            (∏ j : Fin L, QAnalogue.qBinom q⁻¹ (m j) (d j)) •
              ((hlAscProd x q s (fun j : Fin L ↦
                  m j - d j + if h : (j : ℕ) + 1 < L then d ⟨(j : ℕ) + 1, h⟩ else 0) *
                hlVertexMode x q (s : ℤ) ^ (if h0 : 0 < L then d ⟨0, h0⟩ else 0))
                (hlHalfEStar x q (a - ∑ j : Fin L, d j) f)) else 0
  | 0, _, m, _, _ => by
    have hpi : Fintype.piFinset (fun j : Fin 0 ↦ Finset.range (m j + 1)) = {Fin.elim0} := by
      ext d; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim d Fin.elim0, fun _ i ↦ Fin.elim0 i⟩
    rw [hpi]; simp [hlAscProd]
  | L + 1, s, m, a, f => by
    rw [hlAscProd, mul_apply_eq_comp,
      hlHalfEStar_hlAscProd x hq0 hq L (s + 1) (fun i ↦ m i.succ) a
        ((hlVertexMode x q ((s + 1 : ℕ) : ℤ) ^ m 0) f)]
    let consN (d0 : ℕ) (d' : Fin L → ℕ) : Fin (L + 1) → ℕ := Fin.cases d0 d'
    have hstep : ∀ d' ∈ Fintype.piFinset (fun i : Fin L ↦ Finset.range (m i.succ + 1)),
        (if (∑ i : Fin L, d' i) ≤ a then
          (∏ i : Fin L, QAnalogue.qBinom q⁻¹ (m i.succ) (d' i)) •
            ((hlAscProd x q (s + 1) (fun i : Fin L ↦
                m i.succ - d' i + if h : (i : ℕ) + 1 < L then d' ⟨(i : ℕ) + 1, h⟩ else 0) *
              hlVertexMode x q ((s + 1 : ℕ) : ℤ) ^ (if h0 : 0 < L then d' ⟨0, h0⟩ else 0))
              (hlHalfEStar x q (a - ∑ i : Fin L, d' i)
                ((hlVertexMode x q ((s + 1 : ℕ) : ℤ) ^ m 0) f))) else 0) =
        ∑ d0 ∈ Finset.range (m 0 + 1), if d0 + (∑ i : Fin L, d' i) ≤ a then
          (QAnalogue.qBinom q⁻¹ (m 0) d0 * ∏ i : Fin L, QAnalogue.qBinom q⁻¹ (m i.succ) (d' i)) •
            ((hlAscProd x q s (fun j : Fin (L + 1) ↦ m j - consN d0 d' j +
                if h : (j : ℕ) + 1 < L + 1 then consN d0 d' ⟨(j : ℕ) + 1, h⟩ else 0) *
              hlVertexMode x q (s : ℤ) ^ d0)
              (hlHalfEStar x q (a - (d0 + ∑ i : Fin L, d' i)) f)) else 0 := fun d' _ ↦ by
      by_cases hle : (∑ i : Fin L, d' i) ≤ a
      · simp only [hle, ↓reduceIte]
        rw [hlHalfEStar_mul_hlVertexMode_pow x hq0 hq ((s + 1 : ℕ) : ℤ) (m 0)
          (a - ∑ i : Fin L, d' i) f, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun d0 _ ↦ ?_
        by_cases hd0_le : d0 ≤ a - ∑ i : Fin L, d' i
        · simp only [hd0_le, show d0 + (∑ i : Fin L, d' i) ≤ a by omega, ↓reduceIte, map_smul,
            smul_smul, mul_comm (∏ _, _),
            show a - (∑ i : Fin L, d' i) - d0 = a - (d0 + ∑ i : Fin L, d' i) by omega]
          congr 1; rw [show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by push_cast; ring,
            ← mul_apply_eq_comp, ← mul_assoc]; congr 2
          rw [hlAscProd, mul_assoc, ← pow_add]; congr 1
          · congr 1; ext i; change _ = m i.succ - d' i + _
            by_cases hi : (i : ℕ) + 1 < L
            · simp only [hi, show (i.succ : ℕ) + 1 < L + 1 by simp [Fin.val_succ]; omega,
                ↓reduceDIte]; rfl
            · simp only [hi, show ¬ (i.succ : ℕ) + 1 < L + 1 by simp [Fin.val_succ]; omega,
                ↓reduceDIte]
          · congr 1; simp only [Fin.val_zero, zero_add]
            by_cases hL0 : 0 < L
            · have hL1 : 1 < L + 1 := Nat.succ_lt_succ hL0
              have hc0 : consN d0 d' ⟨1, hL1⟩ = d' ⟨0, hL0⟩ := rfl
              simp [hL0, hL1, hc0, consN, Nat.add_comm]
            · simp [hL0, show ¬ 1 < L + 1 by omega, consN]
        · simp [hd0_le, show ¬ d0 + (∑ i : Fin L, d' i) ≤ a by omega]
      · simp only [hle, ↓reduceIte]; symm
        exact Finset.sum_eq_zero fun d0 _ ↦ by simp [show ¬ d0 + (∑ i : Fin L, d' i) ≤ a by omega]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ consN p.1 p.2)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Fintype.mem_piFinset] at hp2 ⊢
        intro j; cases j using Fin.cases with | zero => exact hp1 | succ i => exact hp2 i)
      (fun _ _ _ _ heq ↦ Prod.ext (by simpa [consN] using congrFun heq 0)
        (funext fun i ↦ by simpa [consN] using congrFun heq i.succ))
      (fun d hd ↦ ⟨(d 0, fun i ↦ d i.succ), Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hd 0, Fintype.mem_piFinset.mpr fun i ↦
          Fintype.mem_piFinset.mp hd i.succ⟩, funext fun j ↦ by cases j using Fin.cases <;> rfl⟩)
      fun _ _ ↦ by simp [Fin.sum_univ_succ, Fin.prod_univ_succ, consN]

/-- Dual Pieri action of $E_r^*(x; q)$ on Hall–Littlewood vertex polynomials:
$E_r^*(x; q)(Q_\nu(x; q) \cdot 1) =
\sum_{\mu:\, \nu/\mu \text{ vertical strip},\, |\nu| = |\mu| + r}
\psi'_{\nu / \mu}(q^{-1})\, Q_\mu(x; q) \cdot 1$ when $q \neq 0$ and $q^m \neq 1$ ($m \ge 1$). -/
theorem hlHalfEStar_hlVertexModeDiagram_vac [DecidableEq X] (x : X) {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m, 1 ≤ m → q ^ m ≠ 1) (ν : YoungDiagram) (r : ℕ) :
    hlHalfEStar x q r (hlVertexModeDiagram x q ν) =
      ∑ μ ∈ verticalStripSubdiagrams ν r,
        TauCeti.hlPieriCoeff ν μ q⁻¹ • hlVertexModeDiagram x q μ := by
  set M := ν.rowLen 0
  let m : Fin M → ℕ := fun j ↦ ν.colLen j - ν.colLen ((j : ℕ) + 1)
  have hν_card : ν.card = ∑ j : Fin M, ν.colLen j := by
    rw [← ν.card_transpose, Fin.sum_univ_eq_sum_range]
    simpa using YoungDiagram.card_eq_sum_range_rowLen ν.transpose
      (by rw [YoungDiagram.colLen_transpose])
  rw [hlVertexModeDiagram_eq_hlAscProd x q ν (le_rfl : ν.rowLen 0 ≤ M),
    hlHalfEStar_hlAscProd x hq0 hq M 0 m r 1]
  have hterm : ∀ d ∈ Fintype.piFinset (fun j : Fin M ↦ Finset.range (m j + 1)),
      (if (∑ j : Fin M, d j) ≤ r then
        (∏ j : Fin M, QAnalogue.qBinom q⁻¹ (m j) (d j)) •
          ((hlAscProd x q 0 (fun j : Fin M ↦
              m j - d j + if h : (j : ℕ) + 1 < M then d ⟨(j : ℕ) + 1, h⟩ else 0) *
            hlVertexMode x q ((0 : ℕ) : ℤ) ^ (if h0 : 0 < M then d ⟨0, h0⟩ else 0))
            (hlHalfEStar x q (r - ∑ j : Fin M, d j) 1)) else 0) =
      if (∑ j : Fin M, d j) = r then (∏ j : Fin M, QAnalogue.qBinom q⁻¹ (m j) (d j)) •
        hlAscProd x q 0 (fun j : Fin M ↦
          m j - d j + if h : (j : ℕ) + 1 < M then d ⟨(j : ℕ) + 1, h⟩ else 0) 1 else 0 :=
    fun d _ ↦ by
      by_cases heq : (∑ j : Fin M, d j) = r
      · simp only [heq, le_rfl, ↓reduceIte, Nat.sub_self, Nat.cast_zero]
        rw [show hlHalfEStar (K := K) x q 0 1 = 1 by simp [hlHalfEStar], mul_apply_eq_comp,
          hlVertexMode_zero_pow_vac]
      · by_cases hle : (∑ j : Fin M, d j) ≤ r
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - ∑ j : Fin M, d j ≠ 0)
          have h0 : hlHalfEStar (K := K) x q (k + 1) 1 = 0 :=
            (lowersColorWeight_fockExp_diffSeq x _ (k + 1)).apply_eq_zero (by simp)
          simp [heq, hle, hk, h0]
        · simp [heq, hle]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun μ _ j ↦ ν.colLen j - μ.colLen j)
    (fun μ hμ ↦ ?_) (fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_) (fun d hd ↦ ?_) fun μ hμ ↦ ?_
  · obtain ⟨hvs, hcard⟩ := mem_verticalStripSubdiagrams.mp hμ
    have hint := YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvs
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_, ?_⟩
    · have hj := YoungDiagram.interlacedBy_iff.mp hint j
      simp only [YoungDiagram.rowLen_transpose] at hj; dsimp only [m]; omega
    · have hμ_card : μ.card = ∑ j : Fin M, μ.colLen j := by
        rw [← μ.card_transpose, Fin.sum_univ_eq_sum_range]
        simpa using YoungDiagram.card_eq_sum_range_rowLen μ.transpose
          (by rw [YoungDiagram.colLen_transpose]; exact YoungDiagram.rowLen_le_of_le hvs.le 0)
      have hdiff : (∑ j : Fin M, (ν.colLen j - μ.colLen j)) + ∑ j : Fin M, μ.colLen j =
          ∑ j : Fin M, ν.colLen j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦
          Nat.sub_add_cancel (YoungDiagram.colLen_le_of_le hvs.le j)
      dsimp only; omega
  · obtain ⟨hvs₁, -⟩ := mem_verticalStripSubdiagrams.mp hμ₁
    obtain ⟨hvs₂, -⟩ := mem_verticalStripSubdiagrams.mp hμ₂
    have htr : μ₁.transpose = μ₂.transpose := YoungDiagram.rowLen_injective (funext fun c ↦ by
      simp only [YoungDiagram.rowLen_transpose]
      rcases lt_or_ge c M with hc | hc
      · have h1 := YoungDiagram.colLen_le_of_le hvs₁.le c
        have h2 := YoungDiagram.colLen_le_of_le hvs₂.le c
        have hsub := congrFun heq ⟨c, hc⟩; dsimp at hsub; omega
      · have h0 : ν.colLen c = 0 := TauCeti.colLen_eq_zero_of_rowLen_le hc
        have h1 := (YoungDiagram.colLen_le_of_le hvs₁.le c).trans h0.le
        have h2 := (YoungDiagram.colLen_le_of_le hvs₂.le c).trans h0.le; omega)
    simpa using congrArg YoungDiagram.transpose htr
  · rcases Finset.mem_filter.mp hd with ⟨hd_pi, hd_sum⟩
    have hd_le : ∀ j : Fin M, d j ≤ m j := fun j ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hd_pi j))
    let cLen (j : Fin M) := ν.colLen j - d j
    have hc_anti : Antitone cLen := fun i j hij ↦ by
      rcases hij.eq_or_lt with rfl | hlt; · exact le_rfl
      have h1 := hd_le i; have h2 := ν.colLen_anti (i : ℕ) ((i : ℕ) + 1) (Nat.le_succ _)
      have h3 := ν.colLen_anti ((i : ℕ) + 1) j (Nat.succ_le_of_lt hlt)
      dsimp only [cLen, m] at h1 ⊢; omega
    let μ := (YoungDiagram.ofRowLensFin cLen hc_anti).transpose
    have hμ_col : ∀ c : ℕ, μ.colLen c = if hc : c < M then ν.colLen c - d ⟨c, hc⟩ else 0 :=
      fun c ↦ by
        rw [← YoungDiagram.rowLen_transpose, YoungDiagram.transpose_transpose]
        by_cases hc : c < M
        · simp only [hc, ↓reduceDIte]; exact YoungDiagram.rowLen_ofRowLensFin cLen hc_anti ⟨c, hc⟩
        · simp [hc, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le cLen hc_anti (Nat.not_lt.mp hc)]
    have hvs : ν.IsVerticalStrip μ := by
      rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose, YoungDiagram.interlacedBy_iff]
      intro c; simp only [YoungDiagram.rowLen_transpose, hμ_col]
      by_cases hc : c < M
      · have hbd := hd_le ⟨c, hc⟩; have hle_n := ν.colLen_anti c (c + 1) (Nat.le_succ c)
        dsimp only [m] at hbd; simp only [hc, ↓reduceDIte]; omega
      · simp [hc, TauCeti.colLen_eq_zero_of_rowLen_le (show M ≤ c + 1 by omega)]
    have hcard : ν.card = μ.card + r := by
      have hμ_card : μ.card = ∑ j : Fin M, (ν.colLen j - d j) := by
        rw [← μ.card_transpose, YoungDiagram.transpose_transpose, YoungDiagram.card_ofRowLensFin]
      have hadd : (∑ j : Fin M, (ν.colLen j - d j)) + ∑ j : Fin M, d j =
          ∑ j : Fin M, ν.colLen j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel ((hd_le j).trans (Nat.sub_le _ _))
      omega
    refine ⟨μ, mem_verticalStripSubdiagrams.mpr ⟨hvs, hcard⟩, funext fun j ↦ ?_⟩
    have hle_d : d j ≤ ν.colLen j := (hd_le j).trans (Nat.sub_le _ _)
    simp only [hμ_col, j.isLt, ↓reduceDIte, Fin.eta]; omega
  · obtain ⟨hvs, -⟩ := mem_verticalStripSubdiagrams.mp hμ
    have hint := YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvs
    rw [TauCeti.hlPieriCoeff_def, ← Fin.prod_univ_eq_prod_range,
      hlVertexModeDiagram_eq_hlAscProd x q μ (YoungDiagram.rowLen_le_of_le hvs.le 0)]
    congr 1; refine congrArg (fun T : Module.End K _ ↦ T 1)
      (congrArg (hlAscProd x q 0) (funext fun j ↦ ?_))
    have hj_int := YoungDiagram.interlacedBy_iff.mp hint j
    simp only [YoungDiagram.rowLen_transpose] at hj_int
    have hj1 := YoungDiagram.colLen_le_of_le hvs.le j
    have hj2 := YoungDiagram.colLen_le_of_le hvs.le ((j : ℕ) + 1)
    dsimp only [m]; by_cases hjM : (j : ℕ) + 1 < M
    · simp only [hjM, ↓reduceDIte]; omega
    · have hν0 : ν.colLen ((j : ℕ) + 1) = 0 := TauCeti.colLen_eq_zero_of_rowLen_le (by omega)
      simp only [hjM, ↓reduceDIte, hν0, Nat.eq_zero_of_le_zero (hj2.trans hν0.le)]; omega

end HallLittlewoodVertex

/-! ### Non-vacuity and non-commutativity witness over `ℚ` -/

section Witnesses

/-- Concrete non-vacuity and non-commutativity witness: at $q = 2 \in \mathbb{Q}$,
$Q_0(2) Q_1(2) \neq Q_1(2) Q_0(2)$ on `MvPolynomial (ℕ+ × Unit) ℚ`. -/
theorem hlVertexMode_zero_mul_one_ne_comm :
    hlVertexMode (K := ℚ) () 2 0 * hlVertexMode (K := ℚ) () 2 1 ≠
      hlVertexMode (K := ℚ) () 2 1 * hlVertexMode (K := ℚ) () 2 0 := by
  have hadj := hlVertexMode_adj_comm (K := ℚ) () (by norm_num : (2 : ℚ) ≠ 0) 0
  simp only [zero_add] at hadj
  have hRHS_vac : (hlVertexMode (K := ℚ) () 2 1 * hlVertexMode (K := ℚ) () 2 0) 1 =
      MvPolynomial.X ((1 : ℕ+), ()) := by
    rw [mul_apply_eq_comp, hlVertexMode_vac, ite_eq_left (le_refl (0 : ℤ)),
      Int.toNat_zero, fockExp_zero, one_apply_eq_self, hlVertexMode_vac]
    simp [fockExp_succ, hlRaiseSeq]; norm_num
  intro heq
  have h1 := LinearMap.congr_fun (heq.symm.trans hadj) 1
  rw [LinearMap.smul_apply, hRHS_vac] at h1
  have hc := congrArg (fun p : MvPolynomial (ℕ+ × Unit) ℚ ↦
    p.coeff (Finsupp.single ((1 : ℕ+), ()) 1)) h1
  simp [MvPolynomial.X, MvPolynomial.coeff_monomial] at hc

end Witnesses

end BosonicVertex
