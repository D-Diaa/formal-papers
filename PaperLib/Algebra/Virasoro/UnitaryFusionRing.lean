module

public import PaperLib.Algebra.Virasoro.MinimalModel
public import PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity
public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.QuantumGroups.QuantumInteger.Real

/-!
# Unitary Minimal Model Modular Fusion Rings

Constructs the modular Verlinde fusion ring `unitaryMinimalFusionRing p hp` of the unitary BPZ
minimal model `M(p, p + 1)` (`p ≥ 3`) on `KacLabel p (p + 1)`, proves the truncated `su(2)` fusion
rule for the fundamental generator `|1, 2|`, and proves the fusion-ring / `S`-matrix /
quantum-dimension isomorphism between the tricritical Ising model `M(4, 5)` and
`M(3, 4) ⊠ Fib`.

## Main declarations

* `LieAlgebra.Virasoro.MinimalModel.unitaryMinimalFusionRing`: modular Verlinde fusion ring of
  `M(p, p + 1)` (`p ≥ 3`) realized as the even-parity sector of
  `sl2ModularFusionRing (p - 2) ⊠ (sl2ModularFusionRing (p - 1)).rev`.
* `LieAlgebra.Virasoro.MinimalModel.unitaryMinimalFusionRing_unit`: unit is `|1, 1|`.
* `LieAlgebra.Virasoro.MinimalModel.unitaryMinimalFusionRing_twist_eq_exp`: twists equal
  `exp(2 π i h_a)`.
* `LieAlgebra.Virasoro.MinimalModel.unitaryMinimalFusionRing_sMatrix_eq`: `S`-matrix agrees with
  normalized BPZ `S`-matrix `sMatrix a b / sMatrix |1, 1| |1, 1|`.
* `LieAlgebra.Virasoro.MinimalModel.unitaryMinimalFusionRing_fusion_one_two_one`: truncated
  Chebyshev fusion rule `|1, 2| ⊗ |1, s| = |1, s - 1| ⊕ |1, s + 1|`.
* `LieAlgebra.Virasoro.MinimalModel.fourEquivIsingProdFib`,
  `LieAlgebra.Virasoro.MinimalModel.unitaryMinimalFusionRing_four_equiv_ising_deligneProd_fib`:
  explicit fusion-ring, quantum-dimension, and `S`-matrix isomorphism between `M(4, 5)` and
  `M(3, 4) ⊠ Fib`.
-/

public section

namespace LieAlgebra.Virasoro.MinimalModel

open CategoryTheory

private lemma neg_one_pow_add_two_mul (a b : ℕ) :
    (-1 : ℝ) ^ (a + 2 * b) = (-1 : ℝ) ^ a := by
  rw [pow_add, pow_mul]; norm_num

private lemma sin_nat_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.sin ((n : ℝ) * Real.pi - x) = -(-1 : ℝ) ^ n * Real.sin x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) * Real.pi - x = ((n : ℝ) * Real.pi - x) + Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_pi, ih, pow_succ]; ring

private def sl2EvenSet (p : ℕ) : Finset (sl2Alcove (p - 2) × sl2Alcove (p - 1)) :=
  Finset.univ.filter fun x ↦ Even (x.1.1 + x.2.1)

private lemma mem_sl2EvenSet_iff {p : ℕ} {x : sl2Alcove (p - 2) × sl2Alcove (p - 1)} :
    x ∈ sl2EvenSet p ↔ Even (x.1.1 + x.2.1) := by simp [sl2EvenSet]

private lemma sl2EvenSet_unit {p : ℕ} :
    ((sl2ModularFusionRing (p - 2)).deligneProd (sl2ModularFusionRing (p - 1)).rev).unit ∈
      sl2EvenSet p := by
  simp [mem_sl2EvenSet_iff]

private lemma sl2EvenSet_fusion {p : ℕ}
    {a b : sl2Alcove (p - 2) × sl2Alcove (p - 1)} (ha : a ∈ sl2EvenSet p) (hb : b ∈ sl2EvenSet p)
    (c : sl2Alcove (p - 2) × sl2Alcove (p - 1))
    (hc : ((sl2ModularFusionRing (p - 2)).deligneProd
      (sl2ModularFusionRing (p - 1)).rev).fusion a b c ≠ 0) :
    c ∈ sl2EvenSet p := by
  rw [mem_sl2EvenSet_iff] at ha hb ⊢
  simp only [ModularFusionRing.deligneProd_fusion, ModularFusionRing.rev_fusion,
    sl2ModularFusionRing_fusion] at hc
  have h1 : a.1.1 + b.1.1 + c.1.1 ≤ 2 * (p - 2) ∧ Even (a.1.1 + b.1.1 + c.1.1) ∧
      a.1.1 ≤ b.1.1 + c.1.1 ∧ b.1.1 ≤ a.1.1 + c.1.1 ∧ c.1.1 ≤ a.1.1 + b.1.1 := by
    by_contra hn
    have h0 : sl2Fusion (p - 2) a.1 b.1 c.1 = 0 := by
      change (if _ then 1 else 0) = 0
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
    exact hc (by rw [h0, zero_mul])
  have h2 : a.2.1 + b.2.1 + c.2.1 ≤ 2 * (p - 1) ∧ Even (a.2.1 + b.2.1 + c.2.1) ∧
      a.2.1 ≤ b.2.1 + c.2.1 ∧ b.2.1 ≤ a.2.1 + c.2.1 ∧ c.2.1 ≤ a.2.1 + b.2.1 := by
    by_contra hn
    have h0 : sl2Fusion (p - 1) a.2 b.2 c.2 = 0 := by
      change (if _ then 1 else 0) = 0
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
    exact hc (by rw [h0, mul_zero])
  rcases h1 with ⟨_, ⟨k₁, hk₁⟩, _⟩
  rcases h2 with ⟨_, ⟨k₂, hk₂⟩, _⟩
  rcases ha with ⟨m, hm⟩
  rcases hb with ⟨n, hn⟩
  refine ⟨k₁ + k₂ - m - n, ?_⟩
  omega

private lemma sl2EvenSet_orthog {p : ℕ} (hp : 3 ≤ p)
    {a b : sl2Alcove (p - 2) × sl2Alcove (p - 1)} (ha : a ∈ sl2EvenSet p)
    (hb : b ∈ sl2EvenSet p) :
    ∑ k ∈ sl2EvenSet p,
        ((sl2ModularFusionRing (p - 2)).deligneProd
          (sl2ModularFusionRing (p - 1)).rev).sMatrix a k *
          star (((sl2ModularFusionRing (p - 2)).deligneProd
            (sl2ModularFusionRing (p - 1)).rev).sMatrix b k) =
      if a = b then
        ((∑ m ∈ sl2EvenSet p,
          ((sl2ModularFusionRing (p - 2)).deligneProd
            (sl2ModularFusionRing (p - 1)).rev).qdim m ^ 2 : ℝ) : ℂ)
      else 0 := by
  let M := (sl2ModularFusionRing (p - 2)).deligneProd (sl2ModularFusionRing (p - 1)).rev
  let revPair : sl2Alcove (p - 2) × sl2Alcove (p - 1) →
      sl2Alcove (p - 2) × sl2Alcove (p - 1) := fun k ↦ (k.1.rev, k.2.rev)
  have hrev_mem : ∀ k, k ∈ sl2EvenSet p ↔ revPair k ∉ sl2EvenSet p := by
    intro k
    simp only [mem_sl2EvenSet_iff, revPair, Fin.val_rev]
    have hk1 : k.1.1 ≤ p - 2 := Nat.lt_succ_iff.mp k.1.2
    have hk2 : k.2.1 ≤ p - 1 := Nat.lt_succ_iff.mp k.2.2
    rw [show p - 2 + 1 - (k.1.1 + 1) = p - 2 - k.1.1 by omega,
      show p - 1 + 1 - (k.2.1 + 1) = p - 1 - k.2.1 by omega]
    have hsum : (p - 2 - k.1.1) + (p - 1 - k.2.1) = 2 * p - 3 - (k.1.1 + k.2.1) := by omega
    rw [hsum, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
    constructor <;> intro h
    · exact not_not.mpr (by
        by_contra hn
        rw [Nat.not_odd_iff_even] at h hn
        rcases h with ⟨u, hu⟩; rcases hn with ⟨v, hv⟩; omega)
    · rw [not_not] at h
      by_contra hn
      rcases h with ⟨u, hu⟩
      rcases hn with ⟨v, hv⟩; omega
  have hS_rev : ∀ x ∈ sl2EvenSet p, ∀ k, M.sMatrix x (revPair k) = M.sMatrix x k := by
    intro x hx k
    rw [mem_sl2EvenSet_iff] at hx
    simp only [M, ModularFusionRing.deligneProd_sMatrix, ModularFusionRing.rev_sMatrix,
      sl2ModularFusionRing_sMatrix, Complex.star_def, Complex.conj_ofReal, revPair]
    rw [sl2SMatrix_symm _ x.1 k.1.rev, sl2SMatrix_reflect, sl2SMatrix_symm _ k.1 x.1,
      sl2SMatrix_symm _ x.2 k.2.rev, sl2SMatrix_reflect, sl2SMatrix_symm _ k.2 x.2]
    push_cast
    rcases hx with ⟨u, hu⟩
    have hpow : (-1 : ℂ) ^ x.1.1 * (-1 : ℂ) ^ x.2.1 = 1 := by
      rw [← pow_add, hu]; norm_num
    calc ((-1 : ℂ) ^ x.1.1 * (sl2SMatrix (p - 2) x.1 k.1 : ℂ)) *
          ((-1 : ℂ) ^ x.2.1 * (sl2SMatrix (p - 1) x.2 k.2 : ℂ))
        = ((-1 : ℂ) ^ x.1.1 * (-1 : ℂ) ^ x.2.1) *
            ((sl2SMatrix (p - 2) x.1 k.1 : ℂ) * (sl2SMatrix (p - 1) x.2 k.2 : ℂ)) := by ring
      _ = _ := by rw [hpow, one_mul]
  have hQ_rev : ∀ k, M.qdim (revPair k) = M.qdim k := fun k ↦ by
    have h := hS_rev M.unit sl2EvenSet_unit k
    rw [M.sMatrix_unit_left, M.sMatrix_unit_left] at h
    exact Complex.ofReal_injective h
  have hsum_S : ∑ k ∉ sl2EvenSet p, M.sMatrix a k * star (M.sMatrix b k) =
      ∑ k ∈ sl2EvenSet p, M.sMatrix a k * star (M.sMatrix b k) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ revPair k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_)
      (fun k hk ↦ ?_) (fun k _ ↦ ?_)
    · simp only [Finset.mem_compl]; exact (hrev_mem k).mp hk
    · exact Prod.ext (by simpa [revPair] using congrArg (fun p ↦ p.1.rev) h)
        (by simpa [revPair] using congrArg (fun p ↦ p.2.rev) h)
    · refine ⟨revPair k, ?_, by simp [revPair]⟩
      rw [hrev_mem]; simpa [revPair] using Finset.mem_compl.mp hk
    · rw [hS_rev a ha k, hS_rev b hb k]
  have hsum_Q : ∑ k ∉ sl2EvenSet p, M.qdim k ^ 2 = ∑ k ∈ sl2EvenSet p, M.qdim k ^ 2 := by
    symm
    refine Finset.sum_bij (fun k _ ↦ revPair k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_)
      (fun k hk ↦ ?_) (fun k _ ↦ ?_)
    · simp only [Finset.mem_compl]; exact (hrev_mem k).mp hk
    · exact Prod.ext (by simpa [revPair] using congrArg (fun p ↦ p.1.rev) h)
        (by simpa [revPair] using congrArg (fun p ↦ p.2.rev) h)
    · refine ⟨revPair k, ?_, by simp [revPair]⟩
      rw [hrev_mem]; simpa [revPair] using Finset.mem_compl.mp hk
    · rw [hQ_rev k]
  have horth_all := M.sMatrix_orthog a b
  have hsplit_S := Finset.sum_add_sum_compl (sl2EvenSet p)
    (fun k ↦ M.sMatrix a k * star (M.sMatrix b k))
  have hsplit_Q := Finset.sum_add_sum_compl (sl2EvenSet p) (fun k ↦ M.qdim k ^ 2)
  rw [hsum_S, ← two_mul] at hsplit_S
  rw [hsum_Q, ← two_mul] at hsplit_Q
  dsimp only [M] at hsplit_S hsplit_Q horth_all
  rw [← hsplit_S, ← hsplit_Q] at horth_all
  push_cast at horth_all
  have hhalf := congrArg (fun z : ℂ ↦ z / 2) horth_all
  simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), apply_ite (fun z : ℂ ↦ z / 2),
    zero_div] at hhalf
  push_cast
  exact hhalf

private noncomputable def sl2EvenRing (p : ℕ) (hp : 3 ≤ p) :
    ModularFusionRing {x : sl2Alcove (p - 2) × sl2Alcove (p - 1) // x ∈ sl2EvenSet p} :=
  ((sl2ModularFusionRing (p - 2)).deligneProd (sl2ModularFusionRing (p - 1)).rev).restrict
    (sl2EvenSet p) sl2EvenSet_unit (fun _ hi ↦ hi)
    (fun _ ha _ hb c hc ↦ sl2EvenSet_fusion ha hb c hc)
    (fun _ ha _ hb ↦ sl2EvenSet_orthog hp ha hb)

private lemma sl2EvenRing_twist {p : ℕ} (hp : 3 ≤ p)
    (a : {x : sl2Alcove (p - 2) × sl2Alcove (p - 1) // x ∈ sl2EvenSet p}) :
    (sl2EvenRing p hp).twist a =
      sl2Twist (p - 2) a.1.1 * star (sl2Twist (p - 1) a.1.2) := rfl

private lemma sl2EvenRing_sMatrix {p : ℕ} (hp : 3 ≤ p)
    (a b : {x : sl2Alcove (p - 2) × sl2Alcove (p - 1) // x ∈ sl2EvenSet p}) :
    (sl2EvenRing p hp).sMatrix a b =
      (sl2SMatrix (p - 2) a.1.1 b.1.1 : ℂ) * (sl2SMatrix (p - 1) a.1.2 b.1.2 : ℂ) := by
  change (sl2SMatrix (p - 2) a.1.1 b.1.1 : ℂ) * star (sl2SMatrix (p - 1) a.1.2 b.1.2 : ℂ) = _
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma mem_sl2EvenSet_of_even {p : ℕ} (hp : 3 ≤ p) (x : KacIndex p (p + 1))
    (h : Even (x.r + x.s)) :
    (⟨x.r - 1, by have := x.r_lt; omega⟩, ⟨x.s - 1, by have := x.s_lt; omega⟩) ∈
      sl2EvenSet p := by
  rw [mem_sl2EvenSet_iff]
  rcases h with ⟨k, hk⟩; have := x.r_pos; have := x.s_pos
  exact ⟨k - 1, by dsimp; omega⟩

private lemma mem_sl2EvenSet_of_not_even {p : ℕ} (hp : 3 ≤ p) (x : KacIndex p (p + 1))
    (h : ¬ Even (x.r + x.s)) :
    (⟨p - x.r - 1, by have := x.r_pos; have := x.r_lt; omega⟩,
      ⟨p + 1 - x.s - 1, by have := x.s_pos; have := x.s_lt; omega⟩) ∈
        sl2EvenSet p := by
  rw [mem_sl2EvenSet_iff]
  have := x.r_pos; have := x.r_lt; have := x.s_pos; have := x.s_lt
  rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
  exact ⟨p - k - 1, by dsimp; omega⟩

private noncomputable def kacEvenFun {p : ℕ} (hp : 3 ≤ p) (a : KacLabel p (p + 1)) :
    {x : sl2Alcove (p - 2) × sl2Alcove (p - 1) // x ∈ sl2EvenSet p} :=
  Quotient.liftOn a (fun x ↦
    if h : Even (x.r + x.s) then
      ⟨(⟨x.r - 1, by have := x.r_lt; omega⟩, ⟨x.s - 1, by have := x.s_lt; omega⟩),
        mem_sl2EvenSet_of_even hp x h⟩
    else
      ⟨(⟨p - x.r - 1, by have := x.r_pos; have := x.r_lt; omega⟩,
        ⟨p + 1 - x.s - 1, by have := x.s_pos; have := x.s_lt; omega⟩),
        mem_sl2EvenSet_of_not_even hp x h⟩) (by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2]
    · have hpar : Even (x.r + x.s) ↔ ¬ Even (y.r + y.s) := by
        have : x.r + x.s + (y.r + y.s) = 2 * p + 1 := by omega
        rw [Nat.even_iff, Nat.even_iff]; omega
      by_cases hx : Even (x.r + x.s)
      · have hy : ¬ Even (y.r + y.s) := hpar.mp hx
        split_ifs
        ext <;> dsimp <;> omega
      · have hy : Even (y.r + y.s) := not_not.mp ((not_congr hpar).mp hx)
        split_ifs
        ext <;> dsimp <;> omega)

private lemma kacEvenFun_bijective {p : ℕ} (hp : 3 ≤ p) :
    Function.Bijective (kacEvenFun hp) :=
  ⟨by
    intro a b hab
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        dsimp only [kacEvenFun] at hab
        rw [Quotient.liftOn_mk, Quotient.liftOn_mk] at hab
        rw [KacLabel.mk'_eq_mk'_iff]
        have := x.r_pos; have := x.s_pos; have := x.r_lt; have := x.s_lt
        have := y.r_pos; have := y.s_pos; have := y.r_lt; have := y.s_lt
        split_ifs at hab <;>
          simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at hab
        · left; exact ⟨by omega, by omega⟩
        · right; exact ⟨by omega, by omega⟩
        · right; exact ⟨by omega, by omega⟩
        · left; exact ⟨by omega, by omega⟩,
    by
    rintro ⟨⟨j, l⟩, hjl⟩
    rw [mem_sl2EvenSet_iff] at hjl
    refine ⟨KacLabel.mk p (p + 1) (j.1 + 1) (l.1 + 1) (by omega) (by have := j.2; omega)
      (by omega) (by have := l.2; omega), ?_⟩
    rcases hjl with ⟨k, hk⟩
    dsimp only [kacEvenFun]
    rw [KacLabel.mk_def, Quotient.liftOn_mk]
    split_ifs with hev
    · ext <;> simp
    · exfalso; exact hev ⟨k + 1, by dsimp at hk ⊢; omega⟩⟩

private noncomputable def kacEvenEquiv {p : ℕ} (hp : 3 ≤ p) :
    KacLabel p (p + 1) ≃ {x : sl2Alcove (p - 2) × sl2Alcove (p - 1) // x ∈ sl2EvenSet p} :=
  Equiv.ofBijective (kacEvenFun hp) (kacEvenFun_bijective hp)

private lemma kacEvenEquiv_apply {p : ℕ} (hp : 3 ≤ p) (a : KacLabel p (p + 1)) :
    kacEvenEquiv hp a = kacEvenFun hp a := rfl

private noncomputable def transportModularFusionRing {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (M : ModularFusionRing J) :
    ModularFusionRing I where
  unit := e.symm M.unit
  dual i := e.symm (M.dual (e i))
  fusion a b c := M.fusion (e a) (e b) (e c)
  qdim i := M.qdim (e i)
  twist i := M.twist (e i)
  sMatrix := Matrix.of fun i j ↦ M.sMatrix (e i) (e j)
  dual_unit := by simp [M.dual_unit]
  dual_dual i := by simp [M.dual_dual]
  fusion_comm a b c := M.fusion_comm (e a) (e b) (e c)
  fusion_unit_left a b := by
    simp only [Equiv.apply_symm_apply, M.fusion_unit_left, e.injective.eq_iff]
  fusion_dual a b := by
    rw [Equiv.apply_symm_apply, M.fusion_dual]; simp only [e.eq_symm_apply]
  qdim_pos i := M.qdim_pos (e i)
  qdim_unit := by rw [Equiv.apply_symm_apply, M.qdim_unit]
  qdim_dual i := by rw [Equiv.apply_symm_apply, M.qdim_dual]
  twist_unit := by rw [Equiv.apply_symm_apply, M.twist_unit]
  twist_dual i := by rw [Equiv.apply_symm_apply, M.twist_dual]
  norm_twist i := M.norm_twist (e i)
  sMatrix_symm i j := M.sMatrix_symm (e i) (e j)
  sMatrix_unit_left i := by simp [M.sMatrix_unit_left]
  sMatrix_orthog i j := by
    simp only [Matrix.of_apply]
    have hsum := Fintype.sum_equiv e
      (fun k : I ↦ M.sMatrix (e i) (e k) * star (M.sMatrix (e j) (e k)))
      (fun k : J ↦ M.sMatrix (e i) k * star (M.sMatrix (e j) k)) (fun _ ↦ rfl)
    have hdim := Fintype.sum_equiv e (fun m : I ↦ M.qdim (e m) ^ 2) (fun m : J ↦ M.qdim m ^ 2)
      (fun _ ↦ rfl)
    change ∑ k : I, M.sMatrix (e i) (e k) * star (M.sMatrix (e j) (e k)) =
      if i = j then ((∑ m : I, M.qdim (e m) ^ 2 : ℝ) : ℂ) else 0
    rw [hsum, hdim, M.sMatrix_orthog]; simp only [e.injective.eq_iff]
  balancing i j := by
    simp only [Matrix.of_apply]
    have hsum := Fintype.sum_equiv e
      (fun k : I ↦ (M.fusion (e i) (e j) (e k) : ℂ) * M.twist (e k) * (M.qdim (e k) : ℂ))
      (fun k : J ↦ (M.fusion (e i) (e j) k : ℂ) * M.twist k * (M.qdim k : ℂ)) (fun _ ↦ rfl)
    change M.sMatrix (e i) (e j) = (M.twist (e i))⁻¹ * (M.twist (e j))⁻¹ *
      ∑ k : I, (M.fusion (e i) (e j) (e k) : ℂ) * M.twist (e k) * (M.qdim (e k) : ℂ)
    rw [hsum, M.balancing]
  verlinde a b c := by
    simp only [Matrix.of_apply]
    have hdim := Fintype.sum_equiv e (fun m : I ↦ M.qdim (e m) ^ 2) (fun m : J ↦ M.qdim m ^ 2)
      (fun _ ↦ rfl)
    have hsum := Fintype.sum_equiv e
      (fun x : I ↦ M.sMatrix (e a) (e x) * M.sMatrix (e b) (e x) *
        star (M.sMatrix (e c) (e x)) / (M.qdim (e x) : ℂ))
      (fun x : J ↦ M.sMatrix (e a) x * M.sMatrix (e b) x * star (M.sMatrix (e c) x) /
        (M.qdim x : ℂ))
      (fun _ ↦ rfl)
    change (M.fusion (e a) (e b) (e c) : ℂ) =
      ((∑ m : I, M.qdim (e m) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ x : I, M.sMatrix (e a) (e x) * M.sMatrix (e b) (e x) *
          star (M.sMatrix (e c) (e x)) / (M.qdim (e x) : ℂ)
    rw [hdim, hsum, M.verlinde]

/-- The unitary minimal model modular Verlinde fusion ring of `M(p, p + 1)` (`p ≥ 3`) on
`KacLabel p (p + 1)`, constructed as the even-parity sector of
`sl2ModularFusionRing (p - 2) ⊠ (sl2ModularFusionRing (p - 1)).rev`. -/
noncomputable def unitaryMinimalFusionRing (p : ℕ) (hp : 3 ≤ p) :
    ModularFusionRing (KacLabel p (p + 1)) :=
  transportModularFusionRing (kacEvenEquiv hp) (sl2EvenRing p hp)

/-- The tensor unit of `unitaryMinimalFusionRing p hp` is the Kac vacuum `|1, 1|`. -/
@[simp] theorem unitaryMinimalFusionRing_unit (p : ℕ) (hp : 3 ≤ p) :
    (unitaryMinimalFusionRing p hp).unit = KacLabel.vacuum p (p + 1) (by omega) (by omega) := by
  apply (kacEvenEquiv hp).injective
  simp only [unitaryMinimalFusionRing, transportModularFusionRing, Equiv.apply_symm_apply]
  rw [KacLabel.vacuum_def, kacEvenEquiv_apply]
  dsimp only [kacEvenFun]
  rw [KacLabel.mk_def, Quotient.liftOn_mk]
  split_ifs with hev
  · ext <;> rfl
  · exfalso; exact hev ⟨1, rfl⟩

private lemma kacIndex_exists_even_rep {p : ℕ} (x : KacIndex p (p + 1)) :
    ∃ y : KacIndex p (p + 1), (⟦y⟧ : KacLabel p (p + 1)) = ⟦x⟧ ∧ Even (y.r + y.s) := by
  by_cases hx : Even (x.r + x.s)
  · exact ⟨x, rfl, hx⟩
  · refine ⟨x.flip, KacLabel.mk_flip x, ?_⟩
    have := x.r_pos; have := x.r_lt; have := x.s_pos; have := x.s_lt
    rcases Nat.not_even_iff_odd.mp hx with ⟨k, hk⟩
    exact ⟨p - k, by rw [KacIndex.flip_r, KacIndex.flip_s]; omega⟩

private lemma kacEvenEquiv_even {p : ℕ} (hp : 3 ≤ p) (y : KacIndex p (p + 1))
    (hy : Even (y.r + y.s)) :
    (kacEvenEquiv hp ⟦y⟧).1 =
      (⟨y.r - 1, by have := y.r_lt; omega⟩, ⟨y.s - 1, by have := y.s_lt; omega⟩) := by
  rw [kacEvenEquiv_apply]
  dsimp only [kacEvenFun]
  rw [Quotient.liftOn_mk]
  simp only [hy, ↓reduceDIte]

/-- Ribbon twists in `unitaryMinimalFusionRing p hp` agree with `exp(2 π i h_a)`. -/
theorem unitaryMinimalFusionRing_twist_eq_exp {p : ℕ} (hp : 3 ≤ p) (a : KacLabel p (p + 1)) :
    (unitaryMinimalFusionRing p hp).twist a =
      Complex.exp (2 * Real.pi * Complex.I * (conformalWeight a : ℂ)) := by
  induction a using Quotient.ind with
  | _ x =>
    rcases kacIndex_exists_even_rep x with ⟨y, hy_eq, ⟨k, hk⟩⟩
    rw [← hy_eq]
    have hyr := y.r_pos; have hyr' := y.r_lt; have hys := y.s_pos; have hys' := y.s_lt
    change (sl2EvenRing p hp).twist (kacEvenEquiv hp ⟦y⟧) = _
    rw [sl2EvenRing_twist]
    rw [kacEvenEquiv_even hp y ⟨k, hk⟩]
    have hstar : star (sl2Twist (p - 1) ⟨y.s - 1, by omega⟩) =
        Complex.exp (-(Real.pi * Complex.I *
          ((((y.s - 1 : ℕ) : ℂ)) * (((y.s - 1 : ℕ) : ℂ) + 2)) /
            (2 * (((p - 1 : ℕ) : ℂ) + 2)))) := by
      rw [sl2Twist_def, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
        map_natCast, map_add, map_ofNat]
      ring
    rw [sl2Twist_def, hstar, ← Complex.exp_add]
    have hdiff_int : (((((p + 1 : ℕ) : ℤ) * (y.r : ℤ) - (p : ℤ) * (y.s : ℤ)) ^ 2 -
          ((p : ℤ) - ((p + 1 : ℕ) : ℤ)) ^ 2 : ℤ)) -
        (((p : ℤ) + 1) * ((y.r : ℤ) ^ 2 - 1) - (p : ℤ) * ((y.s : ℤ) ^ 2 - 1)) =
        4 * (p : ℤ) * ((p : ℤ) + 1) * ((k : ℤ) - (y.s : ℤ)) ^ 2 := by
      have hy_sum : (y.r : ℤ) + (y.s : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
      have hr_sub : (y.r : ℤ) - (y.s : ℤ) = 2 * ((k : ℤ) - (y.s : ℤ)) := by omega
      calc (((((p + 1 : ℕ) : ℤ) * (y.r : ℤ) - (p : ℤ) * (y.s : ℤ)) ^ 2 -
            ((p : ℤ) - ((p + 1 : ℕ) : ℤ)) ^ 2 : ℤ)) -
          (((p : ℤ) + 1) * ((y.r : ℤ) ^ 2 - 1) - (p : ℤ) * ((y.s : ℤ) ^ 2 - 1))
          = (p : ℤ) * ((p : ℤ) + 1) * ((y.r : ℤ) - (y.s : ℤ)) ^ 2 := by push_cast; ring
        _ = 4 * (p : ℤ) * ((p : ℤ) + 1) * ((k : ℤ) - (y.s : ℤ)) ^ 2 := by rw [hr_sub]; ring
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp10 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
    have hm1 : (((p - 2 : ℕ) : ℂ) + 2) = (p : ℂ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; push_cast; ring
    have hm2 : (((p - 1 : ℕ) : ℂ) + 2) = (p : ℂ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
    have harg_eq : Real.pi * Complex.I *
          ((((y.r - 1 : ℕ) : ℂ)) * (((y.r - 1 : ℕ) : ℂ) + 2)) /
            (2 * (((p - 2 : ℕ) : ℂ) + 2)) +
        -(Real.pi * Complex.I *
          ((((y.s - 1 : ℕ) : ℂ)) * (((y.s - 1 : ℕ) : ℂ) + 2)) /
            (2 * (((p - 1 : ℕ) : ℂ) + 2))) =
        2 * Real.pi * Complex.I * (conformalWeight (⟦y⟧ : KacLabel p (p + 1)) : ℂ) +
          ((-(((k : ℤ) - (y.s : ℤ)) ^ 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      change Real.pi * Complex.I * _ / _ + - _ =
        2 * Real.pi * Complex.I * (conformalWeightRaw p (p + 1) y.r y.s : ℂ) + _
      rw [conformalWeightRaw_def, hm1, hm2, Nat.cast_sub hyr, Nat.cast_sub hys]
      have hdiffC :
          (((((p + 1 : ℕ) : ℂ) * (y.r : ℂ) - (p : ℂ) * (y.s : ℂ)) ^ 2 -
              ((p : ℂ) - ((p + 1 : ℕ) : ℂ)) ^ 2)) -
            (((p : ℂ) + 1) * ((y.r : ℂ) ^ 2 - 1) - (p : ℂ) * ((y.s : ℂ) ^ 2 - 1)) =
          4 * (p : ℂ) * ((p : ℂ) + 1) * ((k : ℂ) - (y.s : ℂ)) ^ 2 := by
        exact_mod_cast hdiff_int
      have hden0 : 2 * (p : ℂ) * ((p : ℂ) + 1) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero hp0) hp10
      apply mul_right_cancel₀ hden0
      push_cast
      have hL :
          (Real.pi * Complex.I * (((y.r : ℂ) - 1) * ((y.r : ℂ) - 1 + 2)) / (2 * (p : ℂ)) +
            -(Real.pi * Complex.I * (((y.s : ℂ) - 1) * ((y.s : ℂ) - 1 + 2)) /
              (2 * ((p : ℂ) + 1)))) * (2 * (p : ℂ) * ((p : ℂ) + 1)) =
            Real.pi * Complex.I *
              (((p : ℂ) + 1) * ((y.r : ℂ) ^ 2 - 1) - (p : ℂ) * ((y.s : ℂ) ^ 2 - 1)) := by
        field_simp [hp0, hp10]; ring
      have hR :
          (2 * Real.pi * Complex.I *
              (((((p : ℂ) + 1) * (y.r : ℂ) - (p : ℂ) * (y.s : ℂ)) ^ 2 -
                ((p : ℂ) - ((p : ℂ) + 1)) ^ 2) / (4 * (p : ℂ) * ((p : ℂ) + 1))) +
            -((k : ℂ) - (y.s : ℂ)) ^ 2 * (2 * Real.pi * Complex.I)) *
              (2 * (p : ℂ) * ((p : ℂ) + 1)) =
            Real.pi * Complex.I *
              (((((p : ℂ) + 1) * (y.r : ℂ) - (p : ℂ) * (y.s : ℂ)) ^ 2 -
                ((p : ℂ) - ((p : ℂ) + 1)) ^ 2) -
                4 * (p : ℂ) * ((p : ℂ) + 1) * ((k : ℂ) - (y.s : ℂ)) ^ 2) := by
        field_simp [hp0, hp10]; ring
      push_cast at hdiffC
      rw [hL, hR, ← hdiffC]
      ring
    rw [harg_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The `S`-matrix of `unitaryMinimalFusionRing p hp` agrees with the normalized BPZ `S`-matrix
`sMatrix a b / sMatrix |1, 1| |1, 1|`. -/
theorem unitaryMinimalFusionRing_sMatrix_eq {p : ℕ} (hp : 3 ≤ p)
    (a b : KacLabel p (p + 1)) :
    (unitaryMinimalFusionRing p hp).sMatrix a b =
      ((sMatrix a b / sMatrix (KacLabel.vacuum p (p + 1) (by omega) (by omega))
        (KacLabel.vacuum p (p + 1) (by omega) (by omega)) : ℝ) : ℂ) := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      rcases kacIndex_exists_even_rep x with ⟨x', hx', hx_ev⟩
      rcases kacIndex_exists_even_rep y with ⟨y', hy', hy_ev⟩
      rw [← hx', ← hy']
      change (sl2EvenRing p hp).sMatrix (kacEvenEquiv hp ⟦x'⟧) (kacEvenEquiv hp ⟦y'⟧) = _
      rw [sl2EvenRing_sMatrix, ← Complex.ofReal_mul,
        kacEvenEquiv_even hp x' hx_ev, kacEvenEquiv_even hp y' hy_ev]
      apply congrArg Complex.ofReal
      change sl2SMatrix (p - 2) ⟨x'.r - 1, _⟩ ⟨y'.r - 1, _⟩ *
          sl2SMatrix (p - 1) ⟨x'.s - 1, _⟩ ⟨y'.s - 1, _⟩ =
        sMatrixRaw p (p + 1) x'.r x'.s y'.r y'.s / sMatrixRaw p (p + 1) 1 1 1 1
      have sl2_sin (k : ℕ) (i j : sl2Alcove k) :
          sl2SMatrix k i j =
            Real.sin (Real.pi * ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) / ((k : ℝ) + 2)) /
              Real.sin (Real.pi / ((k : ℝ) + 2)) := by
        rw [sl2SMatrix_def, sl2SMatrixKP_def, sl2SMatrixKP_def]
        have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
        exact mul_div_mul_left _ _ hsq
      rw [sl2_sin, sl2_sin]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp10 : ((p : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
      have hm1 : ((p - 2 : ℕ) : ℝ) + 2 = (p : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ p)]; push_cast; ring
      have hm2 : ((p - 1 : ℕ) : ℝ) + 2 = (p : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
      have hxr : ((x'.r - 1 : ℕ) : ℝ) + 1 = (x'.r : ℝ) := by
        rw [Nat.cast_sub x'.r_pos]; push_cast; ring
      have hyr : ((y'.r - 1 : ℕ) : ℝ) + 1 = (y'.r : ℝ) := by
        rw [Nat.cast_sub y'.r_pos]; push_cast; ring
      have hxs : ((x'.s - 1 : ℕ) : ℝ) + 1 = (x'.s : ℝ) := by
        rw [Nat.cast_sub x'.s_pos]; push_cast; ring
      have hys : ((y'.s - 1 : ℕ) : ℝ) + 1 = (y'.s : ℝ) := by
        rw [Nat.cast_sub y'.s_pos]; push_cast; ring
      dsimp only []
      rw [hm1, hm2, hxr, hyr, hxs, hys]
      have hsin_succ (a b : ℕ) :
          Real.sin (Real.pi * ((p + 1 : ℕ) : ℝ) * (a : ℝ) * (b : ℝ) / (p : ℝ)) =
            (-1 : ℝ) ^ (a * b) * Real.sin (Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ)) := by
        have harg : Real.pi * ((p + 1 : ℕ) : ℝ) * (a : ℝ) * (b : ℝ) / (p : ℝ) =
            Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ) + ((a * b : ℕ) : ℝ) * Real.pi := by
          push_cast; field_simp [hp0]; ring
        rw [harg, Real.sin_add_nat_mul_pi]
      have hsin_pred (a b : ℕ) :
          Real.sin (Real.pi * (p : ℝ) * (a : ℝ) * (b : ℝ) / ((p + 1 : ℕ) : ℝ)) =
            -(-1 : ℝ) ^ (a * b) * Real.sin (Real.pi * (a : ℝ) * (b : ℝ) / ((p : ℝ) + 1)) := by
        have harg : Real.pi * (p : ℝ) * (a : ℝ) * (b : ℝ) / ((p + 1 : ℕ) : ℝ) =
            ((a * b : ℕ) : ℝ) * Real.pi -
              Real.pi * (a : ℝ) * (b : ℝ) / ((p : ℝ) + 1) := by
          push_cast; field_simp [hp10]; ring
        rw [harg, sin_nat_mul_pi_sub]
      rw [sMatrixRaw_def, sMatrixRaw_def, hsin_succ x'.r y'.r, hsin_pred x'.s y'.s,
        hsin_succ 1 1, hsin_pred 1 1]
      have hsq_ne : Real.sqrt (8 / ((p : ℝ) * ((p + 1 : ℕ) : ℝ))) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hpow_even : (-1 : ℝ) ^ (x'.r * y'.s + y'.r * x'.s) *
          (-1 : ℝ) ^ (x'.r * y'.r) * (-1 : ℝ) ^ (x'.s * y'.s) = 1 := by
        rw [← pow_add, ← pow_add]
        rcases hx_ev with ⟨ux, hux⟩
        rcases hy_ev with ⟨uy, huy⟩
        have hexp_even : Even (x'.r * y'.s + y'.r * x'.s + x'.r * y'.r + x'.s * y'.s) := by
          have hfac : x'.r * y'.s + y'.r * x'.s + x'.r * y'.r + x'.s * y'.s =
              (x'.r + x'.s) * (y'.r + y'.s) := by ring
          rw [hfac, hux, huy]
          exact ⟨2 * ux * uy, by ring⟩
        rcases hexp_even with ⟨u, hu⟩
        rw [hu]; norm_num
      have hs1_ne : Real.sin (Real.pi / (p : ℝ)) ≠ 0 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        refine (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hp_pos) ?_).ne'
        rw [div_lt_iff₀ hp_pos]; nlinarith [Real.pi_pos, show (3 : ℝ) ≤ p by exact_mod_cast hp]
      have hs2_ne : Real.sin (Real.pi / ((p : ℝ) + 1)) ≠ 0 := by
        have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
        refine (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hp1_pos) ?_).ne'
        rw [div_lt_iff₀ hp1_pos]; nlinarith [Real.pi_pos, show (3 : ℝ) ≤ p by exact_mod_cast hp]
      simp only [Nat.cast_one, mul_one, pow_one, show (-1 : ℝ) ^ 2 = 1 by norm_num]
      calc Real.sin (Real.pi * (x'.r : ℝ) * (y'.r : ℝ) / (p : ℝ)) / Real.sin (Real.pi / (p : ℝ)) *
            (Real.sin (Real.pi * (x'.s : ℝ) * (y'.s : ℝ) / ((p : ℝ) + 1)) /
              Real.sin (Real.pi / ((p : ℝ) + 1)))
          = (-Real.sqrt (8 / ((p : ℝ) * ((p + 1 : ℕ) : ℝ))) *
              ((-1 : ℝ) ^ (x'.r * y'.s + y'.r * x'.s) *
                (-1 : ℝ) ^ (x'.r * y'.r) * (-1 : ℝ) ^ (x'.s * y'.s)) *
              Real.sin (Real.pi * (x'.r : ℝ) * (y'.r : ℝ) / (p : ℝ)) *
              (-Real.sin (Real.pi * (x'.s : ℝ) * (y'.s : ℝ) / ((p : ℝ) + 1)))) /
            (-Real.sqrt (8 / ((p : ℝ) * ((p + 1 : ℕ) : ℝ))) * 1 *
              (-1 * Real.sin (Real.pi / (p : ℝ))) *
              (- -1 * Real.sin (Real.pi / ((p : ℝ) + 1)))) := by
            rw [hpow_even]; field_simp [hsq_ne, hs1_ne, hs2_ne]
        _ = _ := by ring

private lemma sMatrixRaw_one_two_mul_one_s {p s r₀ s₀ : ℕ} (hp : 3 ≤ p)
    (hs₁ : 1 ≤ s) (hs₂ : s < p + 1) :
    sMatrixRaw p (p + 1) 1 2 r₀ s₀ * sMatrixRaw p (p + 1) 1 s r₀ s₀ =
      sMatrixRaw p (p + 1) 1 1 r₀ s₀ *
        ((if _hlt : 2 ≤ s then sMatrixRaw p (p + 1) 1 (s - 1) r₀ s₀ else 0) +
          if _hs' : s + 1 < p + 1 then sMatrixRaw p (p + 1) 1 (s + 1) r₀ s₀ else 0) := by
  have hp10 : ((p : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
  set α := Real.pi * ((p + 1 : ℕ) : ℝ) * (r₀ : ℝ) / (p : ℝ)
  set θ := Real.pi * (p : ℝ) * (s₀ : ℝ) / ((p + 1 : ℕ) : ℝ)
  have hsin_prod :
      Real.sin (2 * θ) * Real.sin ((s : ℝ) * θ) =
        Real.sin θ * (Real.sin (((s : ℝ) - 1) * θ) + Real.sin (((s : ℝ) + 1) * θ)) := by
    rw [Real.sin_two_mul,
      show ((s : ℝ) - 1) * θ = (s : ℝ) * θ - θ by ring,
      show ((s : ℝ) + 1) * θ = (s : ℝ) * θ + θ by ring,
      Real.sin_sub, Real.sin_add]
    ring
  have hvanish1 : ¬ (2 ≤ s) → Real.sin (((s : ℝ) - 1) * θ) = 0 := fun h ↦ by
    have hs_eq : s = 1 := by omega
    rw [hs_eq]; simp
  have hvanish2 : ¬ (s + 1 < p + 1) → Real.sin (((s : ℝ) + 1) * θ) = 0 := fun h ↦ by
    have hs_eq : s = p := by omega
    rw [hs_eq]
    have harg : (((p : ℝ) + 1) * θ) = ((p * s₀ : ℕ) : ℝ) * Real.pi := by
      dsimp [θ]; push_cast; field_simp [hp10]
    rw [harg, Real.sin_nat_mul_pi]
  have hsin_cases :
      Real.sin (2 * θ) * Real.sin ((s : ℝ) * θ) =
        Real.sin θ *
          ((if 2 ≤ s then Real.sin (((s - 1 : ℕ) : ℝ) * θ) else 0) +
            (if s + 1 < p + 1 then Real.sin (((s + 1 : ℕ) : ℝ) * θ) else 0)) := by
    rw [hsin_prod]; congr 1
    by_cases hlt : 2 ≤ s <;> by_cases hs' : s + 1 < p + 1
    · split_ifs; rw [Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; rfl
    · split_ifs; rw [hvanish2 hs', add_zero, Nat.cast_sub (by omega : 1 ≤ s)]; push_cast
      rw [add_zero]
    · split_ifs; rw [hvanish1 hlt, zero_add]; push_cast; rw [zero_add]
    · omega
  have hterm (m : ℕ) :
      sMatrixRaw p (p + 1) 1 m r₀ s₀ =
        -Real.sqrt (8 / ((p : ℝ) * ((p + 1 : ℕ) : ℝ))) * (-1 : ℝ) ^ (s₀ + r₀ * m) *
          Real.sin α * Real.sin ((m : ℝ) * θ) := by
    rw [sMatrixRaw_def]
    have h1 : 1 * s₀ + r₀ * m = s₀ + r₀ * m := by ring
    have h2 : Real.pi * ((p + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (r₀ : ℝ) / (p : ℝ) = α := by
      dsimp [α]; simp only [Nat.cast_one]; ring
    have h3 : Real.pi * (p : ℝ) * (m : ℝ) * (s₀ : ℝ) / ((p + 1 : ℕ) : ℝ) = (m : ℝ) * θ := by
      dsimp [θ]; ring
    rw [h1, h2, h3]
  have he1 (hlt : 2 ≤ s) :
      (-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) =
        (-1 : ℝ) ^ (s₀ + r₀ * 1) * (-1 : ℝ) ^ (s₀ + r₀ * (s - 1)) := by
    have hs_eq : s = (s - 1) + 1 := by omega
    have hexp : s₀ + r₀ * 2 + (s₀ + r₀ * s) =
        (s₀ + r₀ * 1 + (s₀ + r₀ * (s - 1))) + 2 * r₀ := by
      conv_lhs => rw [hs_eq]
      ring
    rw [← pow_add, ← pow_add, hexp]
    exact neg_one_pow_add_two_mul _ _
  have he2 :
      (-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) =
        (-1 : ℝ) ^ (s₀ + r₀ * 1) * (-1 : ℝ) ^ (s₀ + r₀ * (s + 1)) := by
    rw [← pow_add, ← pow_add, show s₀ + r₀ * 2 + (s₀ + r₀ * s) =
      s₀ + r₀ * 1 + (s₀ + r₀ * (s + 1)) by ring]
  rw [hterm 2, hterm s, hterm 1]
  by_cases hlt : 2 ≤ s <;> by_cases hs' : s + 1 < p + 1
  · split_ifs at hsin_cases ⊢
    rw [hterm (s - 1), hterm (s + 1)]
    have hsplit : (-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) *
        (Real.sin (2 * θ) * Real.sin ((s : ℝ) * θ)) =
        Real.sin θ *
          ((-1 : ℝ) ^ (s₀ + r₀ * 1) * (-1 : ℝ) ^ (s₀ + r₀ * (s - 1)) *
            Real.sin (((s - 1 : ℕ) : ℝ) * θ) +
          (-1 : ℝ) ^ (s₀ + r₀ * 1) * (-1 : ℝ) ^ (s₀ + r₀ * (s + 1)) *
            Real.sin (((s + 1 : ℕ) : ℝ) * θ)) := by
      calc _ = (-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) *
            (Real.sin θ * (Real.sin (((s - 1 : ℕ) : ℝ) * θ) +
              Real.sin (((s + 1 : ℕ) : ℝ) * θ))) := by rw [hsin_cases]
        _ = Real.sin θ *
            ((-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) *
              Real.sin (((s - 1 : ℕ) : ℝ) * θ) +
            (-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) *
              Real.sin (((s + 1 : ℕ) : ℝ) * θ)) := by ring
        _ = _ := by
          congr 2
          · exact congrArg (· * Real.sin (((s - 1 : ℕ) : ℝ) * θ)) (he1 hlt)
          · exact congrArg (· * Real.sin (((s + 1 : ℕ) : ℝ) * θ)) he2
    calc _ = (-Real.sqrt (8 / ((p : ℝ) * ((p + 1 : ℕ) : ℝ)))) ^ 2 * Real.sin α ^ 2 *
          ((-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) *
            (Real.sin (2 * θ) * Real.sin ((s : ℝ) * θ))) := by
              simp only [Nat.cast_ofNat]; ring
      _ = _ := by rw [hsplit]; simp only [Nat.cast_one]; ring_nf
  · split_ifs at hsin_cases ⊢
    rw [add_zero] at hsin_cases
    rw [hterm (s - 1), add_zero]
    calc _ = (-Real.sqrt (8 / ((p : ℝ) * ((p + 1 : ℕ) : ℝ)))) ^ 2 * Real.sin α ^ 2 *
          ((-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) *
            (Real.sin (2 * θ) * Real.sin ((s : ℝ) * θ))) := by
              simp only [Nat.cast_ofNat]; ring
      _ = _ := by rw [hsin_cases, he1 hlt]; simp only [Nat.cast_one]; ring_nf
  · split_ifs at hsin_cases ⊢
    rw [zero_add] at hsin_cases
    rw [hterm (s + 1), zero_add]
    calc _ = (-Real.sqrt (8 / ((p : ℝ) * ((p + 1 : ℕ) : ℝ)))) ^ 2 * Real.sin α ^ 2 *
          ((-1 : ℝ) ^ (s₀ + r₀ * 2) * (-1 : ℝ) ^ (s₀ + r₀ * s) *
            (Real.sin (2 * θ) * Real.sin ((s : ℝ) * θ))) := by
              simp only [Nat.cast_ofNat]; ring
      _ = _ := by rw [hsin_cases, he2]; simp only [Nat.cast_one]; ring_nf
  · omega

/-- Fusion rule of the fundamental generator `|1, 2|` with `|1, s|` in `unitaryMinimalFusionRing`
for `p ≥ 3`. -/
theorem unitaryMinimalFusionRing_fusion_one_two_one {p : ℕ} (hp : 3 ≤ p) (s : ℕ)
    (hs₁ : 1 ≤ s) (hs₂ : s < p + 1) (c : KacLabel p (p + 1)) :
    (unitaryMinimalFusionRing p hp).fusion
        (KacLabel.mk p (p + 1) 1 2 le_rfl (by omega) (by omega) (by omega))
        (KacLabel.mk p (p + 1) 1 s le_rfl (by omega) hs₁ hs₂) c =
      (if hlt : 2 ≤ s then
          if c = KacLabel.mk p (p + 1) 1 (s - 1) le_rfl (by omega) (by omega) (by omega)
          then 1 else 0 else 0) +
        (if hs' : s + 1 < p + 1 then
          if c = KacLabel.mk p (p + 1) 1 (s + 1) le_rfl (by omega) (by omega) hs'
          then 1 else 0 else 0) := by
  let M := unitaryMinimalFusionRing p hp
  have hchar (x : KacLabel p (p + 1)) :
      M.sMatrix (KacLabel.mk p (p + 1) 1 2 le_rfl (by omega) (by omega) (by omega)) x *
          M.sMatrix (KacLabel.mk p (p + 1) 1 s le_rfl (by omega) hs₁ hs₂) x =
        (M.qdim x : ℂ) *
          (((if hlt : 2 ≤ s then
              M.sMatrix (KacLabel.mk p (p + 1) 1 (s - 1) le_rfl (by omega) (by omega) (by omega)) x
              else 0) +
            (if hs' : s + 1 < p + 1 then
              M.sMatrix (KacLabel.mk p (p + 1) 1 (s + 1) le_rfl (by omega) (by omega) hs') x
              else 0))) := by
    induction x using Quotient.ind with
    | _ z =>
      have hz := z.r_pos; have hz' := z.r_lt
      have hsz := z.s_pos; have hsz' := z.s_lt
      have hS (u v : ℕ) (hu₁ : 1 ≤ u) (hu₂ : u < p) (hv₁ : 1 ≤ v) (hv₂ : v < p + 1) :
          M.sMatrix (KacLabel.mk p (p + 1) u v hu₁ hu₂ hv₁ hv₂) ⟦z⟧ =
            ((sMatrixRaw p (p + 1) u v z.r z.s / sMatrixRaw p (p + 1) 1 1 1 1 : ℝ) : ℂ) := by
        dsimp only [M]
        rw [unitaryMinimalFusionRing_sMatrix_eq hp, KacLabel.vacuum_def, sMatrix_mk]
        rfl
      have hQ : (M.qdim ⟦z⟧ : ℂ) =
          ((sMatrixRaw p (p + 1) 1 1 z.r z.s / sMatrixRaw p (p + 1) 1 1 1 1 : ℝ) : ℂ) := by
        rw [← M.sMatrix_unit_left, unitaryMinimalFusionRing_unit, KacLabel.vacuum_def]
        exact hS 1 1 le_rfl (by omega) le_rfl (by omega)
      rw [hS 1 2, hS 1 s, hQ]
      have htrig := sMatrixRaw_one_two_mul_one_s (r₀ := z.r) (s₀ := z.s) hp hs₁ hs₂
      have hdiv :
          (sMatrixRaw p (p + 1) 1 2 z.r z.s / sMatrixRaw p (p + 1) 1 1 1 1) *
              (sMatrixRaw p (p + 1) 1 s z.r z.s / sMatrixRaw p (p + 1) 1 1 1 1) =
            (sMatrixRaw p (p + 1) 1 1 z.r z.s / sMatrixRaw p (p + 1) 1 1 1 1) *
              ((if hlt : 2 ≤ s then
                  sMatrixRaw p (p + 1) 1 (s - 1) z.r z.s / sMatrixRaw p (p + 1) 1 1 1 1 else 0) +
                if hs' : s + 1 < p + 1 then
                  sMatrixRaw p (p + 1) 1 (s + 1) z.r z.s / sMatrixRaw p (p + 1) 1 1 1 1
                else 0) := by
        calc _ = (sMatrixRaw p (p + 1) 1 2 z.r z.s * sMatrixRaw p (p + 1) 1 s z.r z.s) /
              sMatrixRaw p (p + 1) 1 1 1 1 ^ 2 := by ring
          _ = (sMatrixRaw p (p + 1) 1 1 z.r z.s *
                ((if hlt : 2 ≤ s then sMatrixRaw p (p + 1) 1 (s - 1) z.r z.s else 0) +
                  if hs' : s + 1 < p + 1 then sMatrixRaw p (p + 1) 1 (s + 1) z.r z.s else 0)) /
                sMatrixRaw p (p + 1) 1 1 1 1 ^ 2 := by rw [htrig]
          _ = _ := by split_ifs <;> ring
      by_cases hlt : 2 ≤ s <;> by_cases hs' : s + 1 < p + 1
      · split_ifs at hdiv ⊢
        rw [hS 1 (s - 1), hS 1 (s + 1)]
        exact_mod_cast hdiv
      · split_ifs at hdiv ⊢
        rw [add_zero] at hdiv
        rw [hS 1 (s - 1), add_zero]
        exact_mod_cast hdiv
      · split_ifs at hdiv ⊢
        rw [zero_add] at hdiv
        rw [hS 1 (s + 1), zero_add]
        exact_mod_cast hdiv
      · omega
  apply Nat.cast_injective (R := ℂ)
  push_cast
  rw [M.verlinde]
  have hD : (∑ m : KacLabel p (p + 1), M.qdim m ^ 2 : ℝ) = M.globalDim := by rw [M.globalDim_def]
  have hD0 : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  rw [hD]
  have hsum :
      ∑ x : KacLabel p (p + 1),
          M.sMatrix (KacLabel.mk p (p + 1) 1 2 le_rfl (by omega) (by omega) (by omega)) x *
            M.sMatrix (KacLabel.mk p (p + 1) 1 s le_rfl (by omega) hs₁ hs₂) x *
            star (M.sMatrix c x) / (M.qdim x : ℂ) =
        (((if hlt : 2 ≤ s then
            if c = KacLabel.mk p (p + 1) 1 (s - 1) le_rfl (by omega) (by omega) (by omega)
            then (1 : ℂ) else 0 else 0) +
          (if hs' : s + 1 < p + 1 then
            if c = KacLabel.mk p (p + 1) 1 (s + 1) le_rfl (by omega) (by omega) hs'
            then (1 : ℂ) else 0 else 0)) * (M.globalDim : ℂ)) := by
    have hterm (x : KacLabel p (p + 1)) :
        M.sMatrix (KacLabel.mk p (p + 1) 1 2 le_rfl (by omega) (by omega) (by omega)) x *
            M.sMatrix (KacLabel.mk p (p + 1) 1 s le_rfl (by omega) hs₁ hs₂) x *
            star (M.sMatrix c x) / (M.qdim x : ℂ) =
          ((if hlt : 2 ≤ s then
              M.sMatrix (KacLabel.mk p (p + 1) 1 (s - 1) le_rfl (by omega) (by omega) (by omega)) x
              else 0) +
            (if hs' : s + 1 < p + 1 then
              M.sMatrix (KacLabel.mk p (p + 1) 1 (s + 1) le_rfl (by omega) (by omega) hs') x
              else 0)) * star (M.sMatrix c x) := by
      have hqx : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
      rw [hchar x]
      field_simp [hqx]
    simp_rw [hterm, add_mul, Finset.sum_add_distrib]
    have horth (u : KacLabel p (p + 1)) :
        ∑ x : KacLabel p (p + 1), M.sMatrix u x * star (M.sMatrix c x) =
          if c = u then (M.globalDim : ℂ) else 0 := by
      rw [M.sMatrix_orthog u c, M.globalDim_def]
      simp only [eq_comm]
    congr 1
    · by_cases hlt : 2 ≤ s
      · simp only [hlt, ↓reduceDIte, horth]; split_ifs <;> simp
      · simp [hlt]
    · by_cases hs' : s + 1 < p + 1
      · simp only [hs', ↓reduceDIte, horth]; split_ifs <;> simp
      · simp [hs']
  rw [hsum, ← mul_assoc, mul_comm (M.globalDim : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hD0, mul_one]
  by_cases hlt : 2 ≤ s <;> by_cases hs' : s + 1 < p + 1 <;>
    simp [hlt, hs']

private def toIsingFib (a : KacLabel 4 5) : KacLabel 3 4 × Bool :=
  Quotient.lift (fun x : KacIndex 4 5 ↦
    let r := if Even (x.r + x.s) then x.r else 4 - x.r
    let s := if Even (x.r + x.s) then x.s else 5 - x.s
    ((if r = 2 then KacLabel.mk 3 4 2 2 (by omega) (by omega) (by omega) (by omega)
      else if r = 1 then KacLabel.mk 3 4 1 1 le_rfl (by omega) le_rfl (by omega)
      else KacLabel.mk 3 4 1 3 le_rfl (by omega) (by omega) (by omega)),
     decide (s = 2 ∨ s = 3))) (by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2]
    · have hpar : Even (x.r + x.s) ↔ ¬ Even (y.r + y.s) := by
        have : x.r + x.s + (y.r + y.s) = 9 := by omega
        rw [Nat.even_iff, Nat.even_iff]; omega
      by_cases hx : Even (x.r + x.s)
      · have hy : ¬ Even (y.r + y.s) := hpar.mp hx
        have hr : x.r = 4 - y.r := by omega
        have hs : x.s = 5 - y.s := by omega
        have hx' : Even (4 - y.r + (5 - y.s)) := by rw [← hr, ← hs]; exact hx
        simp [hx', hy, hr, hs]
      · have hy : Even (y.r + y.s) := not_not.mp ((not_congr hpar).mp hx)
        have hr : 4 - x.r = y.r := by omega
        have hs : 5 - x.s = y.s := by omega
        simp [hx, hy, hr, hs]) a

private lemma toIsingFib_mk (r s : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r < 4)
    (hs₁ : 1 ≤ s) (hs₂ : s < 5) :
    toIsingFib (KacLabel.mk 4 5 r s hr₁ hr₂ hs₁ hs₂) =
      (let r' := if Even (r + s) then r else 4 - r
       let s' := if Even (r + s) then s else 5 - s
       ((if r' = 2 then KacLabel.mk 3 4 2 2 (by omega) (by omega) (by omega) (by omega)
         else if r' = 1 then KacLabel.mk 3 4 1 1 le_rfl (by omega) le_rfl (by omega)
         else KacLabel.mk 3 4 1 3 le_rfl (by omega) (by omega) (by omega)),
        decide (s' = 2 ∨ s' = 3))) := rfl

private def ofIsingFib (p : KacLabel 3 4 × Bool) : KacLabel 4 5 :=
  Quotient.lift (fun x : KacIndex 3 4 ↦
    let r3 := if Even (x.r + x.s) then x.r else 3 - x.r
    let s3 := if Even (x.r + x.s) then x.s else 4 - x.s
    if r3 = 2 then
      if p.2 then KacLabel.mk 4 5 2 2 (by omega) (by omega) (by omega) (by omega)
      else KacLabel.mk 4 5 2 4 (by omega) (by omega) (by omega) (by omega)
    else if s3 = 1 then
      if p.2 then KacLabel.mk 4 5 1 3 le_rfl (by omega) (by omega) (by omega)
      else KacLabel.mk 4 5 1 1 le_rfl (by omega) le_rfl (by omega)
    else
      if p.2 then KacLabel.mk 4 5 3 3 (by omega) (by omega) (by omega) (by omega)
      else KacLabel.mk 4 5 3 1 (by omega) (by omega) le_rfl (by omega)) (by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2]
    · have hpar : Even (x.r + x.s) ↔ ¬ Even (y.r + y.s) := by
        have : x.r + x.s + (y.r + y.s) = 7 := by omega
        rw [Nat.even_iff, Nat.even_iff]; omega
      by_cases hx : Even (x.r + x.s)
      · have hy : ¬ Even (y.r + y.s) := hpar.mp hx
        have hr : x.r = 3 - y.r := by omega
        have hs : x.s = 4 - y.s := by omega
        have hx' : Even (3 - y.r + (4 - y.s)) := by rw [← hr, ← hs]; exact hx
        simp [hx', hy, hr, hs]
      · have hy : Even (y.r + y.s) := not_not.mp ((not_congr hpar).mp hx)
        have hr : 3 - x.r = y.r := by omega
        have hs : 4 - x.s = y.s := by omega
        simp [hx, hy, hr, hs]) p.1

private lemma ofIsingFib_mk (r s : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r < 3)
    (hs₁ : 1 ≤ s) (hs₂ : s < 4) (b : Bool) :
    ofIsingFib (KacLabel.mk 3 4 r s hr₁ hr₂ hs₁ hs₂, b) =
      (let r3 := if Even (r + s) then r else 3 - r
       let s3 := if Even (r + s) then s else 4 - s
       if r3 = 2 then
         if b then KacLabel.mk 4 5 2 2 (by omega) (by omega) (by omega) (by omega)
         else KacLabel.mk 4 5 2 4 (by omega) (by omega) (by omega) (by omega)
       else if s3 = 1 then
         if b then KacLabel.mk 4 5 1 3 le_rfl (by omega) (by omega) (by omega)
         else KacLabel.mk 4 5 1 1 le_rfl (by omega) le_rfl (by omega)
       else
         if b then KacLabel.mk 4 5 3 3 (by omega) (by omega) (by omega) (by omega)
         else KacLabel.mk 4 5 3 1 (by omega) (by omega) le_rfl (by omega)) := rfl

private lemma kac45_cases (a : KacLabel 4 5) :
    a = KacLabel.mk 4 5 1 1 le_rfl (by omega) le_rfl (by omega) ∨
    a = KacLabel.mk 4 5 1 3 le_rfl (by omega) (by omega) (by omega) ∨
    a = KacLabel.mk 4 5 2 2 (by omega) (by omega) (by omega) (by omega) ∨
    a = KacLabel.mk 4 5 2 4 (by omega) (by omega) (by omega) (by omega) ∨
    a = KacLabel.mk 4 5 3 1 (by omega) (by omega) le_rfl (by omega) ∨
    a = KacLabel.mk 4 5 3 3 (by omega) (by omega) (by omega) (by omega) := by
  induction a using Quotient.ind with
  | _ u =>
    rcases u with ⟨r, s, hr₁, hr₂, hs₁, hs₂⟩
    interval_cases r <;> interval_cases s <;>
      simp only [KacLabel.mk'_eq_mk_iff] <;> decide

private lemma kac34_cases (a : KacLabel 3 4) :
    a = KacLabel.mk 3 4 1 1 le_rfl (by omega) le_rfl (by omega) ∨
    a = KacLabel.mk 3 4 1 3 le_rfl (by omega) (by omega) (by omega) ∨
    a = KacLabel.mk 3 4 2 2 (by omega) (by omega) (by omega) (by omega) := by
  induction a using Quotient.ind with
  | _ u =>
    rcases u with ⟨r, s, hr₁, hr₂, hs₁, hs₂⟩
    interval_cases r <;> interval_cases s <;>
      simp only [KacLabel.mk'_eq_mk_iff] <;> decide

/-- Explicit label bijection `KacLabel 4 5 ≃ KacLabel 3 4 × Bool` identifying the tricritical
Ising Kac labels with `Ising × Fib`. -/
def fourEquivIsingProdFib : KacLabel 4 5 ≃ KacLabel 3 4 × Bool where
  toFun := toIsingFib
  invFun := ofIsingFib
  left_inv a := by
    rcases kac45_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [toIsingFib_mk]
        simp only [Nat.even_iff]
        norm_num
        rw [ofIsingFib_mk]
        simp only [Nat.even_iff]
        norm_num
  right_inv p := by
    rcases p with ⟨a, b⟩
    rcases kac34_cases a with rfl | rfl | rfl <;> cases b <;>
      · rw [ofIsingFib_mk]
        simp only [Nat.even_iff]
        norm_num
        rw [toIsingFib_mk]
        simp only [Nat.even_iff]
        norm_num

@[simp] lemma fourEquivIsingProdFib_11 :
    fourEquivIsingProdFib (KacLabel.mk 4 5 1 1 le_rfl (by omega) le_rfl (by omega)) =
      (KacLabel.mk 3 4 1 1 le_rfl (by omega) le_rfl (by omega), false) := by
  dsimp only [fourEquivIsingProdFib, Equiv.coe_fn_mk]
  rw [toIsingFib_mk]; simp only [Nat.even_iff]; norm_num

@[simp] lemma fourEquivIsingProdFib_13 :
    fourEquivIsingProdFib (KacLabel.mk 4 5 1 3 le_rfl (by omega) (by omega) (by omega)) =
      (KacLabel.mk 3 4 1 1 le_rfl (by omega) le_rfl (by omega), true) := by
  dsimp only [fourEquivIsingProdFib, Equiv.coe_fn_mk]
  rw [toIsingFib_mk]; simp only [Nat.even_iff]; norm_num

@[simp] lemma fourEquivIsingProdFib_22 :
    fourEquivIsingProdFib (KacLabel.mk 4 5 2 2 (by omega) (by omega) (by omega) (by omega)) =
      (KacLabel.mk 3 4 2 2 (by omega) (by omega) (by omega) (by omega), true) := by
  dsimp only [fourEquivIsingProdFib, Equiv.coe_fn_mk]
  rw [toIsingFib_mk]; simp only [Nat.even_iff]; norm_num

@[simp] lemma fourEquivIsingProdFib_24 :
    fourEquivIsingProdFib (KacLabel.mk 4 5 2 4 (by omega) (by omega) (by omega) (by omega)) =
      (KacLabel.mk 3 4 2 2 (by omega) (by omega) (by omega) (by omega), false) := by
  dsimp only [fourEquivIsingProdFib, Equiv.coe_fn_mk]
  rw [toIsingFib_mk]; simp only [Nat.even_iff]; norm_num

@[simp] lemma fourEquivIsingProdFib_31 :
    fourEquivIsingProdFib (KacLabel.mk 4 5 3 1 (by omega) (by omega) le_rfl (by omega)) =
      (KacLabel.mk 3 4 1 3 le_rfl (by omega) (by omega) (by omega), false) := by
  dsimp only [fourEquivIsingProdFib, Equiv.coe_fn_mk]
  rw [toIsingFib_mk]; simp only [Nat.even_iff]; norm_num

@[simp] lemma fourEquivIsingProdFib_33 :
    fourEquivIsingProdFib (KacLabel.mk 4 5 3 3 (by omega) (by omega) (by omega) (by omega)) =
      (KacLabel.mk 3 4 1 3 le_rfl (by omega) (by omega) (by omega), true) := by
  dsimp only [fourEquivIsingProdFib, Equiv.coe_fn_mk]
  rw [toIsingFib_mk]; simp only [Nat.even_iff]; norm_num

private lemma sl2SMatrix_eq_qInt (k : ℕ) (i j : sl2Alcove k) :
    sl2SMatrix k i j =
      TauCeti.qInt ℝ (2 * Real.cos (Real.pi / ((k : ℝ) + 2))) ((i.1 + 1) * (j.1 + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hθ_pos : 0 < Real.pi / ((k : ℝ) + 2) := div_pos Real.pi_pos hk_pos
  have hθ_lt : Real.pi / ((k : ℝ) + 2) < Real.pi := by
    rw [div_lt_iff₀ hk_pos]
    nlinarith [Real.pi_pos, show (2 : ℝ) ≤ (k : ℝ) + 2 by linarith]
  have hsin_ne : Real.sin (Real.pi / ((k : ℝ) + 2)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  rw [sl2SMatrix_def, sl2SMatrixKP_def, sl2SMatrixKP_def, TauCeti.qInt_two_mul_cos hsin_ne]
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  rw [mul_div_mul_left _ _ hsq]
  congr 2; push_cast; ring

private lemma sl2SMatrix_one_eval (i j : sl2Alcove 1) :
    sl2SMatrix 1 i j = if i.1 = 1 ∧ j.1 = 1 then -1 else 1 := by
  rw [sl2SMatrix_eq_qInt]
  have hcos : 2 * Real.cos (Real.pi / ((1 : ℕ) + 2)) = 1 := by
    rw [show Real.pi / ((1 : ℕ) + 2 : ℝ) = Real.pi / 3 by norm_num, Real.cos_pi_div_three]
    norm_num
  rw [hcos]
  have h1 : TauCeti.qInt ℝ 1 1 = 1 := TauCeti.qInt_one _
  have h2 : TauCeti.qInt ℝ 1 2 = 1 := TauCeti.qInt_two _
  have h4 : TauCeti.qInt ℝ 1 4 = -1 := by
    have h3 : TauCeti.qInt ℝ 1 3 = 0 := by rw [TauCeti.qInt_add_two, h2, h1]; ring
    rw [TauCeti.qInt_add_two, h3, h2]; ring
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h4]

private lemma sl2SMatrix_two_eval (i j : sl2Alcove 2) :
    sl2SMatrix 2 i j =
      if i.1 = 1 ∧ j.1 = 1 then 0
      else if i.1 = 1 ∨ j.1 = 1 then (if i.1 + j.1 = 3 then -Real.sqrt 2 else Real.sqrt 2)
      else 1 := by
  rw [sl2SMatrix_eq_qInt]
  have hcos : 2 * Real.cos (Real.pi / ((2 : ℕ) + 2)) = Real.sqrt 2 := by
    rw [show Real.pi / ((2 : ℕ) + 2 : ℝ) = Real.pi / 4 by norm_num, Real.cos_pi_div_four]
    ring
  rw [hcos]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : TauCeti.qInt ℝ (Real.sqrt 2) 1 = 1 := TauCeti.qInt_one _
  have h2 : TauCeti.qInt ℝ (Real.sqrt 2) 2 = Real.sqrt 2 := TauCeti.qInt_two _
  have h3 : TauCeti.qInt ℝ (Real.sqrt 2) 3 = 1 := by
    rw [TauCeti.qInt_add_two, h2, h1, hsq]; ring
  have h4 : TauCeti.qInt ℝ (Real.sqrt 2) 4 = 0 := by
    rw [TauCeti.qInt_add_two, h3, h2]; ring
  have h5 : TauCeti.qInt ℝ (Real.sqrt 2) 5 = -1 := by
    rw [TauCeti.qInt_add_two, h4, h3]; ring
  have h6 : TauCeti.qInt ℝ (Real.sqrt 2) 6 = -Real.sqrt 2 := by
    rw [TauCeti.qInt_add_two, h5, h4]; ring
  have h7 : TauCeti.qInt ℝ (Real.sqrt 2) 7 = -1 := by
    rw [TauCeti.qInt_add_two, h6, h5, mul_neg, hsq]; ring
  have h8 : TauCeti.qInt ℝ (Real.sqrt 2) 8 = 0 := by
    rw [TauCeti.qInt_add_two, h7, h6]; ring
  have h9 : TauCeti.qInt ℝ (Real.sqrt 2) 9 = 1 := by
    rw [TauCeti.qInt_add_two, h8, h7]; ring
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, h6, h9]

private lemma sl2SMatrix_three_eval (i j : sl2Alcove 3) (hi : i.1 = 0 ∨ i.1 = 2) :
    sl2SMatrix 3 i j =
      if i.1 = 0 then (if j.1 = 0 ∨ j.1 = 3 then 1 else Real.goldenRatio)
      else (if j.1 = 0 ∨ j.1 = 3 then Real.goldenRatio else -1) := by
  rw [sl2SMatrix_eq_qInt]
  have hcos : 2 * Real.cos (Real.pi / ((3 : ℕ) + 2)) = Real.goldenRatio := by
    rw [show Real.pi / ((3 : ℕ) + 2 : ℝ) = Real.pi / 5 by norm_num, Real.cos_pi_div_five]
    ring
  rw [hcos]
  set φ := Real.goldenRatio
  have hφ : φ * φ = φ + 1 := by
    rw [← sq]; exact Real.goldenRatio_sq
  have h1 : TauCeti.qInt ℝ φ 1 = 1 := TauCeti.qInt_one _
  have h2 : TauCeti.qInt ℝ φ 2 = φ := TauCeti.qInt_two _
  have h3 : TauCeti.qInt ℝ φ 3 = φ := by rw [TauCeti.qInt_add_two, h2, h1, hφ]; ring
  have h4 : TauCeti.qInt ℝ φ 4 = 1 := by rw [TauCeti.qInt_add_two, h3, h2, hφ]; ring
  have h5 : TauCeti.qInt ℝ φ 5 = 0 := by rw [TauCeti.qInt_add_two, h4, h3]; ring
  have h6 : TauCeti.qInt ℝ φ 6 = -1 := by rw [TauCeti.qInt_add_two, h5, h4]; ring
  have h7 : TauCeti.qInt ℝ φ 7 = -φ := by rw [TauCeti.qInt_add_two, h6, h5]; ring
  have h8 : TauCeti.qInt ℝ φ 8 = -φ := by rw [TauCeti.qInt_add_two, h7, h6, mul_neg, hφ]; ring
  have h9 : TauCeti.qInt ℝ φ 9 = -1 := by rw [TauCeti.qInt_add_two, h8, h7, mul_neg, hφ]; ring
  have h10 : TauCeti.qInt ℝ φ 10 = 0 := by rw [TauCeti.qInt_add_two, h9, h8]; ring
  have h11 : TauCeti.qInt ℝ φ 11 = 1 := by rw [TauCeti.qInt_add_two, h10, h9]; ring
  have h12 : TauCeti.qInt ℝ φ 12 = φ := by rw [TauCeti.qInt_add_two, h11, h10]; ring
  rcases hi with hi0 | hi2
  · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq]
    fin_cases j <;> simp [h1, h2, h3, h4]
  · have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2; rw [hi_eq]
    fin_cases j <;> simp [h3, h6, h9, h12]

private lemma fibonacci_unit_eq : ModularFusionRing.fibonacci.unit = false := rfl

private lemma fibonacci_sMatrix_eval (a b : Bool) :
    ModularFusionRing.fibonacci.sMatrix a b =
      match a, b with
      | false, false => 1
      | false, true | true, false => (Real.goldenRatio : ℂ)
      | true, true => -1 := by
  cases a <;> cases b <;> rfl

private lemma kacEvenEquiv_mk_val {p : ℕ} (hp : 3 ≤ p) (r s : ℕ)
    (hr₁ : 1 ≤ r) (hr₂ : r < p) (hs₁ : 1 ≤ s) (hs₂ : s < p + 1) :
    (kacEvenEquiv hp (KacLabel.mk p (p + 1) r s hr₁ hr₂ hs₁ hs₂)).1 =
      if Even (r + s) then
        (⟨r - 1, by omega⟩, ⟨s - 1, by omega⟩)
      else
        (⟨p - r - 1, by omega⟩, ⟨p + 1 - s - 1, by omega⟩) := by
  rw [kacEvenEquiv_apply]
  dsimp only [kacEvenFun]
  rw [KacLabel.mk_def, Quotient.liftOn_mk]
  split_ifs <;> rfl

private lemma kac45_equiv_11 :
    (kacEvenEquiv (by omega : 3 ≤ 4)
      (KacLabel.mk 4 5 1 1 le_rfl (by omega) le_rfl (by omega))).1 =
        (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma kac45_equiv_13 :
    (kacEvenEquiv (by omega : 3 ≤ 4)
      (KacLabel.mk 4 5 1 3 le_rfl (by omega) (by omega) (by omega))).1 =
        (⟨0, by omega⟩, ⟨2, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma kac45_equiv_22 :
    (kacEvenEquiv (by omega : 3 ≤ 4)
      (KacLabel.mk 4 5 2 2 (by omega) (by omega) (by omega) (by omega))).1 =
        (⟨1, by omega⟩, ⟨1, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma kac45_equiv_24 :
    (kacEvenEquiv (by omega : 3 ≤ 4)
      (KacLabel.mk 4 5 2 4 (by omega) (by omega) (by omega) (by omega))).1 =
        (⟨1, by omega⟩, ⟨3, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma kac45_equiv_31 :
    (kacEvenEquiv (by omega : 3 ≤ 4)
      (KacLabel.mk 4 5 3 1 (by omega) (by omega) le_rfl (by omega))).1 =
        (⟨2, by omega⟩, ⟨0, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma kac45_equiv_33 :
    (kacEvenEquiv (by omega : 3 ≤ 4)
      (KacLabel.mk 4 5 3 3 (by omega) (by omega) (by omega) (by omega))).1 =
        (⟨2, by omega⟩, ⟨2, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma kac34_equiv_11 :
    (kacEvenEquiv (by omega : 3 ≤ 3)
      (KacLabel.mk 3 4 1 1 le_rfl (by omega) le_rfl (by omega))).1 =
        (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma kac34_equiv_13 :
    (kacEvenEquiv (by omega : 3 ≤ 3)
      (KacLabel.mk 3 4 1 3 le_rfl (by omega) (by omega) (by omega))).1 =
        (⟨0, by omega⟩, ⟨2, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma kac34_equiv_22 :
    (kacEvenEquiv (by omega : 3 ≤ 3)
      (KacLabel.mk 3 4 2 2 (by omega) (by omega) (by omega) (by omega))).1 =
        (⟨1, by omega⟩, ⟨1, by omega⟩) := by
  rw [kacEvenEquiv_mk_val]; simp only [Nat.even_iff]; norm_num

private lemma sMatrix_four_eq_ising_fib (a b : KacLabel 4 5) :
    ((unitaryMinimalFusionRing 3 (by omega)).deligneProd ModularFusionRing.fibonacci).sMatrix
        (fourEquivIsingProdFib a) (fourEquivIsingProdFib b) =
      (unitaryMinimalFusionRing 4 (by omega)).sMatrix a b := by
  let ising := unitaryMinimalFusionRing 3 (by omega)
  let M45 := unitaryMinimalFusionRing 4 (by omega)
  let p₄ (z : KacLabel 4 5) : sl2Alcove 2 := (kacEvenEquiv (by omega : 3 ≤ 4) z).1.1
  let q₄ (z : KacLabel 4 5) : sl2Alcove 3 := (kacEvenEquiv (by omega : 3 ≤ 4) z).1.2
  have hM45 (x y : KacLabel 4 5) :
      M45.sMatrix x y = (sl2SMatrix 2 (p₄ x) (p₄ y) : ℂ) * (sl2SMatrix 3 (q₄ x) (q₄ y) : ℂ) := by
    dsimp only [M45, p₄, q₄]
    simp only [unitaryMinimalFusionRing, transportModularFusionRing, Matrix.of_apply,
      sl2EvenRing_sMatrix]
  have hIsing (x y : KacLabel 4 5) :
      ising.sMatrix (fourEquivIsingProdFib x).1 (fourEquivIsingProdFib y).1 =
        (sl2SMatrix 2 (p₄ x) (p₄ y) : ℂ) := by
    have hev (u v : KacLabel 3 4) :
        ising.sMatrix u v =
          (sl2SMatrix 1 (kacEvenEquiv (by omega : 3 ≤ 3) u).1.1
              (kacEvenEquiv (by omega : 3 ≤ 3) v).1.1 : ℂ) *
            (sl2SMatrix 2 (kacEvenEquiv (by omega : 3 ≤ 3) u).1.2
              (kacEvenEquiv (by omega : 3 ≤ 3) v).1.2 : ℂ) := by
      dsimp only [ising]
      simp only [unitaryMinimalFusionRing, transportModularFusionRing, Matrix.of_apply,
        sl2EvenRing_sMatrix]
    rw [hev]
    dsimp only [p₄]
    rcases kac45_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases kac45_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fourEquivIsingProdFib_11, fourEquivIsingProdFib_13, fourEquivIsingProdFib_22,
        fourEquivIsingProdFib_24, fourEquivIsingProdFib_31, fourEquivIsingProdFib_33,
        kac45_equiv_11, kac45_equiv_13, kac45_equiv_22, kac45_equiv_24, kac45_equiv_31,
        kac45_equiv_33, kac34_equiv_11, kac34_equiv_13, kac34_equiv_22,
        sl2SMatrix_one_eval, sl2SMatrix_two_eval] <;>
      norm_num
  dsimp only [ising, M45] at hIsing hM45
  simp only [ModularFusionRing.deligneProd_sMatrix, hIsing, hM45]
  by_cases hp : p₄ a = 1 ∧ p₄ b = 1
  · have hzero : sl2SMatrix 2 (p₄ a) (p₄ b) = 0 := by
      rw [sl2SMatrix_two_eval]; simp [hp.1, hp.2]
    simp [hzero]
  · congr 1
    have hfib (x y : KacLabel 4 5) (h : ¬ (p₄ x = 1 ∧ p₄ y = 1)) :
        ModularFusionRing.fibonacci.sMatrix
            (fourEquivIsingProdFib x).2 (fourEquivIsingProdFib y).2 =
          (sl2SMatrix 3 (q₄ x) (q₄ y) : ℂ) := by
      have hsym : ∀ u v, sl2SMatrix 3 u v = sl2SMatrix 3 v u := sl2SMatrix_symm 3
      dsimp only [p₄, q₄] at h ⊢
      rcases kac45_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases kac45_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [fourEquivIsingProdFib_11, fourEquivIsingProdFib_13, fourEquivIsingProdFib_22,
          fourEquivIsingProdFib_24, fourEquivIsingProdFib_31, fourEquivIsingProdFib_33,
          kac45_equiv_11, kac45_equiv_13, kac45_equiv_22, kac45_equiv_24, kac45_equiv_31,
          kac45_equiv_33, fibonacci_sMatrix_eval] at h ⊢
      all_goals
        first
        | exact False.elim (h ⟨rfl, rfl⟩)
        | (rw [sl2SMatrix_three_eval _ _ (Or.inl rfl)]; simp)
        | (rw [sl2SMatrix_three_eval _ _ (Or.inr rfl)]; simp)
        | (rw [hsym, sl2SMatrix_three_eval _ _ (Or.inl rfl)]; simp)
        | (rw [hsym, sl2SMatrix_three_eval _ _ (Or.inr rfl)]; simp)
    exact hfib a b hp

/-- The tricritical Ising minimal model `M(4, 5)` is isomorphic as a Verlinde fusion ring (with
quantum dimensions and modular `S`-matrix) to the Deligne product `M(3, 4) ⊠ Fib` of the Ising and
Fibonacci fusion rings. -/
theorem unitaryMinimalFusionRing_four_equiv_ising_deligneProd_fib :
    let M45 := unitaryMinimalFusionRing 4 (by omega)
    let Mprod := (unitaryMinimalFusionRing 3 (by omega)).deligneProd ModularFusionRing.fibonacci
    let e := fourEquivIsingProdFib
    e M45.unit = Mprod.unit ∧
      (∀ a b c, Mprod.fusion (e a) (e b) (e c) = M45.fusion a b c) ∧
      (∀ a, Mprod.qdim (e a) = M45.qdim a) ∧
      (∀ a b, Mprod.sMatrix (e a) (e b) = M45.sMatrix a b) := by
  intro M45 Mprod e
  have hunit : e M45.unit = Mprod.unit := by
    change fourEquivIsingProdFib (unitaryMinimalFusionRing 4 (by omega)).unit =
      ((unitaryMinimalFusionRing 3 (by omega)).unit, ModularFusionRing.fibonacci.unit)
    rw [unitaryMinimalFusionRing_unit, unitaryMinimalFusionRing_unit,
      KacLabel.vacuum_def, KacLabel.vacuum_def, fibonacci_unit_eq, fourEquivIsingProdFib_11]
  have hS : ∀ a b, Mprod.sMatrix (e a) (e b) = M45.sMatrix a b :=
    sMatrix_four_eq_ising_fib
  have hqdim : ∀ a, Mprod.qdim (e a) = M45.qdim a := fun a ↦ by
    apply Complex.ofReal_injective
    rw [← Mprod.sMatrix_unit_left, ← hunit, hS, M45.sMatrix_unit_left]
  have hdim : (∑ m : KacLabel 3 4 × Bool, Mprod.qdim m ^ 2 : ℝ) =
      ∑ m : KacLabel 4 5, M45.qdim m ^ 2 :=
    (Fintype.sum_equiv e _ _ fun m ↦ by rw [hqdim]).symm
  refine ⟨hunit, fun a b c ↦ ?_, hqdim, hS⟩
  apply Nat.cast_injective (R := ℂ)
  rw [Mprod.verlinde, M45.verlinde, hdim]
  exact congrArg _ (Fintype.sum_equiv e _ _ fun x ↦ by rw [hS, hS, hS, hqdim]).symm

end LieAlgebra.Virasoro.MinimalModel
