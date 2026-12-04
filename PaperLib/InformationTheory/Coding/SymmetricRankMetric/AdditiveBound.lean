module

public import PaperLib.InformationTheory.Coding.SymmetricRankMetric.Basic

import PaperLib.LinearAlgebra.Projectivization.Spread
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Exact Maximum Cardinality of Additive Symmetric $2$-Codes

This module proves that the maximum cardinality of an additive symmetric rank-metric $2$-code of
order $n$ over any finite field $F$ (in both odd and even characteristic) is
$M_{\mathrm{add}}^{\mathrm{sym}}(n, 2) = |F|^{\lfloor n^2 / 2 \rfloor}$, together with concrete
examples and non-examples on $2 \times 2$ matrices.

## Main declarations

* `RankMetric.pow_div_two_le_maxAdditiveSymmCodeCard`,
  `RankMetric.ncard_le_pow_div_two_of_isAdditiveSymmCode`,
  `RankMetric.maxAdditiveSymmCodeCard_two_le`, `RankMetric.maxAdditiveSymmCodeCard_two_eq`,
  `RankMetric.maxAdditiveSymmCodeCard_two_odd`: exact additive symmetric $2$-code maximum.
* `RankMetric.isAdditiveSymmCode_symmTwoBlockSubgroup_zmod_two`,
  `RankMetric.isSymmCode_pair_zero_one_two`, `RankMetric.not_isSymmCode_pair_single_two`,
  `RankMetric.not_isAdditiveSymmCode_top_two`: concrete $2 \times 2$ examples and non-examples.
-/

open scoped Matrix

namespace RankMetric

section AdditiveUpperBound

private abbrev UpperIdx (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

private lemma card_upperIdx (n : ℕ) : Fintype.card (UpperIdx n) = n * (n + 1) / 2 := by
  have heq : Fintype.card (UpperIdx n) = ∑ j : Fin n, (j.1 + 1) := by
    let e : UpperIdx n ≃ Σ j : Fin n, {i : Fin n // i ≤ j} :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨j, ⟨i, h⟩⟩, invFun := fun ⟨j, ⟨i, h⟩⟩ ↦ ⟨⟨i, j⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let e2 : {i : Fin n // i ≤ j} ≃ Fin (j.1 + 1) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, Nat.lt_succ_of_le hi⟩
        invFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt j.2)⟩,
          Nat.le_of_lt_succ k.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e2, Fintype.card_fin]
  have hsum : ∀ m : ℕ, 2 * ∑ j : Fin m, (j.1 + 1) = m * (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; ring
  have h2 := hsum n; omega

private lemma quadForm_sum_expansion {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) {d : ℕ}
    (s : Finset (Fin d)) (v : Fin d → V) :
    Q (∑ i ∈ s, v i) =
      ∑ i ∈ s, Q (v i) +
        ∑ i ∈ s, ∑ j ∈ s, if i < j then QuadraticMap.polar Q (v i) (v j) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hcomp : Q (v a + ∑ i ∈ s, v i) =
        Q (v a) + Q (∑ i ∈ s, v i) + QuadraticMap.polarBilin Q (v a) (∑ i ∈ s, v i) := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]; ring
    rw [hcomp, ih, map_sum]
    have hsplit :
        ∑ i ∈ s, (∑ j ∈ insert a s, if i < j then QuadraticMap.polar Q (v i) (v j) else 0) =
          (∑ i ∈ s, if i < a then QuadraticMap.polar Q (v i) (v a) else 0) +
            ∑ i ∈ s, ∑ j ∈ s, if i < j then QuadraticMap.polar Q (v i) (v j) else 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_insert ha
    have hfirst :
        ∑ j ∈ insert a s, (if a < j then QuadraticMap.polar Q (v a) (v j) else 0) =
          ∑ j ∈ s, if a < j then QuadraticMap.polar Q (v a) (v j) else 0 := by
      rw [Finset.sum_insert ha, ite_eq_right (fun h ↦ (lt_irrefl a h).elim), zero_add]
    rw [hsplit, hfirst]
    have hcomb :
        (∑ j ∈ s, if a < j then QuadraticMap.polar Q (v a) (v j) else 0) +
          (∑ i ∈ s, if i < a then QuadraticMap.polar Q (v i) (v a) else 0) =
            ∑ i ∈ s, QuadraticMap.polarBilin Q (v a) (v i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [QuadraticMap.polarBilin_apply_apply]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [not_lt.mpr hlt.le, hlt, QuadraticMap.polar_comm]
      · simp [not_lt.mpr hgt.le, hgt]
    linear_combination -hcomb

private lemma finrank_le_two_of_anisotropic {F : Type*} [Field F] [Finite F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hani : ∀ v : V, Q v = 0 → v = 0) :
    Module.finrank F V ≤ 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  by_contra hgt; push Not at hgt
  set d := Module.finrank F V
  let b : Module.Basis (Fin d) F V :=
    (Module.finBasis F V).reindex (Fintype.equivFinOfCardEq (by simp [d]))
  let f : MvPolynomial (Fin d) F :=
    ∑ i : Fin d, MvPolynomial.C (Q (b i)) * MvPolynomial.X i * MvPolynomial.X i +
      ∑ i : Fin d, ∑ j : Fin d,
        if i < j then
          MvPolynomial.C (QuadraticMap.polar Q (b i) (b j)) *
            MvPolynomial.X i * MvPolynomial.X j
        else 0
  have hdeg_term : ∀ (c : F) (i j : Fin d),
      (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin d) F).totalDegree
        ≤ 2 := fun c i j ↦
    (MvPolynomial.totalDegree_mul _ _).trans <|
      (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans <| by
        simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hdeg : f.totalDegree < Fintype.card (Fin d) := by
    have hle2 : f.totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ hdeg_term _ i i)
        (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
          MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ by
            split_ifs
            · exact hdeg_term _ i j
            · simp))
    rw [Fintype.card_fin]; omega
  have hdvd := char_dvd_card_solutions (ringChar F) hdeg
  have heval : ∀ x : Fin d → F, MvPolynomial.eval x f = Q (∑ i : Fin d, x i • b i) := fun x ↦ by
    rw [quadForm_sum_expansion Q Finset.univ (fun i ↦ x i • b i)]
    simp only [f, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      QuadraticMap.map_smul, smul_eq_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · have hpol : QuadraticMap.polar Q (x i • b i) (x j • b j) =
            x i * x j * QuadraticMap.polar Q (b i) (b j) := by
          rw [← QuadraticMap.polarBilin_apply_apply, map_smul, map_smul, LinearMap.smul_apply,
            QuadraticMap.polarBilin_apply_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X, hpol]
        ring
      · simp
  have hcard1 : Fintype.card {x : Fin d → F // MvPolynomial.eval x f = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by rw [heval]; simp⟩, fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun i ↦ ?_⟩
    rw [heval] at hx
    exact Fintype.linearIndependent_iff.mp b.linearIndependent x (hani _ hx) i
  rw [hcard1] at hdvd
  exact (CharP.char_is_prime F (ringChar F)).ne_one (Nat.dvd_one.mp hdvd)

private lemma surj_addMonoidHom_of_polar_zero {F : Type*} [Field F] [Finite F]
    {V : Type*} [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    (hB : ∀ u v : V, QuadraticMap.polarBilin Q u v = 0) (hQ : ∃ v₀ : V, Q v₀ ≠ 0) :
    ∃ φ : V →+ F, (∀ v, φ v = Q v) ∧ Function.Surjective φ := by
  let φ : V →+ F :=
    { toFun := fun v ↦ Q v, map_zero' := map_zero Q
      map_add' := fun u v ↦ by
        have h := hB u v; rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] at h
        linear_combination h }
  refine ⟨φ, fun _ ↦ rfl, ?_⟩
  obtain ⟨v₀, hv₀⟩ := hQ
  have htwo : (2 : F) = 0 := by
    have h0 := hB v₀ v₀
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← two_smul F v₀,
      QuadraticMap.map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp (by linear_combination h0 : (2 : F) * Q v₀ = 0)).resolve_right hv₀
  have hsq_inj : Function.Injective (fun a : F ↦ a * a) := fun a b hab ↦ by
    have hab' : a * a = b * b := hab
    have hdiff : (a - b) * (a - b) = 0 := by
      have : (a - b) * (a - b) = a * a - b * b - (2 : F) * (a * b - b * b) := by ring
      rw [this, hab', htwo]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).elim id id)
  intro y
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hsq_inj) (y * (Q v₀)⁻¹)
  have ha' : a * a = y * (Q v₀)⁻¹ := ha
  refine ⟨a • v₀, ?_⟩
  change Q (a • v₀) = y
  rw [QuadraticMap.map_smul, smul_eq_mul, ha', mul_assoc, inv_mul_cancel₀ hv₀, mul_one]

private lemma card_addMonoidHom_fiber {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] [DecidableEq B] (φ : A →+ B) (hsurj : Function.Surjective φ) (b : B) :
    Fintype.card B * Fintype.card {a : A // φ a = b} = Fintype.card A := by
  have hfiber : ∀ b₁ b₂ : B,
      Fintype.card {a : A // φ a = b₁} = Fintype.card {a : A // φ a = b₂} := fun b₁ b₂ ↦ by
    obtain ⟨a₁, rfl⟩ := hsurj b₁; obtain ⟨a₂, rfl⟩ := hsurj b₂
    exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x - a₁ + a₂, by simp [hx]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y - a₂ + a₁, by simp [hy]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by abel_nf)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by abel_nf) }
  calc Fintype.card B * Fintype.card {a : A // φ a = b}
      = ∑ b' : B, Fintype.card {a : A // φ a = b'} := by
          rw [Finset.sum_congr rfl fun b' _ ↦ hfiber b' b, Finset.sum_const, Finset.card_univ,
            smul_eq_mul]
    _ = Fintype.card (Σ b' : B, {a : A // φ a = b'}) := Fintype.card_sigma.symm
    _ = Fintype.card A := Fintype.card_congr
          { toFun := fun p ↦ p.2.1, invFun := fun a ↦ ⟨φ a, ⟨a, rfl⟩⟩
            left_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl, right_inv := fun _ ↦ rfl }

private lemma quadForm_zero_count_hyperbolic_step {F : Type*} [Field F] [Fintype F]
    {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
    (Q : QuadraticForm F V) {n : ℕ} (hfin : Module.finrank F V = n)
    {e₁ w₀ : V} (he₁ : Q e₁ = 0) (hw₀ : QuadraticMap.polarBilin Q e₁ w₀ ≠ 0) :
    ∃ (W : Submodule F V), Module.finrank F W = n - 2 ∧ 2 ≤ n ∧
      ((Fintype.card F : ℤ) * (Nat.card {v : V // Q v = 0} : ℤ) -
          (Fintype.card F : ℤ) ^ n) =
        (Fintype.card F : ℤ) *
          ((Fintype.card F : ℤ) * (Nat.card {x : W // Q.comp W.subtype x = 0} : ℤ) -
            (Fintype.card F : ℤ) ^ (n - 2)) := by
  classical
  cases nonempty_fintype V
  set q : ℕ := Fintype.card F; set B := QuadraticMap.polarBilin Q
  have hBsymm : ∀ u v : V, B u v = B v u := fun u v ↦ by
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hBadd : ∀ u v : V, Q (u + v) = Q u + Q v + B u v := fun u v ↦ by
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]; ring
  let w : V := (B e₁ w₀)⁻¹ • w₀
  have hw1 : B e₁ w = 1 := by simp only [w, map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
  let e₂ : V := w - Q w • e₁
  have hBe1e1 : B e₁ e₁ = 0 := by
    have := hBadd e₁ e₁; rw [← two_smul F e₁, QuadraticMap.map_smul, he₁] at this
    simpa using this.symm
  have hBe1e2 : B e₁ e₂ = 1 := by simp [e₂, hw1, hBe1e1]
  have hQe2 : Q e₂ = 0 := by
    rw [show e₂ = w + (-Q w) • e₁ by simp [e₂, sub_eq_add_neg], hBadd, Q.map_smul (-Q w) e₁, he₁,
      smul_zero, add_zero, (B w).map_smul, hBsymm w e₁, hw1, smul_eq_mul]; ring
  have hBe2e2 : B e₂ e₂ = 0 := by
    have := hBadd e₂ e₂; rw [← two_smul F e₂, QuadraticMap.map_smul, hQe2] at this
    simpa using this.symm
  have hBe2e1 : B e₂ e₁ = 1 := (hBsymm e₂ e₁).trans hBe1e2
  let W : Submodule F V :=
    { carrier := {x | B e₁ x = 0 ∧ B e₂ x = 0}
      zero_mem' := ⟨map_zero _, map_zero _⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun _ _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  let eV : V ≃ₗ[F] (F × F) × W :=
    { toFun := fun v ↦ ((B e₂ v, B e₁ v), ⟨v - B e₂ v • e₁ - B e₁ v • e₂,
        ⟨by simp [hBe1e1, hBe1e2], by simp [hBe2e1, hBe2e2]⟩⟩)
      invFun := fun p ↦ p.1.1 • e₁ + p.1.2 • e₂ + p.2.1
      map_add' := fun u v ↦ Prod.ext (Prod.ext (map_add _ u v) (map_add _ u v)) (Subtype.ext <| by
        change u + v - B e₂ (u + v) • e₁ - B e₁ (u + v) • e₂ =
          (u - B e₂ u • e₁ - B e₁ u • e₂) + (v - B e₂ v • e₁ - B e₁ v • e₂)
        simp only [map_add, add_smul]; abel_nf)
      map_smul' := fun c v ↦ Prod.ext (Prod.ext (map_smul _ c v) (map_smul _ c v)) (Subtype.ext <|
        by
          change c • v - B e₂ (c • v) • e₁ - B e₁ (c • v) • e₂ =
            c • (v - B e₂ v • e₁ - B e₁ v • e₂)
          simp only [map_smul, smul_eq_mul, mul_smul, smul_sub])
      left_inv := fun _ ↦ by dsimp only; abel_nf
      right_inv := fun ⟨⟨a, b⟩, ⟨x, hx1, hx2⟩⟩ ↦ by
        have h1 : B e₁ (a • e₁ + b • e₂ + x) = b := by simp [hBe1e1, hBe1e2, hx1]
        have h2 : B e₂ (a • e₁ + b • e₂ + x) = a := by simp [hBe2e1, hBe2e2, hx2]
        refine Prod.ext (Prod.ext h2 h1) (Subtype.ext ?_); dsimp only; rw [h1, h2]; abel_nf }
  have hfinW : Module.finrank F W + 2 = n := by
    have h1 := eV.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hfin] at h1; omega
  let QW : QuadraticForm F W := Q.comp W.subtype
  have hQsplit : ∀ (a b : F) (x : W), Q (a • e₁ + b • e₂ + x.1) = a * b + QW x := by
    intro a b ⟨x, hx1, hx2⟩
    rw [hBadd, hBadd, Q.map_smul a e₁, Q.map_smul b e₂, he₁, hQe2]
    simp only [zero_add, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hBe1e2, hx1, hx2, smul_eq_mul, mul_one, mul_zero, add_zero]
    change b * a + Q x = a * b + Q x; ring
  have hcardW : Fintype.card W = q ^ (n - 2) := by
    rw [← show Module.finrank F W = n - 2 by omega]
    simpa [q] using Module.card_eq_pow_finrank (K := F) (V := W)
  have hne0_card : Fintype.card {a : F // a ≠ 0} = q - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hmul0 : Fintype.card {p : F × F // p.1 * p.2 = 0} = 2 * q - 1 := by
    have hcomp : Fintype.card {p : F × F // p.1 * p.2 ≠ 0} = (q - 1) * (q - 1) := by
      let e : {p : F × F // p.1 * p.2 ≠ 0} ≃ {a : F // a ≠ 0} × {b : F // b ≠ 0} :=
        { toFun := fun ⟨⟨a, b⟩, h⟩ ↦ (⟨a, left_ne_zero_of_mul h⟩, ⟨b, right_ne_zero_of_mul h⟩)
          invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨⟨a, b⟩, mul_ne_zero ha hb⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_prod, hne0_card]
    have hcompl := Fintype.card_subtype_compl (fun p : F × F ↦ p.1 * p.2 = 0)
    rw [Fintype.card_prod] at hcompl
    change Fintype.card {p : F × F // p.1 * p.2 ≠ 0} =
      q * q - Fintype.card {p : F × F // p.1 * p.2 = 0} at hcompl
    rw [hcomp] at hcompl
    have hle : Fintype.card {p : F × F // p.1 * p.2 = 0} ≤ q * q := by
      simpa [Fintype.card_prod, q] using Fintype.card_subtype_le (fun p : F × F ↦ p.1 * p.2 = 0)
    have hq1 : 1 ≤ q := Fintype.card_pos; have h2q1 : 1 ≤ 2 * q := by omega
    zify [hq1, hle, h2q1] at hcompl ⊢; nlinarith
  have hmul_ne : ∀ c : F, c ≠ 0 →
      Fintype.card {p : F × F // p.1 * p.2 + c = 0} = q - 1 := fun c hc ↦ by
    let e : {p : F × F // p.1 * p.2 + c = 0} ≃ {a : F // a ≠ 0} :=
      { toFun := fun ⟨⟨a, _⟩, h⟩ ↦ ⟨a, fun ha ↦ by simp [ha, hc] at h⟩
        invFun := fun ⟨a, ha⟩ ↦
          ⟨(a, -c * a⁻¹), by rw [mul_comm a, mul_assoc, inv_mul_cancel₀ ha, mul_one]; ring⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl <| by
          have ha : a ≠ 0 := fun ha ↦ by simp [ha, hc] at h
          change -c * a⁻¹ = b
          rw [← eq_neg_of_add_eq_zero_left h, mul_comm a b, mul_assoc, mul_inv_cancel₀ ha, mul_one])
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, hne0_card]
  have hN_eq : Fintype.card {v : V // Q v = 0} =
      ∑ x : W, Fintype.card {p : F × F // p.1 * p.2 + QW x = 0} := by
    let e₁' : {v : V // Q v = 0} ≃ {p : (F × F) × W // p.1.1 * p.1.2 + QW p.2 = 0} :=
      Equiv.subtypeEquiv eV.toEquiv fun v ↦ by
        have := hQsplit (eV v).1.1 (eV v).1.2 (eV v).2
        rw [show (eV v).1.1 • e₁ + (eV v).1.2 • e₂ + (eV v).2.1 = v from eV.symm_apply_apply v]
          at this
        exact (congrArg (· = 0) this).to_iff
    let e₂' : {p : (F × F) × W // p.1.1 * p.1.2 + QW p.2 = 0} ≃
        Σ x : W, {p : F × F // p.1 * p.2 + QW x = 0} :=
      { toFun := fun ⟨⟨p, x⟩, h⟩ ↦ ⟨x, ⟨p, h⟩⟩, invFun := fun ⟨x, ⟨p, h⟩⟩ ↦ ⟨(p, x), h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr (e₁'.trans e₂'), Fintype.card_sigma]
  refine ⟨W, by omega, by omega, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hN_int : (Fintype.card {v : V // Q v = 0} : ℤ) =
      (q : ℤ) * (Fintype.card {x : W // QW x = 0} : ℤ) + ((q : ℤ) - 1) * (q : ℤ) ^ (n - 2) := by
    have hq1 : 1 ≤ q := Fintype.card_pos
    rw [hN_eq, Nat.cast_sum]
    have hsplitSum :
        (∑ x : W, (Fintype.card {p : F × F // p.1 * p.2 + QW x = 0} : ℤ)) =
          (∑ x : W, (if QW x = 0 then (q : ℤ) else 0)) + ∑ _x : W, ((q : ℤ) - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · simp only [hx, add_zero, hmul0]; omega
      · rw [hmul_ne _ hx]; omega
    rw [hsplitSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardW,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
    push_cast; ring
  rw [hN_int, show (q : ℤ) ^ n = (q : ℤ) ^ 2 * (q : ℤ) ^ (n - 2) by
    rw [← pow_add, show 2 + (n - 2) = n by omega]]
  ring

private lemma quadForm_zero_count_no_hyperbolic {F : Type*} [Field F] [Fintype F]
    {V : Type*} [AddCommGroup V] [Module F V] [Finite V] (Q : QuadraticForm F V) {n : ℕ}
    (hfin : Module.finrank F V = n) (hQ0 : ¬ ∀ v : V, Q v = 0)
    (hhyp : ∀ e₁ : V, Q e₁ = 0 → ∀ w : V, QuadraticMap.polarBilin Q e₁ w = 0) :
    (((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n - n / 2)) ∣
      ((Fintype.card F : ℤ) * (Nat.card {v : V // Q v = 0} : ℤ) - (Fintype.card F : ℤ) ^ n) := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  set q : ℕ := Fintype.card F; set B := QuadraticMap.polarBilin Q
  have hcardV : Fintype.card V = q ^ n := by
    rw [← hfin]; simpa [q] using Module.card_eq_pow_finrank (K := F) (V := V)
  have hBsymm : ∀ u v : V, B u v = B v u := fun u v ↦ by
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hBadd : ∀ u v : V, Q (u + v) = Q u + Q v + B u v := fun u v ↦ by
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]; ring
  let R : Submodule F V :=
    { carrier := {r | ∀ w : V, B r w = 0}, zero_mem' := fun _ ↦ by simp
      add_mem' := fun hr₁ hr₂ w ↦ by simp [hr₁ w, hr₂ w]
      smul_mem' := fun _ _ hr w ↦ by simp [hr w] }
  obtain ⟨U, hRU⟩ := Submodule.exists_isCompl R
  have hUR : IsCompl U R := hRU.symm
  let eV : V ≃ₗ[F] U × R := (Submodule.prodEquivOfIsCompl U R hUR).symm
  have hQadd : ∀ (u : U) (r : R), Q (u.1 + r.1) = Q u.1 + Q r.1 := fun u r ↦ by
    rw [hBadd, hBsymm u.1 r.1, r.2 u.1, add_zero]
  let QU : QuadraticForm F U := Q.comp U.subtype
  let QR : QuadraticForm F R := Q.comp R.subtype
  by_cases hQR0 : ∀ r : R, QR r = 0
  · have hani : ∀ u : U, QU u = 0 → u = 0 := fun u hu ↦ by
      have hu_inf : u.1 ∈ U ⊓ R := ⟨u.2, hhyp u.1 hu⟩
      rw [hUR.inf_eq_bot, Submodule.mem_bot] at hu_inf; exact Subtype.ext hu_inf
    have hd_le : Module.finrank F U ≤ 2 := finrank_le_two_of_anisotropic QU hani
    set d := Module.finrank F U
    have hfinR : d + Module.finrank F R = n := by
      have h1 := eV.finrank_eq; rw [Module.finrank_prod, hfin] at h1; exact h1.symm
    have hN_eq : Fintype.card {v : V // Q v = 0} = Fintype.card R := Fintype.card_congr
      { toFun := fun ⟨v, _⟩ ↦ (eV v).2, invFun := fun r ↦ ⟨r.1, show Q r.1 = 0 from hQR0 r⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
          change (eV v).2.1 = v
          have hv_eq : (eV v).1.1 + (eV v).2.1 = v := by simpa [eV] using eV.symm_apply_apply v
          have hQu : QU (eV v).1 = 0 := by
            have h := hQadd (eV v).1 (eV v).2
            rw [hv_eq, hv, show Q (eV v).2.1 = QR (eV v).2 from rfl, hQR0, add_zero] at h
            exact h.symm
          have hu0 : (eV v).1 = 0 := hani _ hQu
          calc (eV v).2.1 = (0 : U).1 + (eV v).2.1 := by simp
            _ = (eV v).1.1 + (eV v).2.1 := by rw [hu0]
            _ = v := hv_eq
        right_inv := fun r ↦ by
          change (eV r.1).2 = r
          rw [eV.symm.injective (by rw [eV.symm_apply_apply]; simp [eV] :
            eV.symm (eV r.1) = eV.symm (0, r))] }
    have hcardR : Fintype.card R = q ^ (n - d) := by
      rw [← show Module.finrank F R = n - d by omega]
      simpa [q] using Module.card_eq_pow_finrank (K := F) (V := R)
    rw [hN_eq, hcardR]
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with hd0 | hd1 | hd2
    · exfalso; apply hQ0; intro v
      have hv_eq : (eV v).1.1 + (eV v).2.1 = v := by simpa [eV] using eV.symm_apply_apply v
      have : Subsingleton U := Module.finrank_zero_iff.mp hd0
      rw [← hv_eq, Subsingleton.elim (eV v).1 0, ZeroMemClass.coe_zero, zero_add]
      exact hQR0 (eV v).2
    · push_cast; rw [hd1, ← pow_succ', Nat.sub_add_cancel (by omega), sub_self]; exact dvd_zero _
    · push_cast
      rw [hd2, ← pow_succ', show n - 2 + 1 = n - 1 by omega,
        show (q : ℤ) ^ n = (q : ℤ) * (q : ℤ) ^ (n - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      obtain ⟨m, hm⟩ := pow_dvd_pow (q : ℤ) (show n - n / 2 ≤ n - 1 by omega)
      exact ⟨-m, by linear_combination -((q : ℤ) - 1) * hm⟩
  · push Not at hQR0
    have hBR : ∀ r₁ r₂ : R, QuadraticMap.polarBilin QR r₁ r₂ = 0 := fun r₁ r₂ ↦ by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      change Q (r₁.1 + r₂.1) - Q r₁.1 - Q r₂.1 = 0; rw [hBadd, r₁.2 r₂.1]; ring
    obtain ⟨φ, hφ_eq, hφ_surj⟩ := surj_addMonoidHom_of_polar_zero QR hBR hQR0
    have hN_mul : q * Fintype.card {v : V // Q v = 0} = q ^ n := by
      let e₁' : {v : V // Q v = 0} ≃ {p : U × R // φ p.2 = -QU p.1} :=
        Equiv.subtypeEquiv eV.toEquiv fun v ↦ by
          have hv_eq : (eV v).1.1 + (eV v).2.1 = v := by simpa [eV] using eV.symm_apply_apply v
          have h := hQadd (eV v).1 (eV v).2; rw [hv_eq] at h
          change Q v = 0 ↔ φ (eV v).2 = -Q (eV v).1.1; rw [h, hφ_eq]
          change Q (eV v).1.1 + Q (eV v).2.1 = 0 ↔ Q (eV v).2.1 = -Q (eV v).1.1
          exact ⟨fun h0 ↦ eq_neg_of_add_eq_zero_right h0, fun h0 ↦ by rw [h0]; ring⟩
      let e₂' : {p : U × R // φ p.2 = -QU p.1} ≃ Σ u : U, {r : R // φ r = -QU u} :=
        { toFun := fun ⟨⟨u, r⟩, h⟩ ↦ ⟨u, ⟨r, h⟩⟩, invFun := fun ⟨u, ⟨r, h⟩⟩ ↦ ⟨(u, r), h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      rw [Fintype.card_congr (e₁'.trans e₂'), Fintype.card_sigma, Finset.mul_sum,
        Finset.sum_congr rfl fun u _ ↦ card_addMonoidHom_fiber φ hφ_surj (-QU u),
        Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Fintype.card_prod,
        ← Fintype.card_congr eV.toEquiv, hcardV]
    have hzero : (q : ℤ) * (Fintype.card {v : V // Q v = 0} : ℤ) - (q : ℤ) ^ n = 0 := by
      have := congrArg (Nat.cast (R := ℤ)) hN_mul; push_cast at this; omega
    rw [hzero]; exact dvd_zero _

private lemma quadForm_zero_count_dvd {F : Type*} [Field F] [Fintype F] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
      (Q : QuadraticForm F V), Module.finrank F V = n →
      (((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n - n / 2)) ∣
        ((Fintype.card F : ℤ) * (Nat.card {v : V // Q v = 0} : ℤ) - (Fintype.card F : ℤ) ^ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ Q hfin
    classical
    cases nonempty_fintype V
    by_cases hQ0 : ∀ v : V, Q v = 0
    · rw [Nat.card_eq_fintype_card, show Fintype.card {v : V // Q v = 0} = Fintype.card F ^ n by
        rw [Fintype.card_congr
          { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hQ0 v⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }, ← hfin]
        exact Module.card_eq_pow_finrank (K := F) (V := V)]
      obtain ⟨m, hm⟩ := pow_dvd_pow (Fintype.card F : ℤ) (Nat.sub_le n (n / 2))
      exact ⟨m, by push_cast; linear_combination ((Fintype.card F : ℤ) - 1) * hm⟩
    · by_cases hhyp : ∃ e₁ : V, Q e₁ = 0 ∧ ∃ w : V, QuadraticMap.polarBilin Q e₁ w ≠ 0
      · obtain ⟨e₁, he₁, w₀, hw₀⟩ := hhyp
        obtain ⟨W, hfinW, hn2, hkey⟩ := quadForm_zero_count_hyperbolic_step Q hfin he₁ hw₀
        obtain ⟨m, hm⟩ := ih (n - 2) (by omega) (Q.comp W.subtype) hfinW
        rw [hkey, show n - n / 2 = (n - 2 - (n - 2) / 2) + 1 by omega, pow_succ]
        exact ⟨m, by linear_combination (Fintype.card F : ℤ) * hm⟩
      · push Not at hhyp
        exact quadForm_zero_count_no_hyperbolic Q hfin hQ0 hhyp

private lemma exists_nonzero_zmod_linearMap (F : Type*) [Field F]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] :
    ∃ ℓ : F →ₗ[ZMod p] ZMod p, ℓ 1 ≠ 0 := by
  classical
  let L : Submodule (ZMod p) F := Submodule.span (ZMod p) {(1 : F)}
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
  let e : F ≃ₗ[ZMod p] L × W := (Submodule.prodEquivOfIsCompl L W hLW).symm
  let eL : ZMod p ≃ₗ[ZMod p] L :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ ⟨c • (1 : F), Submodule.smul_mem L c (Submodule.subset_span rfl)⟩
        map_add' := fun a b ↦ Subtype.ext (add_smul a b (1 : F))
        map_smul' := fun a b ↦ Subtype.ext (mul_smul a b (1 : F)) }
      ⟨fun a b h ↦ by
        have h2 : (a - b) • (1 : F) = 0 := by
          rw [sub_smul, show a • (1 : F) = b • (1 : F) from congrArg Subtype.val h, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right one_ne_zero),
       fun ⟨_, hx⟩ ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx; exact ⟨c, Subtype.ext hc⟩⟩
  let ℓ : F →ₗ[ZMod p] ZMod p :=
    (eL.symm.toLinearMap.comp (LinearMap.fst (ZMod p) L W)).comp e.toLinearMap
  refine ⟨ℓ, ?_⟩
  have h1 : e (1 : F) = (⟨1, Submodule.subset_span rfl⟩, 0) :=
    e.symm.injective (by rw [e.symm_apply_apply]; simp [e])
  have h2 : eL 1 = ⟨1, Submodule.subset_span rfl⟩ := Subtype.ext (one_smul _ _)
  have h3 : ℓ 1 = 1 := by
    simp only [ℓ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, h1,
      LinearMap.fst_apply, ← h2, LinearEquiv.symm_apply_apply]
  rw [h3]; exact one_ne_zero

private lemma sum_zmod_ind_eq_zero {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] [Fintype A]
    (φ : A →+ ZMod p) (hne : ∃ a, φ a ≠ 0) :
    ∑ a : A, (if φ a = 0 then ((p : ℤ) - 1) else (-1 : ℤ)) = 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  have hsurj : Function.Surjective φ := fun z ↦ by
    let k : ZMod p := z * (φ a₀)⁻¹
    refine ⟨k.val • a₀, ?_⟩
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha₀, mul_one]
  have hfib := card_addMonoidHom_fiber φ hsurj 0
  rw [ZMod.card p] at hfib
  have hsplit : ∑ a : A, (if φ a = 0 then ((p : ℤ) - 1) else (-1 : ℤ)) =
      (p : ℤ) * (Fintype.card {a : A // φ a = 0} : ℤ) - (Fintype.card A : ℤ) := by
    have h1 : ∀ a : A, (if φ a = 0 then ((p : ℤ) - 1) else (-1 : ℤ)) =
        (if φ a = 0 then (p : ℤ) else 0) + (-1 : ℤ) := fun a ↦ by split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
    ring
  rw [hsplit]
  have hfibZ := congrArg (Nat.cast (R := ℤ)) hfib; push_cast at hfibZ; omega

/-- **Lower bound for additive symmetric $2$-codes**: for every finite field $F$ and every
$n \in \mathbb{N}$, $|F|^{\lfloor n^2 / 2 \rfloor} \le M_{\mathrm{add}}^{\mathrm{sym}}(n, 2)$. -/
public theorem pow_div_two_le_maxAdditiveSymmCodeCard (F : Type*) [Field F] [Finite F] (n : ℕ) :
    (Nat.card F) ^ (n ^ 2 / 2) ≤ maxAdditiveSymmCodeCard F n 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simpa using le_maxAdditiveSymmCodeCard_of_isAdditiveSymmCode (isAdditiveSymmCode_bot F 0 2)
    | 1 =>
      simpa using le_maxAdditiveSymmCodeCard_of_isAdditiveSymmCode (isAdditiveSymmCode_bot F 1 2)
    | m + 2 =>
      obtain ⟨α, β, hH, hHcard⟩ := exists_isAdditiveSymmCode_two_two F
      have h2 : (Nat.card F) ^ 2 ≤ maxAdditiveSymmCodeCard F 2 2 :=
        hHcard ▸ le_maxAdditiveSymmCodeCard_of_isAdditiveSymmCode hH
      have ihm : (Nat.card F) ^ (m ^ 2 / 2) ≤ maxAdditiveSymmCodeCard F m 2 := ih m (by omega)
      have hexp : (m + 2) ^ 2 / 2 = m * 2 + m ^ 2 / 2 + 2 := by
        have hnum : (m + 2) ^ 2 = 2 * (2 * m + 2) + m ^ 2 := by ring
        rw [hnum, Nat.mul_add_div (by decide : 0 < 2)]; omega
      calc
        (Nat.card F) ^ ((m + 2) ^ 2 / 2)
          = (Nat.card F) ^ (m * 2) * (Nat.card F) ^ (m ^ 2 / 2) * (Nat.card F) ^ 2 := by
              rw [hexp, pow_add, pow_add]
        _ ≤ (Nat.card F) ^ (m * 2) * maxAdditiveSymmCodeCard F m 2 *
              maxAdditiveSymmCodeCard F 2 2 := by gcongr
        _ ≤ maxAdditiveSymmCodeCard F (m + 2) 2 := le_maxAdditiveSymmCodeCard_add F m 2

private lemma exists_upperIdx_dual_of_zmod_submodule {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (ℓ : F →ₗ[ZMod p] ZMod p) (hℓ1 : ℓ 1 ≠ 0)
    (n : ℕ) (C' : Submodule (ZMod p) (UpperIdx n → F)) :
    ∃ D : Submodule (ZMod p) (UpperIdx n → F),
      Nat.card C' * Nat.card D = Fintype.card F ^ (n * (n + 1) / 2) ∧
      ∀ u : UpperIdx n → F, u ∉ C' →
        ∃ Q ∈ D, ℓ (∑ idx : UpperIdx n, u idx * Q idx) ≠ 0 := by
  classical
  let pair : LinearMap.BilinForm (ZMod p) (UpperIdx n → F) :=
    LinearMap.mk₂ (ZMod p) (fun u w ↦ ℓ (∑ idx : UpperIdx n, u idx * w idx))
      (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add])
      (fun _ _ _ ↦ by
        simp only [Pi.smul_apply, Algebra.smul_mul_assoc, ← Finset.smul_sum, map_smul])
      (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add])
      (fun _ _ _ ↦ by
        simp only [Pi.smul_apply, Algebra.mul_smul_comm, ← Finset.smul_sum, map_smul])
  have hpair_nondeg : ∀ u : UpperIdx n → F, (∀ w, pair u w = 0) → u = 0 := fun u hu ↦ by
    ext idx₀; by_contra hne
    have h0 := hu (Pi.single idx₀ (u idx₀)⁻¹)
    simp only [pair, LinearMap.mk₂_apply] at h0
    have hsum : (∑ idx : UpperIdx n, u idx * (Pi.single idx₀ (u idx₀)⁻¹ : UpperIdx n → F) idx) =
        1 := by
      rw [Finset.sum_eq_single idx₀]
      · simp [Pi.single_eq_same, mul_inv_cancel₀ hne]
      · intro idx _ hne'; simp [Pi.single_eq_of_ne hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at h0; exact hℓ1 h0
  have hpair_symm : ∀ u w, pair u w = pair w u := fun u w ↦ by
    simp only [pair, LinearMap.mk₂_apply]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hpair_surj : Function.Surjective pair :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp <| by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw; exact hpair_nondeg w fun Q ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hw) Q
  let orth (W : Submodule (ZMod p) (UpperIdx n → F)) : Submodule (ZMod p) (UpperIdx n → F) :=
    LinearMap.ker ((LinearMap.dualMap W.subtype).comp pair)
  have hmem_orth : ∀ (W : Submodule (ZMod p) (UpperIdx n → F)) (x : UpperIdx n → F),
      x ∈ orth W ↔ ∀ w ∈ W, pair w x = 0 := fun W x ↦ by
    simp only [orth, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, LinearMap.ext_iff,
      LinearMap.dualMap_apply, Submodule.coe_subtype, LinearMap.zero_apply, Subtype.forall,
      hpair_symm x]
  have hdim_orth : ∀ W : Submodule (ZMod p) (UpperIdx n → F),
      Module.finrank (ZMod p) W + Module.finrank (ZMod p) (orth W) =
        Module.finrank (ZMod p) (UpperIdx n → F) := fun W ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((LinearMap.dualMap W.subtype).comp pair)
    have hsurj := (LinearMap.dualMap_surjective_iff.mpr W.injective_subtype).comp hpair_surj
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq] at hrn
    exact hrn
  refine ⟨orth C', ?_, fun u hu ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p) (V := C'),
      Module.card_eq_pow_finrank (K := ZMod p) (V := orth C'), ← pow_add, hdim_orth C',
      ← Module.card_eq_pow_finrank (K := ZMod p) (V := UpperIdx n → F),
      Fintype.card_fun, card_upperIdx]
  · by_contra hall; push Not at hall
    have hC_le : C' ≤ orth (orth C') := fun w hw ↦ (hmem_orth _ w).mpr fun Q hQ ↦ by
      rw [hpair_symm]; exact (hmem_orth C' Q).mp hQ w hw
    have hdim1 := hdim_orth C'; have hdim2 := hdim_orth (orth C')
    have hu_orth : u ∈ orth (orth C') := (hmem_orth _ u).mpr fun Q hQ ↦ by
      rw [hpair_symm]; exact hall Q hQ
    exact hu ((Submodule.eq_of_le_of_finrank_eq hC_le (by omega)).symm ▸ hu_orth)

private def quadOfUpper {F : Type*} [Field F] {n : ℕ} (Q : UpperIdx n → F) :
    QuadraticForm F (Fin n → F) :=
  LinearMap.BilinMap.toQuadraticMap <|
    LinearMap.mk₂ F (fun (u w : Fin n → F) ↦ ∑ idx : UpperIdx n, Q idx * u idx.1.1 * w idx.1.2)
      (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Upper bound for every additive symmetric $2$-code**: over every finite field $F$ (of odd or
even characteristic) and every $n \in \mathbb{N}$, any additive symmetric $2$-code $C \le M_n(F)$
satisfies $|C| \le |F|^{\lfloor n^2 / 2 \rfloor}$. -/
public theorem ncard_le_pow_div_two_of_isAdditiveSymmCode {F : Type*} [Field F] [Finite F] {n : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) F)} (hC : IsAdditiveSymmCode F n 2 C) :
    (C : Set (Matrix (Fin n) (Fin n) F)).ncard ≤ (Nat.card F) ^ (n ^ 2 / 2) := by
  classical
  cases nonempty_fintype F
  set q : ℕ := Fintype.card F
  rw [Nat.card_eq_fintype_card]
  obtain ⟨p, _, _, hp, -⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨ℓ, hℓ1⟩ := exists_nonzero_zmod_linearMap F (p := p)
  let upperTri : Matrix (Fin n) (Fin n) F →ₗ[ZMod p] (UpperIdx n → F) :=
    { toFun := fun A idx ↦ A idx.1.1 idx.1.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let C' : Submodule (ZMod p) (UpperIdx n → F) :=
    { carrier := upperTri '' (C : Set (Matrix (Fin n) (Fin n) F))
      zero_mem' := ⟨0, C.zero_mem, map_zero upperTri⟩
      add_mem' := by rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩; exact ⟨A + B, C.add_mem hA hB, rfl⟩
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        refine ⟨c.val • A, C.nsmul_mem hA c.val, ?_⟩
        ext idx; change (c.val • A) idx.1.1 idx.1.2 = c • A idx.1.1 idx.1.2
        rw [Matrix.smul_apply, nsmul_eq_mul, Algebra.smul_def,
          ← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val] }
  have hupper_inj : Set.InjOn upperTri (C : Set (Matrix (Fin n) (Fin n) F)) := fun A hA B hB h ↦ by
    ext i j; rcases le_total i j with hij | hji
    · exact congr_fun h ⟨(i, j), hij⟩
    · rw [← (hC.1 A hA).apply i j, ← (hC.1 B hB).apply i j]; exact congr_fun h ⟨(j, i), hji⟩
  have hC_card : (C : Set (Matrix (Fin n) (Fin n) F)).ncard = Fintype.card C' := by
    have h1 : (C' : Set (UpperIdx n → F)).ncard = (C : Set (Matrix (Fin n) (Fin n) F)).ncard :=
      hupper_inj.ncard_image
    rw [← h1, Set.ncard_def, ← Nat.card_eq_fintype_card]; rfl
  obtain ⟨D, hcard_prod, hdouble_orth⟩ := exists_upperIdx_dual_of_zmod_submodule ℓ hℓ1 n C'
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_prod
  let rankOneUpper (c : F) (v : Fin n → F) : UpperIdx n → F :=
    fun idx ↦ c * v idx.1.1 * v idx.1.2
  have hrankOne_not_mem : ∀ (c : F) (v : Fin n → F), c ≠ 0 → v ≠ 0 → rankOneUpper c v ∉ C' := by
    rintro c v hc hv ⟨A, hAC, hAeq⟩
    let R : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ c * v i * v j
    have hRA : A = R := by
      ext i j; rcases le_total i j with hij | hji
      · exact congr_fun hAeq ⟨(i, j), hij⟩
      · rw [← (hC.1 A hAC).apply i j]
        have h1 : A j i = c * v j * v i := congr_fun hAeq ⟨(j, i), hji⟩
        change A j i = c * v i * v j; rw [h1]; ring
    have hR_ne : R ≠ 0 := by
      obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      intro h0; have hii := congr_fun (congr_fun h0 i) i; simp [R, hc, hi] at hii
    have hR_rank : R.rank ≤ 1 := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have hsub : Submodule.span F (Set.range R.col) ≤ Submodule.span F {v} := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton]
        exact ⟨c * v j, by ext i; simp [R, Matrix.col, smul_eq_mul]; ring⟩
      exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card {v}).trans (by simp))
    have h2 : 2 ≤ R.rank :=
      (isAdditiveSymmCode_iff_forall_ne_zero.mp hC).2 R (hRA ▸ hAC) hR_ne
    omega
  have hpair_rankOne : ∀ (c : F) (v : Fin n → F) (Q : UpperIdx n → F),
      ℓ (∑ idx : UpperIdx n, rankOneUpper c v idx * Q idx) = ℓ (c * quadOfUpper Q v) := by
    intro c v Q
    change ℓ (∑ idx : UpperIdx n, (c * v idx.1.1 * v idx.1.2) * Q idx) =
      ℓ (c * ∑ idx : UpperIdx n, Q idx * v idx.1.1 * v idx.1.2)
    rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcard_nz : Fintype.card {c : F // c ≠ 0} = q - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hq1 : 1 ≤ q := Fintype.card_pos
  let ind (z : ZMod p) : ℤ := if z = 0 then (p : ℤ) - 1 else -1
  let S : ℤ := ∑ c : {c : F // c ≠ 0}, ∑ v : Fin n → F, ∑ Q : D,
    ind (ℓ (c.1 * quadOfUpper Q.1 v))
  have hWay1 : S = ((q : ℤ) - 1) * ((p : ℤ) - 1) * (Fintype.card D : ℤ) := by
    have hinner : ∀ (c : {c : F // c ≠ 0}) (v : Fin n → F),
        (∑ Q : D, ind (ℓ (c.1 * quadOfUpper Q.1 v))) =
          if v = 0 then ((p : ℤ) - 1) * (Fintype.card D : ℤ) else 0 := fun c v ↦ by
      split_ifs with hv
      · subst hv
        simp only [map_zero, mul_zero, ind, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]; ring
      · obtain ⟨Q₀, hQ₀D, hQ₀ne⟩ := hdouble_orth (rankOneUpper c.1 v)
          (hrankOne_not_mem c.1 v c.2 hv)
        let φ : D →+ ZMod p :=
          { toFun := fun Q ↦ ℓ (∑ idx : UpperIdx n, rankOneUpper c.1 v idx * Q.1 idx)
            map_zero' := by simp
            map_add' := fun a b ↦ by
              simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
                map_add] }
        have hsum0 := sum_zmod_ind_eq_zero φ ⟨⟨Q₀, hQ₀D⟩, hQ₀ne⟩
        refine (Finset.sum_congr rfl fun Q _ ↦ ?_).trans hsum0
        change ind (ℓ (c.1 * quadOfUpper Q.1 v)) = ind (φ Q)
        rw [← hpair_rankOne c.1 v Q.1]; rfl
    have hS1 : S = ∑ _c : {c : F // c ≠ 0}, (((p : ℤ) - 1) * (Fintype.card D : ℤ)) :=
      Finset.sum_congr rfl fun c _ ↦ by simp_rw [hinner c]; simp
    rw [hS1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_nz]; zify [hq1]; ring
  have hWay2 : S = ((p : ℤ) - 1) *
      ∑ Q : D, ((q : ℤ) * (Nat.card {v : Fin n → F // quadOfUpper Q.1 v = 0} : ℤ) -
        (q : ℤ) ^ n) := by
    have hswap : S = ∑ Q : D, ∑ v : Fin n → F, ∑ c : {c : F // c ≠ 0},
        ind (ℓ (c.1 * quadOfUpper Q.1 v)) := by
      calc S = ∑ c : {c : F // c ≠ 0}, ∑ Q : D, ∑ v : Fin n → F,
                ind (ℓ (c.1 * quadOfUpper Q.1 v)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ Q : D, ∑ c : {c : F // c ≠ 0}, ∑ v : Fin n → F,
              ind (ℓ (c.1 * quadOfUpper Q.1 v)) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have hinner_c : ∀ v : Fin n → F,
        (∑ c : {c : F // c ≠ 0}, ind (ℓ (c.1 * quadOfUpper Q.1 v))) =
          ((p : ℤ) - 1) * ((if quadOfUpper Q.1 v = 0 then (q : ℤ) else 0) + (-1 : ℤ)) := by
      intro v; split_ifs with hv
      · simp only [hv, mul_zero, map_zero, ind, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcard_nz]; zify [hq1]; ring
      · let φ : F →+ ZMod p :=
          { toFun := fun c ↦ ℓ (c * quadOfUpper Q.1 v)
            map_zero' := by simp, map_add' := fun a b ↦ by rw [add_mul, map_add] }
        have hall0 : ∑ c : F, ind (ℓ (c * quadOfUpper Q.1 v)) = 0 :=
          sum_zmod_ind_eq_zero φ ⟨(quadOfUpper Q.1 v)⁻¹, by
            change ℓ ((quadOfUpper Q.1 v)⁻¹ * quadOfUpper Q.1 v) ≠ 0
            rw [inv_mul_cancel₀ hv]; exact hℓ1⟩
        have hsplit0 : ∑ c : F, ind (ℓ (c * quadOfUpper Q.1 v)) =
            ind (ℓ (0 * quadOfUpper Q.1 v)) +
              ∑ c : {c : F // c ≠ 0}, ind (ℓ (c.1 * quadOfUpper Q.1 v)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
          congr 1; exact Finset.sum_subtype (Finset.univ.erase (0 : F))
            (p := fun c : F ↦ c ≠ 0) (fun x ↦ by simp [Finset.mem_erase]) _
        simp only [zero_mul, map_zero, ind, ↓reduceIte] at hsplit0; linarith
    simp_rw [hinner_c]
    rw [Nat.card_eq_fintype_card, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have hp1 : (p : ℤ) - 1 ≠ 0 := by have := hp.two_le; omega
  have hmain_id : ((q : ℤ) - 1) * (Fintype.card D : ℤ) =
      ∑ Q : D, ((q : ℤ) * (Nat.card {v : Fin n → F // quadOfUpper Q.1 v = 0} : ℤ) -
        (q : ℤ) ^ n) := mul_left_cancel₀ hp1 (by linear_combination hWay1.symm.trans hWay2)
  have hdvd_sum : (((q : ℤ) - 1) * (q : ℤ) ^ (n - n / 2)) ∣
      (((q : ℤ) - 1) * (Fintype.card D : ℤ)) :=
    hmain_id ▸ Finset.dvd_sum fun Q _ ↦ quadForm_zero_count_dvd n (quadOfUpper Q.1) (by simp)
  have hq_sub_ne : (q : ℤ) - 1 ≠ 0 := by have : 2 ≤ q := Fintype.one_lt_card; omega
  have hD_ge : q ^ (n - n / 2) ≤ Fintype.card D :=
    Nat.le_of_dvd Fintype.card_pos (by exact_mod_cast (mul_dvd_mul_iff_left hq_sub_ne).mp hdvd_sum)
  have hexp : n * (n + 1) / 2 = n ^ 2 / 2 + (n - n / 2) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have : (2 * k) * (2 * k + 1) = 2 * (2 * k ^ 2 + k) := by ring
      have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      omega
    · have : (2 * k + 1) * (2 * k + 1 + 1) = 2 * (2 * k ^ 2 + 3 * k + 1) := by ring
      have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      omega
  have hmul_le : Fintype.card C' * q ^ (n - n / 2) ≤ q ^ (n ^ 2 / 2) * q ^ (n - n / 2) :=
    (Nat.mul_le_mul_left _ hD_ge).trans_eq (hcard_prod.trans (by rw [hexp, pow_add]))
  rw [hC_card]
  exact Nat.le_of_mul_le_mul_right hmul_le (pow_pos Fintype.card_pos _)

/-- Upper bound for `maxAdditiveSymmCodeCard` at minimum distance $2$. -/
public theorem maxAdditiveSymmCodeCard_two_le (F : Type*) [Field F] [Finite F] (n : ℕ) :
    maxAdditiveSymmCodeCard F n 2 ≤ (Nat.card F) ^ (n ^ 2 / 2) :=
  maxAdditiveSymmCodeCard_le_iff.mpr fun _ hC ↦ ncard_le_pow_div_two_of_isAdditiveSymmCode hC

/-- **Exact maximum cardinality of additive symmetric $2$-codes**: over every finite field $F$
(of odd or even characteristic) and every $n \in \mathbb{N}$,
$M_{\mathrm{add}}^{\mathrm{sym}}(n, 2) = |F|^{\lfloor n^2 / 2 \rfloor}$. -/
public theorem maxAdditiveSymmCodeCard_two_eq (F : Type*) [Field F] [Finite F] (n : ℕ) :
    maxAdditiveSymmCodeCard F n 2 = (Nat.card F) ^ (n ^ 2 / 2) :=
  le_antisymm (maxAdditiveSymmCodeCard_two_le F n) (pow_div_two_le_maxAdditiveSymmCodeCard F n)

/-- **Odd-dimension specialization**: for every finite field $F$ and every odd $n$,
$M_{\mathrm{add}}^{\mathrm{sym}}(n, 2) = |F|^{(n^2 - 1) / 2}$. -/
public theorem maxAdditiveSymmCodeCard_two_odd (F : Type*) [Field F] [Finite F] {n : ℕ}
    (hn : Odd n) :
    maxAdditiveSymmCodeCard F n 2 = (Nat.card F) ^ ((n ^ 2 - 1) / 2) := by
  rw [maxAdditiveSymmCodeCard_two_eq]; congr 1
  obtain ⟨k, rfl⟩ := hn
  have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
  omega

end AdditiveUpperBound

section Examples

/-- Over `ZMod 2`, `symmTwoBlockSubgroup 1 1` is an additive symmetric $2$-code of cardinality
$4$. -/
public theorem isAdditiveSymmCode_symmTwoBlockSubgroup_zmod_two :
    IsAdditiveSymmCode (ZMod 2) 2 2 (symmTwoBlockSubgroup (1 : ZMod 2) (1 : ZMod 2)) ∧
      (symmTwoBlockSubgroup (1 : ZMod 2) (1 : ZMod 2) :
        Set (Matrix (Fin 2) (Fin 2) (ZMod 2))).ncard = 4 :=
  ⟨(isAdditiveSymmCode_symmTwoBlockSubgroup_iff _ _).mpr (by decide),
    by rw [ncard_symmTwoBlockSubgroup, Nat.card_zmod]; norm_num⟩

/-- Over any field $F$, `{0, 1}` in $M_2(F)$ is a symmetric $2$-code of cardinality $2$. -/
public theorem isSymmCode_pair_zero_one_two (F : Type*) [Field F] :
    IsSymmCode F 2 2 ({0, 1} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
      ({0, 1} : Set (Matrix (Fin 2) (Fin 2) F)).ncard = 2 := by
  have h01 : (0 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := fun h ↦ by
    simpa using congr_fun (congr_fun h 0) 0
  refine ⟨⟨by rintro _ (rfl | rfl); exacts [Matrix.isSymm_zero, Matrix.isSymm_one], ?_⟩,
    Set.ncard_pair h01⟩
  rintro A (rfl | rfl) B (rfl | rfl) hne
  · exact (hne rfl).elim
  · have hdet : (0 - (1 : Matrix (Fin 2) (Fin 2) F)).det ≠ 0 := by simp [Matrix.det_fin_two]
    exact (by simpa using Matrix.rank_of_det_ne_zero hdet : (0 - (1 : Matrix _ _ F)).rank = 2).ge
  · exact (by simp : ((1 : Matrix (Fin 2) (Fin 2) F) - 0).rank = 2).ge
  · exact (hne rfl).elim

private lemma det_ne_zero_of_two_le_rank {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F}
    (h2 : 2 ≤ M.rank) : M.det ≠ 0 := by
  have hfull : M.rank = Fintype.card (Fin 2) :=
    le_antisymm (by simpa using Matrix.rank_le_width M) h2
  have hsurj : Function.Surjective M.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hfull
  have hinj : Function.Injective M.mulVec := LinearMap.injective_iff_surjective.mpr hsurj
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

/-- Over any field $F$, `{0, Matrix.single 0 0 1}` in $M_2(F)$ is not a symmetric $2$-code
because its nonzero element has rank $1 < 2$. -/
public theorem not_isSymmCode_pair_single_two (F : Type*) [Field F] :
    ¬ IsSymmCode F 2 2
      ({0, Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F)} : Set (Matrix (Fin 2) (Fin 2) F)) := by
  rintro ⟨-, hdist⟩
  set E : Matrix (Fin 2) (Fin 2) F := Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F)
  have hne : E ≠ 0 := fun h ↦ by simpa [E] using congr_fun (congr_fun h 0) 0
  exact det_ne_zero_of_two_le_rank (by simpa using hdist E (by simp) 0 (by simp) hne)
    (by simp [E, Matrix.det_fin_two])

/-- Over any field $F$, the full additive subgroup `⊤ : AddSubgroup (Matrix (Fin 2) (Fin 2) F)`
is not an additive symmetric $2$-code. -/
public theorem not_isAdditiveSymmCode_top_two (F : Type*) [Field F] :
    ¬ IsAdditiveSymmCode F 2 2 (⊤ : AddSubgroup (Matrix (Fin 2) (Fin 2) F)) := fun ⟨hsymm, _⟩ ↦ by
  simpa using (hsymm (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : F))
    (AddSubgroup.mem_top _)).apply 0 1

end Examples

end RankMetric
