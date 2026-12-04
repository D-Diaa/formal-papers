/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import PaperLib.Dynamics.Circle.ExpandingErgodic

/-!
# Base-$p$ Symbolic Cylinder Partitions and Borel-Generating Filtration on the Circle

Base-$p$ symbolic cylinder endpoints, closed and open cylinder arcs on `UnitAddCircle`, geometric
and Markov properties under `circleMulMap p` ($p \ge 2$), the generated cylinder $\sigma$-algebra
filtration $\mathcal{F}_n$, atom constancy, explicit conditional expectation on cylinder atoms, and
a level-$0$ boundary sharpness result, proved unconditionally under standard Lean axioms.

## Main definitions

* `Dynamics.cylinderLeft`: left endpoint $\sum_{k=0}^{n-1} w_k / p^{k+1}$ of the base-$p$ cylinder
  associated to a word `w : Fin n → Fin p`.
* `Dynamics.cylinderIcc`, `Dynamics.cylinderIoo`: closed and open base-$p$ cylinder arcs on
  `UnitAddCircle`.
* `Dynamics.cylinderSigma`, `Dynamics.cylinderFiltration`: level-$n$ cylinder $\sigma$-algebra
  and natural Borel-subordinate filtration on `UnitAddCircle`.

## Main results

* Endpoint recurrences and bounds: `Dynamics.cylinderLeft_zero`, `Dynamics.cylinderLeft_cons`,
  `Dynamics.cylinderLeft_snoc`, `Dynamics.cylinderLeft_nonneg`,
  `Dynamics.cylinderLeft_add_inv_pow_le_one`, `Dynamics.cylinderLeft_lt_one`,
  `Dynamics.cylinderIcc_zero`.
* Geometric properties ($p \ge 2$): `Dynamics.interior_cylinderIcc`, `Dynamics.volume_cylinderIcc`,
  `Dynamics.volume_cylinderIoo`, `Dynamics.measure_cylinderIcc_diff_cylinderIoo_eq_zero`,
  `Dynamics.measure_cylinderIoo_eq_cylinderIcc`, `Dynamics.disjoint_cylinderIoo`,
  `Dynamics.disjoint_cylinderIoo_cylinderIcc`, `Dynamics.cylinderIcc_snoc_subset`,
  `Dynamics.iUnion_cylinderIcc_snoc_eq`, `Dynamics.iUnion_cylinderIcc_eq_univ`,
  `Dynamics.diam_cylinderIcc`, `Dynamics.exists_cylinderIcc_subset_ball`.
* Markov properties under `Dynamics.circleMulMap` ($p \ge 2$):
  `Dynamics.image_circleMulMap_cylinderIcc_cons`, `Dynamics.image_circleMulMap_cylinderIoo_cons`,
  `Dynamics.injOn_circleMulMap_cylinderIcc`, `Dynamics.injOn_circleMulMap_cylinderIoo`,
  `Dynamics.preimage_circleMulMap_cylinderIcc`, `Dynamics.preimage_circleMulMap_cylinderIoo`,
  `Dynamics.not_injOn_circleMulMap_cylinderIcc_zero`.
* Filtration generation and conditional expectation ($p \ge 2$):
  `Dynamics.iSup_cylinderFiltration_eq`,
  `Dynamics.subset_or_disjoint_cylinderIoo_of_measurableSet`,
  `Dynamics.eq_const_on_cylinderIoo_of_stronglyMeasurable`,
  `Dynamics.condExp_cylinderFiltration_ae_eq`.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer, New York, 1982. DOI: `10.1007/978-1-4612-5775-2`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995. DOI: `10.1017/CBO9780511809187`.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*,
  Cambridge University Press, 1995. DOI: `10.1017/9781108899727`.
-/

public section

namespace Dynamics
open Filter Function MeasureTheory Set

/-! ### Base-$p$ cylinder endpoints and intervals -/

section CylinderEndpoints

/-- Left endpoint $\sum_{k=0}^{n-1} w_k / p^{k+1}$ of the base-$p$ cylinder associated to a word
`w : Fin n → Fin p`. -/
@[expose] noncomputable def cylinderLeft (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : ℝ :=
  ∑ k : Fin n, ((w k : ℕ) : ℝ) / (p : ℝ) ^ ((k : ℕ) + 1)

/-- Definitional equality for `cylinderLeft`. -/
lemma cylinderLeft_def (p : ℕ) {n : ℕ} :
    cylinderLeft p (n := n) = fun w ↦ ∑ k : Fin n, ((w k : ℕ) : ℝ) / (p : ℝ) ^ ((k : ℕ) + 1) :=
  rfl

/-- Pointwise evaluation of `cylinderLeft p w`. -/
lemma cylinderLeft_apply (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    cylinderLeft p w = ∑ k : Fin n, ((w k : ℕ) : ℝ) / (p : ℝ) ^ ((k : ℕ) + 1) := rfl

/-- Closed base-$p$ cylinder arc `[cylinderLeft p w, cylinderLeft p w + 1 / p^n]` on
`UnitAddCircle`. -/
@[expose] noncomputable def cylinderIcc (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : Set UnitAddCircle :=
  circleIcc (cylinderLeft p w) (cylinderLeft p w + 1 / (p : ℝ) ^ n)

/-- Definitional equality for `cylinderIcc`. -/
lemma cylinderIcc_def (p : ℕ) {n : ℕ} :
    cylinderIcc p (n := n) =
      fun w ↦ circleIcc (cylinderLeft p w) (cylinderLeft p w + 1 / (p : ℝ) ^ n) := rfl

/-- Pointwise evaluation of `cylinderIcc p w`. -/
lemma cylinderIcc_apply (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    cylinderIcc p w = circleIcc (cylinderLeft p w) (cylinderLeft p w + 1 / (p : ℝ) ^ n) := rfl

/-- Membership criterion for `cylinderIcc p w`. -/
lemma mem_cylinderIcc_iff (p : ℕ) {n : ℕ} (w : Fin n → Fin p) (z : UnitAddCircle) :
    z ∈ cylinderIcc p w ↔
      ∃ x ∈ Icc (cylinderLeft p w) (cylinderLeft p w + 1 / (p : ℝ) ^ n),
        (x : UnitAddCircle) = z := Iff.rfl

/-- Open base-$p$ cylinder arc `(cylinderLeft p w, cylinderLeft p w + 1 / p^n)` on
`UnitAddCircle`. -/
@[expose] noncomputable def cylinderIoo (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : Set UnitAddCircle :=
  circleIoo (cylinderLeft p w) (cylinderLeft p w + 1 / (p : ℝ) ^ n)

/-- Definitional equality for `cylinderIoo`. -/
lemma cylinderIoo_def (p : ℕ) {n : ℕ} :
    cylinderIoo p (n := n) =
      fun w ↦ circleIoo (cylinderLeft p w) (cylinderLeft p w + 1 / (p : ℝ) ^ n) := rfl

/-- Pointwise evaluation of `cylinderIoo p w`. -/
lemma cylinderIoo_apply (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    cylinderIoo p w = circleIoo (cylinderLeft p w) (cylinderLeft p w + 1 / (p : ℝ) ^ n) := rfl

/-- Membership criterion for `cylinderIoo p w`. -/
lemma mem_cylinderIoo_iff (p : ℕ) {n : ℕ} (w : Fin n → Fin p) (z : UnitAddCircle) :
    z ∈ cylinderIoo p w ↔
      ∃ x ∈ Ioo (cylinderLeft p w) (cylinderLeft p w + 1 / (p : ℝ) ^ n),
        (x : UnitAddCircle) = z := Iff.rfl

/-- The empty word has left cylinder endpoint `0`. -/
@[simp, grind =] theorem cylinderLeft_zero (p : ℕ) (w : Fin 0 → Fin p) :
    cylinderLeft p w = 0 := by
  simp [cylinderLeft_apply]

/-- Prepending a digit `i : Fin p` shifts and scales the left cylinder endpoint by
`i / p + cylinderLeft p w / p`. -/
@[simp, grind =] theorem cylinderLeft_cons (p : ℕ) {n : ℕ} (i : Fin p) (w : Fin n → Fin p) :
    cylinderLeft p (Fin.cons i w) = ((i : ℕ) : ℝ) / (p : ℝ) + cylinderLeft p w / (p : ℝ) := by
  rw [cylinderLeft_apply, cylinderLeft_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, zero_add, pow_one, Fin.cons_succ, Fin.val_succ]
  rw [Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ, div_mul_eq_div_div]

/-- Appending a digit `i : Fin p` adds `i / p ^ (n + 1)` to the left cylinder endpoint. -/
@[simp, grind =] theorem cylinderLeft_snoc (p : ℕ) {n : ℕ} (w : Fin n → Fin p) (i : Fin p) :
    cylinderLeft p (Fin.snoc w i) = cylinderLeft p w + ((i : ℕ) : ℝ) / (p : ℝ) ^ (n + 1) := by
  rw [cylinderLeft_apply, cylinderLeft_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]

/-- Every left cylinder endpoint is nonnegative. -/
theorem cylinderLeft_nonneg (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : 0 ≤ cylinderLeft p w := by
  rw [cylinderLeft_apply]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Every right cylinder endpoint `cylinderLeft p w + 1 / p ^ n` is at most `1`. -/
theorem cylinderLeft_add_inv_pow_le_one (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    cylinderLeft p w + 1 / (p : ℝ) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hp_pos : (0 : ℝ) < p := by
      have hi := (w (Fin.last m)).isLt
      exact_mod_cast (by omega : 0 < p)
    have hlast : ((w (Fin.last m) : ℕ) : ℝ) + 1 ≤ p := by
      exact_mod_cast (w (Fin.last m)).isLt
    rw [← Fin.snoc_init_self w, cylinderLeft_snoc]
    calc cylinderLeft p (Fin.init w) +
          ((w (Fin.last m) : ℕ) : ℝ) / (p : ℝ) ^ (m + 1) + 1 / (p : ℝ) ^ (m + 1)
        = cylinderLeft p (Fin.init w) +
            (((w (Fin.last m) : ℕ) : ℝ) + 1) / (p : ℝ) ^ (m + 1) := by ring
      _ ≤ cylinderLeft p (Fin.init w) + (p : ℝ) / (p : ℝ) ^ (m + 1) := by gcongr
      _ = cylinderLeft p (Fin.init w) + 1 / (p : ℝ) ^ m := by
          rw [pow_succ', div_mul_cancel_left₀ hp_pos.ne', one_div]
      _ ≤ 1 := ih _

/-- For `1 ≤ p`, every left cylinder endpoint is strictly less than `1`. -/
theorem cylinderLeft_lt_one {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (w : Fin n → Fin p) :
    cylinderLeft p w < 1 := by
  have hpos : (0 : ℝ) < 1 / (p : ℝ) ^ n := by positivity
  linarith [cylinderLeft_add_inv_pow_le_one p w]

/-- At level `0`, the unique cylinder arc is all of `UnitAddCircle`. -/
@[simp] theorem cylinderIcc_zero (p : ℕ) (w : Fin 0 → Fin p) :
    cylinderIcc p w = Set.univ := by
  rw [cylinderIcc_apply, cylinderLeft_zero]
  exact circleIcc_eq_univ_of_one_le (by norm_num)

end CylinderEndpoints

/-! ### Geometric and Markov properties for `2 ≤ p` -/

section CylinderGeometryAndMarkov

private def cylinderNat (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : ℕ :=
  ∑ k : Fin n, (w k : ℕ) * p ^ (n - 1 - (k : ℕ))

private lemma cylinderNat_snoc (p : ℕ) {n : ℕ} (w : Fin n → Fin p) (i : Fin p) :
    cylinderNat p (Fin.snoc w i) = p * cylinderNat p w + (i : ℕ) := by
  rw [cylinderNat, cylinderNat, Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (k : ℕ) + 1 ≤ n := k.isLt
  rw [show n - (k : ℕ) = (n - 1 - (k : ℕ)) + 1 by omega, pow_succ']
  ring

private lemma cylinderNat_injective {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    Function.Injective (cylinderNat p (n := n)) := by
  induction n with
  | zero => intro w₁ w₂ _; exact Subsingleton.elim w₁ w₂
  | succ m ih =>
    intro w₁ w₂ heq
    rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂,
      cylinderNat_snoc, cylinderNat_snoc] at heq
    have hlt1 : (w₁ (Fin.last m) : ℕ) < p := (w₁ (Fin.last m)).isLt
    have hlt2 : (w₂ (Fin.last m) : ℕ) < p := (w₂ (Fin.last m)).isLt
    have hmod : (p * cylinderNat p (Fin.init w₁) + (w₁ (Fin.last m) : ℕ)) % p =
        (p * cylinderNat p (Fin.init w₂) + (w₂ (Fin.last m) : ℕ)) % p :=
      congrArg (· % p) heq
    rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    have hlast : w₁ (Fin.last m) = w₂ (Fin.last m) := Fin.ext hmod
    have hp_pos : 0 < p := by omega
    have hinit : Fin.init w₁ = Fin.init w₂ := ih (by nlinarith)
    rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hinit, hlast]

private lemma cylinderLeft_eq_cylinderNat_div {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (w : Fin n → Fin p) :
    cylinderLeft p w = (cylinderNat p w : ℝ) / (p : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [cylinderLeft_apply, cylinderNat, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (k : ℕ) + 1 ≤ n := k.isLt
  have hpow : (p : ℝ) ^ n = (p : ℝ) ^ ((k : ℕ) + 1) * (p : ℝ) ^ (n - 1 - (k : ℕ)) := by
    rw [← pow_add]; congr 1; omega
  rw [Nat.cast_mul, Nat.cast_pow, hpow, mul_div_mul_right _ _ (pow_ne_zero _ hp_pos.ne')]

/-- Every open cylinder arc `cylinderIoo p w` is contained in `cylinderIcc p w`. -/
theorem cylinderIoo_subset_cylinderIcc (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    cylinderIoo p w ⊆ cylinderIcc p w :=
  circleIoo_subset_circleIcc _ _

/-- Every closed cylinder arc `cylinderIcc p w` is closed in `UnitAddCircle`. -/
theorem isClosed_cylinderIcc (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    IsClosed (cylinderIcc p w) :=
  isClosed_circleIcc _ _

/-- Every closed cylinder arc `cylinderIcc p w` is compact in `UnitAddCircle`. -/
theorem isCompact_cylinderIcc (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    IsCompact (cylinderIcc p w) :=
  isCompact_circleIcc _ _

/-- Every open cylinder arc `cylinderIoo p w` is open in `UnitAddCircle`. -/
theorem isOpen_cylinderIoo (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    IsOpen (cylinderIoo p w) :=
  isOpen_circleIoo _ _

/-- Every closed cylinder arc `cylinderIcc p w` is nonempty. -/
theorem nonempty_cylinderIcc (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    (cylinderIcc p w).Nonempty :=
  circleIcc_nonempty (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ n by positivity])

/-- For `2 ≤ p`, every open cylinder arc `cylinderIoo p w` is nonempty. -/
theorem nonempty_cylinderIoo {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (w : Fin n → Fin p) :
    (cylinderIoo p w).Nonempty := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  exact circleIoo_nonempty (by linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ n by positivity])

/-- For `2 ≤ p` and `1 ≤ n`, the topological interior of `cylinderIcc p w` is
`cylinderIoo p w`. -/
theorem interior_cylinderIcc {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin p) :
    interior (cylinderIcc p w) = cylinderIoo p w := by
  rw [cylinderIcc_apply, cylinderIoo_apply]
  refine interior_circleIcc_eq_circleIoo ?_
  have h1p : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hpow : (1 : ℝ) < (p : ℝ) ^ n := one_lt_pow₀ h1p (by omega)
  simpa using div_lt_one (zero_lt_one.trans hpow) |>.mpr hpow

private lemma circleIcc_eq_closedBall {a b : ℝ} (hab1 : b - a ≤ 1) :
    circleIcc a b = Metric.closedBall (((a + b) / 2 : ℝ) : UnitAddCircle) ((b - a) / 2) := by
  ext z
  simp only [circleIcc_def, mem_image, mem_Icc, Metric.mem_closedBall]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    have hhalf : |x - (a + b) / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [UnitAddCircle.dist_coe_eq_abs_of_le_half hhalf, abs_le]
    constructor <;> linarith
  · intro hdist
    let c : ℝ := (a + b) / 2
    let x : ℝ := (AddCircle.equivIoc (1 : ℝ) (c - 1 / 2) z).1
    have hx_mem := (AddCircle.equivIoc (1 : ℝ) (c - 1 / 2) z).2
    have hx_coe : (x : UnitAddCircle) = z := AddCircle.coe_equivIoc
    have hhalf : |x - c| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hx_mem.1, hx_mem.2]
    rw [← hx_coe, UnitAddCircle.dist_coe_eq_abs_of_le_half hhalf, abs_le] at hdist
    refine ⟨x, ⟨by dsimp [c] at hdist; linarith, by dsimp [c] at hdist; linarith⟩, hx_coe⟩

/-- For `2 ≤ p`, every closed cylinder arc `cylinderIcc p w` has Haar measure `1 / p ^ n`. -/
theorem volume_cylinderIcc {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (w : Fin n → Fin p) :
    volume (cylinderIcc p w) = ENNReal.ofReal (1 / (p : ℝ) ^ n) := by
  cases n with
  | zero =>
    simp [cylinderIcc_zero, AddCircle.measure_univ]
  | succ m =>
    have h1p : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    have hpow : (1 : ℝ) < (p : ℝ) ^ (m + 1) := one_lt_pow₀ h1p (Nat.succ_ne_zero m)
    have hlt : 1 / (p : ℝ) ^ (m + 1) < 1 := (div_lt_one (zero_lt_one.trans hpow)).mpr hpow
    rw [cylinderIcc_apply, circleIcc_eq_closedBall (by linarith), AddCircle.volume_closedBall]
    have hmin : min (1 : ℝ) (2 * ((cylinderLeft p w + 1 / (p : ℝ) ^ (m + 1) -
        cylinderLeft p w) / 2)) = 1 / (p : ℝ) ^ (m + 1) := by
      have heq : 2 * ((cylinderLeft p w + 1 / (p : ℝ) ^ (m + 1) - cylinderLeft p w) / 2) =
          1 / (p : ℝ) ^ (m + 1) := by ring
      rw [heq, min_eq_right hlt.le]
    rw [hmin]

/-- For any atomless measure `μ`, the boundary `cylinderIcc p w \ cylinderIoo p w` has `μ`-measure
zero. -/
theorem measure_cylinderIcc_diff_cylinderIoo_eq_zero (p : ℕ) {n : ℕ} (w : Fin n → Fin p)
    (μ : Measure UnitAddCircle) [NullSingletonClass μ] :
    μ (cylinderIcc p w \ cylinderIoo p w) = 0 := by
  have hdiff : cylinderIcc p w \ cylinderIoo p w ⊆
      ({(cylinderLeft p w : UnitAddCircle),
        ((cylinderLeft p w + 1 / (p : ℝ) ^ n : ℝ) : UnitAddCircle)} : Set UnitAddCircle) := by
    rintro z ⟨hz_cc, hz_oo⟩
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (mem_cylinderIcc_iff p w z).mp hz_cc
    rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hx2 with rfl | hx2'
      · exact Or.inr rfl
      · exact (hz_oo ((mem_cylinderIoo_iff p w _).mpr ⟨x, ⟨hx1', hx2'⟩, rfl⟩)).elim
  exact measure_mono_null hdiff (Set.Finite.measure_zero (Set.toFinite _) μ)

/-- For any atomless measure `μ`, the open and closed cylinder arcs have equal `μ`-measure. -/
theorem measure_cylinderIoo_eq_cylinderIcc (p : ℕ) {n : ℕ} (w : Fin n → Fin p)
    (μ : Measure UnitAddCircle) [NullSingletonClass μ] :
    μ (cylinderIoo p w) = μ (cylinderIcc p w) := by
  rw [← sdiff_sdiff_eq_self (cylinderIoo_subset_cylinderIcc p w)]
  exact measure_sdiff_null (measure_cylinderIcc_diff_cylinderIoo_eq_zero p w μ)

/-- For `2 ≤ p`, every open cylinder arc `cylinderIoo p w` has Haar measure `1 / p ^ n`. -/
theorem volume_cylinderIoo {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (w : Fin n → Fin p) :
    volume (cylinderIoo p w) = ENNReal.ofReal (1 / (p : ℝ) ^ n) :=
  (measure_cylinderIoo_eq_cylinderIcc p w volume).trans (volume_cylinderIcc hp w)

/-- Distinct words of length `n` have disjoint open cylinder arcs when `2 ≤ p`. -/
theorem disjoint_cylinderIoo {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {w₁ w₂ : Fin n → Fin p}
    (hne : w₁ ≠ w₂) : Disjoint (cylinderIoo p w₁) (cylinderIoo p w₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x₁, ⟨hx₁_lo, hx₁_hi⟩, rfl⟩ := (mem_cylinderIoo_iff p w₁ z).mp hz₁
  obtain ⟨x₂, ⟨hx₂_lo, hx₂_hi⟩, hx₂_eq⟩ := (mem_cylinderIoo_iff p w₂ _).mp hz₂
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hx₁_ge0 : 0 ≤ x₁ := le_trans (cylinderLeft_nonneg p w₁) hx₁_lo.le
  have hx₂_ge0 : 0 ≤ x₂ := le_trans (cylinderLeft_nonneg p w₂) hx₂_lo.le
  have hx₁_lt1 : x₁ < 1 := lt_of_lt_of_le hx₁_hi (cylinderLeft_add_inv_pow_le_one p w₁)
  have hx₂_lt1 : x₂ < 1 := lt_of_lt_of_le hx₂_hi (cylinderLeft_add_inv_pow_le_one p w₂)
  have hx_eq : x₁ = x₂ := UnitAddCircle.injOn_coe_of_abs_sub_lt_one
    (S := Ico 0 1)
    (fun u hu v hv ↦ abs_lt.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)
    ⟨hx₁_ge0, hx₁_lt1⟩ ⟨hx₂_ge0, hx₂_lt1⟩ hx₂_eq.symm
  subst hx_eq
  rw [cylinderLeft_eq_cylinderNat_div hp1 w₁] at hx₁_lo hx₁_hi
  rw [cylinderLeft_eq_cylinderNat_div hp1 w₂] at hx₂_lo hx₂_hi
  have h1 : ((cylinderNat p w₁ : ℕ) : ℝ) < ((cylinderNat p w₂ : ℕ) : ℝ) + 1 := by
    have := mul_lt_mul_of_pos_right (hx₁_lo.trans hx₂_hi) hpn_pos
    field_simp at this
    linarith
  have h2 : ((cylinderNat p w₂ : ℕ) : ℝ) < ((cylinderNat p w₁ : ℕ) : ℝ) + 1 := by
    have := mul_lt_mul_of_pos_right (hx₂_lo.trans hx₁_hi) hpn_pos
    field_simp at this
    linarith
  have hnat1 : cylinderNat p w₁ < cylinderNat p w₂ + 1 := by exact_mod_cast h1
  have hnat2 : cylinderNat p w₂ < cylinderNat p w₁ + 1 := by exact_mod_cast h2
  exact hne (cylinderNat_injective hp1 n (by omega))

/-- For `2 ≤ p` and `w₁ ≠ w₂`, the open cylinder `cylinderIoo p w₁` is disjoint from the closed
cylinder `cylinderIcc p w₂`. -/
theorem disjoint_cylinderIoo_cylinderIcc {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {w₁ w₂ : Fin n → Fin p}
    (hne : w₁ ≠ w₂) : Disjoint (cylinderIoo p w₁) (cylinderIcc p w₂) := by
  cases n with
  | zero => exact (hne (Subsingleton.elim w₁ w₂)).elim
  | succ m =>
    have hpos_m : 0 < 1 / (p : ℝ) ^ (m + 1) := by positivity
    have hdisj : Disjoint (cylinderIoo p w₁) (cylinderIoo p w₂) := disjoint_cylinderIoo hp hne
    rw [cylinderIoo_apply, cylinderIcc_apply,
      ← closure_circleIoo_eq_circleIcc (by linarith)]
    exact hdisj.closure_right (isOpen_cylinderIoo p w₁)

/-- Appending a digit shrinks the closed cylinder arc:
`cylinderIcc p (Fin.snoc w i) ⊆ cylinderIcc p w`. -/
theorem cylinderIcc_snoc_subset (p : ℕ) {n : ℕ} (w : Fin n → Fin p) (i : Fin p) :
    cylinderIcc p (Fin.snoc w i) ⊆ cylinderIcc p w := by
  intro z hz
  obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (mem_cylinderIcc_iff p (Fin.snoc w i) z).mp hz
  rw [cylinderLeft_snoc] at hx1 hx2
  have hp_pos : (0 : ℝ) < p := by
    have := i.isLt
    exact_mod_cast (by omega : 0 < p)
  have hi_nonneg : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / (p : ℝ) ^ (n + 1) := by positivity
  have hi_le : ((i : ℕ) : ℝ) / (p : ℝ) ^ (n + 1) + 1 / (p : ℝ) ^ (n + 1) ≤
      1 / (p : ℝ) ^ n := by
    have hi1 : ((i : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
    calc ((i : ℕ) : ℝ) / (p : ℝ) ^ (n + 1) + 1 / (p : ℝ) ^ (n + 1)
        = (((i : ℕ) : ℝ) + 1) / (p : ℝ) ^ (n + 1) := by ring
      _ ≤ (p : ℝ) / (p : ℝ) ^ (n + 1) := by gcongr
      _ = 1 / (p : ℝ) ^ n := by rw [pow_succ', div_mul_cancel_left₀ hp_pos.ne', one_div]
  exact (mem_cylinderIcc_iff p w _).mpr ⟨x, ⟨by linarith, by linarith⟩, rfl⟩

/-- Every level-`n` closed cylinder is the union of its `p` level-`(n + 1)` child cylinders. -/
theorem iUnion_cylinderIcc_snoc_eq {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (w : Fin n → Fin p) :
    (⋃ i : Fin p, cylinderIcc p (Fin.snoc w i)) = cylinderIcc p w := by
  refine Subset.antisymm (iUnion_subset fun i ↦ cylinderIcc_snoc_subset p w i) ?_
  intro z hz
  obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (mem_cylinderIcc_iff p w z).mp hz
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  let t : ℝ := (x - cylinderLeft p w) * (p : ℝ) ^ (n + 1)
  have ht_nonneg : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hx1) (by positivity)
  have ht_le : t ≤ (p : ℝ) := by
    calc (x - cylinderLeft p w) * (p : ℝ) ^ (n + 1)
        ≤ (1 / (p : ℝ) ^ n) * ((p : ℝ) ^ n * (p : ℝ)) := by
          rw [← pow_succ]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p : ℝ) := by field_simp
  let idx : ℕ := min (p - 1) ⌊t⌋₊
  have hidx_lt : idx < p := lt_of_le_of_lt (min_le_left _ _) (by omega)
  let i : Fin p := ⟨idx, hidx_lt⟩
  refine mem_iUnion.mpr ⟨i, (mem_cylinderIcc_iff p (Fin.snoc w i) _).mpr ⟨x, ?_, rfl⟩⟩
  rw [cylinderLeft_snoc]
  have hi_le_t : (idx : ℝ) ≤ t := by
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have hmin : (idx : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast min_le_right (p - 1) ⌊t⌋₊
    exact hmin.trans hfl
  have ht_le_i1 : t ≤ (idx : ℝ) + 1 := by
    rcases le_or_gt (p - 1) ⌊t⌋₊ with hge | hlt
    · have hidx_eq : idx = p - 1 := min_eq_left hge
      have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
        have := Nat.sub_add_cancel hp
        exact_mod_cast this
      rw [hidx_eq, hp1]
      exact ht_le
    · have hidx_eq : idx = ⌊t⌋₊ := min_eq_right hlt.le
      rw [hidx_eq]
      exact (Nat.lt_floor_add_one t).le
  have hpn1_pos : (0 : ℝ) < (p : ℝ) ^ (n + 1) := pow_pos hp_pos (n + 1)
  constructor
  · have hdiv := div_le_div_of_nonneg_right hi_le_t hpn1_pos.le
    dsimp only [t] at hdiv
    rw [mul_div_cancel_right₀ _ hpn1_pos.ne'] at hdiv
    change cylinderLeft p w + (idx : ℝ) / (p : ℝ) ^ (n + 1) ≤ x
    linarith
  · have hdiv := div_le_div_of_nonneg_right ht_le_i1 hpn1_pos.le
    dsimp only [t] at hdiv
    rw [mul_div_cancel_right₀ (x - cylinderLeft p w) hpn1_pos.ne', add_div] at hdiv
    change x ≤ cylinderLeft p w + (idx : ℝ) / (p : ℝ) ^ (n + 1) + 1 / (p : ℝ) ^ (n + 1)
    linarith

/-- For `1 ≤ p` and every level `n : ℕ`, the closed cylinders cover `UnitAddCircle`. -/
theorem iUnion_cylinderIcc_eq_univ {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (⋃ w : Fin n → Fin p, cylinderIcc p w) = Set.univ := by
  induction n with
  | zero =>
    ext z
    simp [cylinderIcc_zero]
  | succ m ih =>
    refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
    have hz : z ∈ ⋃ w : Fin m → Fin p, cylinderIcc p w := by rw [ih]; trivial
    obtain ⟨w, hw⟩ := mem_iUnion.mp hz
    rw [← iUnion_cylinderIcc_snoc_eq hp w] at hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨Fin.snoc w i, hi⟩

private lemma mul_cylinderLeft_cons {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (i : Fin p)
    (w : Fin n → Fin p) :
    (p : ℝ) * cylinderLeft p (Fin.cons i w) = cylinderLeft p w + ((i : ℕ) : ℤ) := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [cylinderLeft_cons]
  push_cast
  field_simp
  ring

private lemma mul_cylinderRight_cons {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (i : Fin p)
    (w : Fin n → Fin p) :
    (p : ℝ) * (cylinderLeft p (Fin.cons i w) + 1 / (p : ℝ) ^ (n + 1)) =
      (cylinderLeft p w + 1 / (p : ℝ) ^ n) + ((i : ℕ) : ℤ) := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [cylinderLeft_cons, pow_succ']
  push_cast
  field_simp
  ring

/-- `circleMulMap p` maps `cylinderIcc p (Fin.cons i w)` onto `cylinderIcc p w`. -/
theorem image_circleMulMap_cylinderIcc_cons {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (i : Fin p)
    (w : Fin n → Fin p) :
    circleMulMap p '' cylinderIcc p (Fin.cons i w) = cylinderIcc p w := by
  rw [cylinderIcc_apply, image_circleMulMap_circleIcc hp,
    mul_cylinderLeft_cons hp, mul_cylinderRight_cons hp, circleIcc_add_int]
  rfl

/-- `circleMulMap p` maps `cylinderIoo p (Fin.cons i w)` onto `cylinderIoo p w`. -/
theorem image_circleMulMap_cylinderIoo_cons {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (i : Fin p)
    (w : Fin n → Fin p) :
    circleMulMap p '' cylinderIoo p (Fin.cons i w) = cylinderIoo p w := by
  rw [cylinderIoo_apply, image_circleMulMap_circleIoo hp,
    mul_cylinderLeft_cons hp, mul_cylinderRight_cons hp, circleIoo_add_int]
  rfl

/-- For `2 ≤ p` and `1 ≤ n`, the diameter of a level-`n` closed cylinder is `1 / p ^ n`. -/
theorem diam_cylinderIcc {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin p) :
    Metric.diam (cylinderIcc p w) = 1 / (p : ℝ) ^ n := by
  have h1p : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hpow : (2 : ℝ) ≤ (p : ℝ) ^ n :=
    le_trans (by exact_mod_cast hp) (le_self_pow₀ h1p.le (by omega))
  have hle : 1 / (p : ℝ) ^ n ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  rw [cylinderIcc_apply,
    diam_circleIcc (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ n by positivity]),
    add_sub_cancel_left, min_eq_left hle]

/-- For `2 ≤ p`, `circleMulMap p` is injective on every closed cylinder of level `n + 2`. -/
theorem injOn_circleMulMap_cylinderIcc {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (w : Fin (n + 2) → Fin p) :
    InjOn (circleMulMap p) (cylinderIcc p w) := by
  intro x hx y hy heq
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1p : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hdist_le : dist x y ≤ Metric.diam (cylinderIcc p w) :=
    Metric.dist_le_diam_of_mem (isCompact_cylinderIcc p w).isBounded hx hy
  rw [diam_cylinderIcc hp (by omega) w] at hdist_le
  have hlt : 1 / (p : ℝ) ^ (n + 2) < 1 / (p : ℝ) := by
    refine one_div_lt_one_div_of_lt hp_pos ?_
    conv_lhs => rw [← pow_one (p : ℝ)]
    exact pow_lt_pow_right₀ h1p (by omega)
  exact eq_of_circleMulMap_eq_of_dist_lt (by omega) (hdist_le.trans_lt hlt) heq

/-- For `2 ≤ p`, `circleMulMap p` is injective on every open cylinder of level `n + 1`. -/
theorem injOn_circleMulMap_cylinderIoo {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (w : Fin (n + 1) → Fin p) :
    InjOn (circleMulMap p) (cylinderIoo p w) := by
  intro x hx y hy heq
  obtain ⟨x₁, ⟨hx₁_lo, hx₁_hi⟩, rfl⟩ := (mem_cylinderIoo_iff p w _).mp hx
  obtain ⟨x₂, ⟨hx₂_lo, hx₂_hi⟩, rfl⟩ := (mem_cylinderIoo_iff p w _).mp hy
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1p : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hle_invp : 1 / (p : ℝ) ^ (n + 1) ≤ 1 / (p : ℝ) := by
    refine one_div_le_one_div_of_le hp_pos ?_
    conv_lhs => rw [← pow_one (p : ℝ)]
    exact pow_le_pow_right₀ h1p.le (by omega)
  have habs_lt : |x₁ - x₂| < 1 / (p : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith
  have hle_half : |x₁ - x₂| ≤ 1 / 2 :=
    le_trans habs_lt.le (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp))
  have hdist_le : dist (x₁ : UnitAddCircle) (x₂ : UnitAddCircle) ≤ |x₁ - x₂| :=
    (UnitAddCircle.dist_coe_eq_abs_of_le_half hle_half).le
  exact eq_of_circleMulMap_eq_of_dist_lt (by omega) (hdist_le.trans_lt habs_lt) heq

/-- Markov preimage decomposition for closed cylinders:
`circleMulMap p ⁻¹' cylinderIcc p w = ⋃ i : Fin p, cylinderIcc p (Fin.cons i w)`. -/
theorem preimage_circleMulMap_cylinderIcc {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (w : Fin n → Fin p) :
    circleMulMap p ⁻¹' cylinderIcc p w = ⋃ i : Fin p, cylinderIcc p (Fin.cons i w) := by
  have hp1 : 1 ≤ p := by omega
  refine Subset.antisymm ?_ (iUnion_subset fun i z hz ↦ by
    rw [mem_preimage, ← image_circleMulMap_cylinderIcc_cons hp1 i w]
    exact mem_image_of_mem _ hz)
  intro z hz
  rw [mem_preimage, ← image_circleMulMap_cylinderIcc_cons hp1 ⟨0, by omega⟩ w] at hz
  obtain ⟨z₀, hz₀, heq⟩ := hz
  obtain ⟨i, rfl⟩ := (circleMulMap_eq_circleMulMap_iff_exists_fin hp1 z₀ z).mp heq
  refine mem_iUnion.mpr ⟨i, ?_⟩
  obtain ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, rfl⟩ :=
    (mem_cylinderIcc_iff p (Fin.cons ⟨0, by omega⟩ w) z₀).mp hz₀
  refine (mem_cylinderIcc_iff p (Fin.cons i w) _).mpr
    ⟨((i : ℕ) : ℝ) / (p : ℝ) + x₀, ?_, rfl⟩
  rw [cylinderLeft_cons] at hx₀_lo hx₀_hi ⊢
  simp only [Nat.cast_zero, zero_div, zero_add] at hx₀_lo hx₀_hi
  exact ⟨by linarith, by linarith⟩

/-- Markov preimage decomposition for open cylinders:
`circleMulMap p ⁻¹' cylinderIoo p w = ⋃ i : Fin p, cylinderIoo p (Fin.cons i w)`. -/
theorem preimage_circleMulMap_cylinderIoo {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (w : Fin n → Fin p) :
    circleMulMap p ⁻¹' cylinderIoo p w = ⋃ i : Fin p, cylinderIoo p (Fin.cons i w) := by
  have hp1 : 1 ≤ p := by omega
  refine Subset.antisymm ?_ (iUnion_subset fun i z hz ↦ by
    rw [mem_preimage, ← image_circleMulMap_cylinderIoo_cons hp1 i w]
    exact mem_image_of_mem _ hz)
  intro z hz
  rw [mem_preimage, ← image_circleMulMap_cylinderIoo_cons hp1 ⟨0, by omega⟩ w] at hz
  obtain ⟨z₀, hz₀, heq⟩ := hz
  obtain ⟨i, rfl⟩ := (circleMulMap_eq_circleMulMap_iff_exists_fin hp1 z₀ z).mp heq
  refine mem_iUnion.mpr ⟨i, ?_⟩
  obtain ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, rfl⟩ :=
    (mem_cylinderIoo_iff p (Fin.cons ⟨0, by omega⟩ w) z₀).mp hz₀
  refine (mem_cylinderIoo_iff p (Fin.cons i w) _).mpr
    ⟨((i : ℕ) : ℝ) / (p : ℝ) + x₀, ?_, rfl⟩
  rw [cylinderLeft_cons] at hx₀_lo hx₀_hi ⊢
  simp only [Nat.cast_zero, zero_div, zero_add] at hx₀_lo hx₀_hi
  exact ⟨by linarith, by linarith⟩

/-- For `2 ≤ p`, every open ball `Metric.ball z r` (`r > 0`) contains a closed cylinder
containing `z`. -/
theorem exists_cylinderIcc_subset_ball {p : ℕ} (hp : 2 ≤ p) (z : UnitAddCircle) {r : ℝ}
    (hr : 0 < r) :
    ∃ (n : ℕ) (w : Fin n → Fin p), z ∈ cylinderIcc p w ∧ cylinderIcc p w ⊆ Metric.ball z r := by
  have hp_real : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / r) hp_real
  let n : ℕ := k + 1
  have hn_pos : 1 ≤ n := Nat.succ_pos k
  have hz_univ : z ∈ ⋃ w : Fin n → Fin p, cylinderIcc p w := by
    rw [iUnion_cylinderIcc_eq_univ (by omega) n]
    trivial
  obtain ⟨w, hw⟩ := mem_iUnion.mp hz_univ
  refine ⟨n, w, hw, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball]
  have hdiam : dist y z ≤ Metric.diam (cylinderIcc p w) :=
    Metric.dist_le_diam_of_mem (isCompact_cylinderIcc p w).isBounded hy hw
  rw [diam_cylinderIcc hp hn_pos w] at hdiam
  have hpn_gt : 1 / r < (p : ℝ) ^ n :=
    hk.trans (pow_lt_pow_right₀ hp_real (Nat.lt_succ_self k))
  have hinv_lt : 1 / (p : ℝ) ^ n < r := by
    rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans hp_real) n)]
    have hmul := mul_lt_mul_of_pos_right hpn_gt hr
    rwa [mul_comm ((p : ℝ) ^ n) r, div_mul_cancel₀ _ hr.ne'] at hmul
  exact hdiam.trans_lt hinv_lt

end CylinderGeometryAndMarkov

/-! ### Cylinder $\sigma$-algebra, filtration, and conditional expectation -/

section CylinderFiltration

/-- The $\sigma$-algebra generated by the level-`n` base-`p` closed cylinders on
`UnitAddCircle`. -/
@[instance_reducible]
noncomputable def cylinderSigma (p n : ℕ) : MeasurableSpace UnitAddCircle :=
  MeasurableSpace.generateFrom (Set.range (cylinderIcc p (n := n)))

/-- Every level-`n` cylinder $\sigma$-algebra is coarser than the Borel $\sigma$-algebra on
`UnitAddCircle`. -/
theorem cylinderSigma_le_borel (p n : ℕ) :
    cylinderSigma p n ≤ (inferInstance : MeasurableSpace UnitAddCircle) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨w, rfl⟩
  exact (isClosed_cylinderIcc p w).measurableSet

/-- For `1 ≤ p`, the cylinder $\sigma$-algebras form an increasing sequence:
`cylinderSigma p m ≤ cylinderSigma p n` whenever `m ≤ n`. -/
theorem cylinderSigma_mono {p : ℕ} (hp : 1 ≤ p) {m n : ℕ} (hmn : m ≤ n) :
    cylinderSigma p m ≤ cylinderSigma p n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ k ih =>
    refine (ih (Nat.le_add_right m k)).trans (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨w, rfl⟩
    rw [← add_assoc, ← iUnion_cylinderIcc_snoc_eq hp w]
    refine MeasurableSet.iUnion fun i ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨Fin.snoc w i, rfl⟩

/-- The natural filtration `cylinderFiltration hp : Filtration ℕ _` generated by base-`p`
cylinder partitions on `UnitAddCircle`. -/
noncomputable def cylinderFiltration {p : ℕ} (hp : 1 ≤ p) :
    Filtration ℕ (inferInstance : MeasurableSpace UnitAddCircle) where
  seq := cylinderSigma p
  mono' _ _ hmn := cylinderSigma_mono hp hmn
  le' := cylinderSigma_le_borel p

/-- For `2 ≤ p`, the supremum $\bigvee_{n=0}^\infty \mathcal{F}_n$ of the cylinder filtration
equals the full Borel $\sigma$-algebra on `UnitAddCircle`. -/
theorem iSup_cylinderFiltration_eq {p : ℕ} (hp : 2 ≤ p) :
    (⨆ n : ℕ, cylinderFiltration (by omega : 1 ≤ p) n) =
      (inferInstance : MeasurableSpace UnitAddCircle) := by
  refine le_antisymm (iSup_le (cylinderSigma_le_borel p)) ?_
  have hb : (inferInstance : MeasurableSpace UnitAddCircle) = borel UnitAddCircle :=
    BorelSpace.measurable_eq
  have hgen : borel UnitAddCircle =
      MeasurableSpace.generateFrom {U : Set UnitAddCircle | IsOpen U} :=
    borel_eq_generateFrom_of_subbasis (s := {U : Set UnitAddCircle | IsOpen U})
      (TopologicalSpace.generateFrom_setOfPred_isOpen inferInstance).symm
  refine (hb.trans hgen).trans_le (MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) ↦ ?_)
  let P : (n : ℕ) × (Fin n → Fin p) → Prop := fun nw ↦ cylinderIcc p nw.2 ⊆ U
  have hU_eq : U = ⋃ nw : {nw : (n : ℕ) × (Fin n → Fin p) // P nw}, cylinderIcc p nw.1.2 := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun nw ↦ nw.2)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨n, w, hzw, hw_ball⟩ := exists_cylinderIcc_subset_ball hp z hr
    exact mem_iUnion.mpr ⟨⟨⟨n, w⟩, hw_ball.trans hball⟩, hzw⟩
  rw [hU_eq]
  refine MeasurableSet.iUnion fun nw ↦ ?_
  have hmem : MeasurableSet[cylinderSigma p nw.1.1] (cylinderIcc p nw.1.2) :=
    MeasurableSpace.measurableSet_generateFrom ⟨nw.1.2, rfl⟩
  exact le_iSup (fun k ↦ (cylinderFiltration (by omega : 1 ≤ p) k :
      MeasurableSpace UnitAddCircle)) nw.1.1 (cylinderIcc p nw.1.2) hmem

/-- Atom property of open cylinders: for `2 ≤ p`, every set `S` measurable with respect to
`cylinderSigma p n` either contains `cylinderIoo p w` or is disjoint from `cylinderIoo p w`. -/
theorem subset_or_disjoint_cylinderIoo_of_measurableSet {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {S : Set UnitAddCircle} (hS : MeasurableSet[cylinderSigma p n] S) (w : Fin n → Fin p) :
    cylinderIoo p w ⊆ S ∨ Disjoint (cylinderIoo p w) S := by
  induction S, hS using MeasurableSpace.generateFrom_induction with
  | hC S hS _ =>
    obtain ⟨u, rfl⟩ := hS
    by_cases huw : u = w
    · subst huw
      exact Or.inl (cylinderIoo_subset_cylinderIcc p u)
    · exact Or.inr (disjoint_cylinderIoo_cylinderIcc hp (Ne.symm huw))
  | empty => exact Or.inr (disjoint_empty _)
  | compl S _ ih =>
    rcases ih with hsub | hdisj
    · exact Or.inr (Set.disjoint_compl_right_iff_subset.mpr hsub)
    · exact Or.inl hdisj.subset_compl_right
  | iUnion f _ ih =>
    by_cases hex : ∃ k : ℕ, cylinderIoo p w ⊆ f k
    · obtain ⟨k, hk⟩ := hex
      exact Or.inl (hk.trans (subset_iUnion f k))
    · push Not at hex
      refine Or.inr (disjoint_iUnion_right.mpr fun k ↦ ?_)
      exact (ih k).resolve_left (hex k)

/-- Every `cylinderSigma p n`-strongly measurable function `g : UnitAddCircle → ℝ` is constant
on each open cylinder `cylinderIoo p w`. -/
theorem eq_const_on_cylinderIoo_of_stronglyMeasurable {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {g : UnitAddCircle → ℝ} (hg : StronglyMeasurable[cylinderSigma p n] g) (w : Fin n → Fin p) :
    ∃ c : ℝ, ∀ z ∈ cylinderIoo p w, g z = c := by
  obtain ⟨z₀, hz₀⟩ := nonempty_cylinderIoo hp w
  refine ⟨g z₀, fun z hz ↦ ?_⟩
  have hm : Measurable[cylinderSigma p n] g := hg.measurable
  have hS : MeasurableSet[cylinderSigma p n] (g ⁻¹' {g z₀}) :=
    hm (measurableSet_singleton (g z₀))
  rcases subset_or_disjoint_cylinderIoo_of_measurableSet hp hS w with hsub | hdisj
  · exact hsub hz
  · exact (Set.disjoint_left.mp hdisj hz₀ rfl).elim

/-- Explicit conditional expectation formula on cylinder atoms: for any atomless full-support
finite Borel measure `μ` on `UnitAddCircle` and `X ∈ L¹(μ)`, the conditional expectation
`μ[X | cylinderFiltration hp n]` equals
`(∫ x in cylinderIcc p w, X x ∂μ) / (μ (cylinderIcc p w)).toReal` almost everywhere on
`cylinderIcc p w`. -/
theorem condExp_cylinderFiltration_ae_eq {p : ℕ} (hp : 2 ≤ p) {μ : Measure UnitAddCircle}
    [IsFiniteMeasure μ] [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ]
    {X : UnitAddCircle → ℝ} (hX : Integrable X μ) (n : ℕ) (w : Fin n → Fin p) :
    ∀ᵐ z ∂μ, z ∈ cylinderIcc p w →
      (μ[X | cylinderFiltration (by omega : 1 ≤ p) n]) z =
        (∫ x in cylinderIcc p w, X x ∂μ) / (μ (cylinderIcc p w)).toReal := by
  have hm_le : cylinderFiltration (by omega : 1 ≤ p) n ≤
      (inferInstance : MeasurableSpace UnitAddCircle) :=
    cylinderSigma_le_borel p n
  have hC_meas : MeasurableSet[cylinderFiltration (by omega : 1 ≤ p) n] (cylinderIcc p w) :=
    MeasurableSpace.measurableSet_generateFrom ⟨w, rfl⟩
  obtain ⟨c, hc⟩ := eq_const_on_cylinderIoo_of_stronglyMeasurable hp
    (stronglyMeasurable_condExp (μ := μ)
      (m := cylinderFiltration (by omega : 1 ≤ p) n) (f := X)) w
  have hae_c : ∀ᵐ z ∂μ, z ∈ cylinderIcc p w →
      (μ[X | cylinderFiltration (by omega : 1 ≤ p) n]) z = c := by
    have hnull : μ (cylinderIcc p w \ cylinderIoo p w) = 0 :=
      measure_cylinderIcc_diff_cylinderIoo_eq_zero p w μ
    have hnot : ∀ᵐ z ∂μ, z ∉ cylinderIcc p w \ cylinderIoo p w :=
      compl_mem_ae_iff.mpr hnull
    filter_upwards [hnot] with z hz hzw
    by_cases hzoo : z ∈ cylinderIoo p w
    · exact hc z hzoo
    · exact (hz ⟨hzw, hzoo⟩).elim
  have hint_eq : ∫ x in cylinderIcc p w, X x ∂μ = (μ (cylinderIcc p w)).toReal * c := by
    have h1 := setIntegral_condExp hm_le hX hC_meas
    have h2 : ∫ x in cylinderIcc p w, (μ[X | cylinderFiltration (by omega : 1 ≤ p) n]) x ∂μ =
        ∫ _ in cylinderIcc p w, c ∂μ :=
      setIntegral_congr_ae (hm_le _ hC_meas) hae_c
    rw [← h1, h2, setIntegral_const, smul_eq_mul]
    rfl
  have hμ_pos : 0 < μ (cylinderIcc p w) :=
    lt_of_lt_of_le
      ((isOpen_cylinderIoo p w).measure_pos μ (nonempty_cylinderIoo hp w))
      (measure_mono (cylinderIoo_subset_cylinderIcc p w))
  have hμ_real_pos : 0 < (μ (cylinderIcc p w)).toReal :=
    ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
  have hc_eq : c = (∫ x in cylinderIcc p w, X x ∂μ) / (μ (cylinderIcc p w)).toReal :=
    eq_div_of_mul_eq hμ_real_pos.ne' (by linarith)
  filter_upwards [hae_c] with z hz hzw
  exact (hz hzw).trans hc_eq

end CylinderFiltration

/-! ### Boundary sharpness -/

section Witnesses

/-- Boundary sharpness at level `n = 0`: `circleMulMap 2` is not injective on the trivial
level-`0` cylinder `cylinderIcc 2 (fun _ : Fin 0 ↦ 0) = Set.univ`. -/
theorem not_injOn_circleMulMap_cylinderIcc_zero :
    ¬ InjOn (circleMulMap 2) (cylinderIcc 2 (fun _ : Fin 0 ↦ 0)) := by
  intro hinj
  rw [cylinderIcc_zero] at hinj
  have h0 : circleMulMap 2 (0 : UnitAddCircle) = 0 := circleMulMap_zero 2
  have hhalf : circleMulMap 2 ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [circleMulMap_coe]
    norm_num
  have heq : (0 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) :=
    hinj trivial trivial (h0.trans hhalf.symm)
  have hne : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
    intro h
    have hdist : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by rw [h, dist_self]
    rw [← AddCircle.coe_zero,
      UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)] at hdist
    norm_num at hdist
  exact hne heq

end Witnesses

end Dynamics
