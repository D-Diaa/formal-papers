module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.DedekindDomain.Dvr
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Local Conjugation for Subgroups of $\mathrm{SL}(2, R)$ via the Trace Condition

Local trace-condition characterization of subgroups of $\mathrm{SL}(2, R)$ over a DVR $R$ with
uniformizer $\varpi$, finite residue field $R/(\varpi)$, fraction field $F$, and $\varpi^e \sim 2$:
principal congruence subgroups, trace condition $(\mathrm{T}_n)$, finite-field Sylow conjugation,
nilpotent $\mathfrak{sl}_2(k)$ triangulation, congruence Lie homomorphism, inductive step, full
`iff` theorem ($e \le 1$ or $n \le e$), dyadic sharpness ($\mathbb{Z}[i]_{(1+i)}$), and witnesses.

## Main declarations

* `Matrix.det_add_eq`, `congruenceSubgroup`,
  `congruenceSubgroupWithNeg`, `upperUnipotent`, `HasTraceCondition`, `congruenceLieHom`,
  `diagUniformizer`.
* `exists_conj_upperUnipotent_of_trace_eq`, `exists_conj_strictUpper_of_nilpotent`,
  `exists_conj_step_of_upperTriangularMod`, `exists_signSubgroup_of_hasTraceCondition`,
  `exists_gl_conj_succ_of_le`, `exists_gl_conj_congruenceSubgroupWithNeg_of_hasTraceCondition`,
  `hasTraceCondition_iff_exists_gl_conj_congruenceSubgroupWithNeg`.
* `exists_hasTraceCondition_not_gl_conj_of_two_le`,
  `exists_ramified_dyadic_dvr_hasTraceCondition_not_gl_conj`,
  `hasTraceCondition_int_three_witness`, `not_hasTraceCondition_top_int_three`.
-/

public section

open scoped Matrix
section PrivateHelpers
local notation "M₂(" R ")" => Matrix (Fin 2) (Fin 2) R
local notation "SL₂(" R ")" => Matrix.SpecialLinearGroup (Fin 2) R
private def mat2 {R : Type*} (a b c d : R) : M₂(R) :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a | ⟨0, _⟩, ⟨1, _⟩ => b | ⟨1, _⟩, ⟨0, _⟩ => c | ⟨1, _⟩, ⟨1, _⟩ => d
@[simp] private lemma mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl
@[simp] private lemma mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl
@[simp] private lemma mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl
@[simp] private lemma mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl
private lemma det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by simp [Matrix.det_fin_two]
private lemma trace_mat2 {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (mat2 a b c d).trace = a + d := by simp [Matrix.trace_fin_two]
private lemma mat2_mul {R : Type*} [CommRing R] (a b c d e f g h : R) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma mat2_one {R : Type*} [CommRing R] : mat2 (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma det_one_add_smul_fin_two {R : Type*} [CommRing R] (c : R) (X : M₂(R)) :
    (1 + c • X).det = 1 + c * X.trace + c ^ 2 * X.det := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
  ring
private lemma pow_dvd_pow_iff_le {R : Type*} [CommRing R] [IsDomain R] {ϖ : R} (hϖ : Irreducible ϖ)
    {a b : ℕ} : ϖ ^ a ∣ ϖ ^ b ↔ a ≤ b := by
  refine ⟨fun h ↦ by_contra fun hlt ↦ ?_, pow_dvd_pow ϖ⟩
  push Not at hlt; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
  rw [hk, show b + k + 1 = b + (k + 1) by omega, pow_add] at h; obtain ⟨c, hc⟩ := h
  exact hϖ.not_isUnit <| isUnit_of_dvd_one <| dvd_trans (dvd_pow_self ϖ (Nat.succ_ne_zero k))
    ⟨c, mul_left_cancel₀ (pow_ne_zero b hϖ.ne_zero) (by simpa [mul_assoc, mul_one] using hc)⟩
private lemma pow_dvd_of_associated {R : Type*} [CommRing R] [IsDomain R] {ϖ x : R}
    (hϖ : Irreducible ϖ) {a b : ℕ} (hx : Associated (ϖ ^ b) x) : ϖ ^ a ∣ x ↔ a ≤ b := by
  rw [← hx.dvd_iff_dvd_right, pow_dvd_pow_iff_le hϖ]
private lemma associated_pow_of_associated {R : Type*} [CommRing R] {a b : R} (h : Associated a b)
    (k : ℕ) : Associated (a ^ k) (b ^ k) :=
  let ⟨u, hu⟩ := h; ⟨u ^ k, by rw [← hu, mul_pow, Units.val_pow_eq_pow_val]⟩
private lemma prime_pow_dvd_mul_left_of_not_dvd {R : Type*} [CommRing R] [IsDomain R] {ϖ a b : R}
    (hϖ : Prime ϖ) (hna : ¬ ϖ ∣ a) : ∀ k : ℕ, ϖ ^ k ∣ a * b → ϖ ^ k ∣ b
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨c, rfl⟩ := (hϖ.dvd_or_dvd
      (dvd_trans (dvd_pow_self ϖ (Nat.succ_ne_zero k)) hk)).resolve_left hna
    rw [mul_left_comm, pow_succ', mul_dvd_mul_iff_left hϖ.ne_zero] at hk
    rw [pow_succ']; exact mul_dvd_mul_left ϖ (prime_pow_dvd_mul_left_of_not_dvd hϖ hna k hk)
private lemma sq_sub_trace_mul_add_det_eq_zero {R : Type*} [CommRing R] (X : M₂(R)) :
    X ^ 2 - X.trace • X + X.det • (1 : M₂(R)) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
private lemma trace_eq_of_gl_conj {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    [FaithfulSMul R F] {α : GL (Fin 2) F} {h k : SL₂(R)}
    (hconj : α * Matrix.SpecialLinearGroup.mapGL F h * α⁻¹ = Matrix.SpecialLinearGroup.mapGL F k) :
    Matrix.trace (h : M₂(R)) = Matrix.trace (k : M₂(R)) := by
  apply FaithfulSMul.algebraMap_injective R F
  have hmat : α.1 * (h : M₂(R)).map (algebraMap R F) * α⁻¹.1 = (k : M₂(R)).map (algebraMap R F) :=
    by simpa [Matrix.SpecialLinearGroup.mapGL_coe_matrix] using congrArg Units.val hconj
  have htr : ((k : M₂(R)).map (algebraMap R F)).trace = ((h : M₂(R)).map (algebraMap R F)).trace :=
    by rw [← hmat, Matrix.trace_mul_cycle, show α⁻¹.1 * α.1 = 1 from α.inv_mul, Matrix.one_mul]
  simpa [Matrix.trace_fin_two] using htr.symm
private lemma sl2_residue_surjective {R : Type*} [CommRing R] [IsLocalRing R] :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) (IsLocalRing.residue R)) := by
  intro g; set f := IsLocalRing.residue R
  have hf : Function.Surjective f := IsLocalRing.residue_surjective
  have hdet := g.prop; rw [Matrix.det_fin_two] at hdet
  have liftU {x : R} {y : IsLocalRing.ResidueField R} (hy : y ≠ 0) (hfx : f x = y) : IsUnit x :=
    by_contra fun hnu ↦ hy (hfx ▸ (IsLocalRing.residue_eq_zero_iff x).mpr hnu)
  have mapInv (u : Rˣ) : f (u⁻¹ : Rˣ) = (f (u : R))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])
  by_cases ha : g 0 0 ≠ 0
  · obtain ⟨a, ha'⟩ := hf (g 0 0); obtain ⟨b, hb'⟩ := hf (g 0 1); obtain ⟨c, hc'⟩ := hf (g 1 0)
    obtain ⟨u, rfl⟩ := liftU ha ha'; let d : R := (u⁻¹ : Rˣ) * (1 + b * c)
    refine ⟨⟨mat2 (u : R) b c d, by
      rw [det_mat2]; dsimp [d]; rw [← mul_assoc, Units.mul_inv, one_mul]; ring⟩, Subtype.ext <| by
        ext i j; change f (mat2 (u : R) b c d i j) = g i j
        fin_cases i <;> fin_cases j <;> try assumption
        simp only [Fin.mk_one, mat2_11, d, map_mul, map_add, map_one, mapInv, ha', hb', hc']
        apply mul_left_cancel₀ ha; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        linear_combination hdet.symm⟩
  · push Not at ha; have hc : g 1 0 ≠ 0 := fun h0 ↦ by
      rw [ha, h0, zero_mul, mul_zero, sub_self] at hdet; exact zero_ne_one hdet
    obtain ⟨a, ha'⟩ := hf (g 0 0); obtain ⟨c, hc'⟩ := hf (g 1 0); obtain ⟨d, hd'⟩ := hf (g 1 1)
    obtain ⟨u, rfl⟩ := liftU hc hc'; let b : R := (u⁻¹ : Rˣ) * (a * d - 1)
    refine ⟨⟨mat2 a b (u : R) d, by
      rw [det_mat2]; dsimp [b]; rw [mul_comm (↑u⁻¹ : R) _, mul_assoc, Units.inv_mul, mul_one]
      ring⟩, Subtype.ext <| by
        ext i j; change f (mat2 a b (u : R) d i j) = g i j
        fin_cases i <;> fin_cases j <;> try assumption
        simp only [Fin.zero_eta, Fin.mk_one, mat2_01, b, map_mul, map_sub, map_one, mapInv, ha',
          hc', hd']
        apply mul_left_cancel₀ hc; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        linear_combination hdet⟩
private lemma mem_closure_neg_one_sup_iff {R : Type*} [CommRing R] {K : Subgroup SL₂(R)}
    {g : SL₂(R)} : g ∈ Subgroup.closure ({-1} : Set SL₂(R)) ⊔ K ↔ g ∈ K ∨ -g ∈ K := by
  let S : Subgroup SL₂(R) :=
    { carrier := {x | x ∈ K ∨ -x ∈ K}, one_mem' := Or.inl K.one_mem
      mul_mem' := by rintro x y (hx | hx) (hy | hy) <;>
        [exact Or.inl (K.mul_mem hx hy); exact Or.inr (by simpa using K.mul_mem hx hy);
         exact Or.inr (by simpa using K.mul_mem hx hy);
         exact Or.inl (by simpa using K.mul_mem hx hy)]
      inv_mem' := fun {_} hx ↦ hx.imp K.inv_mem (fun h ↦ by simpa using K.inv_mem h) }
  have hEq : Subgroup.closure ({-1} : Set SL₂(R)) ⊔ K = S := le_antisymm
    (sup_le (by rw [Subgroup.closure_le, Set.singleton_subset_iff]; exact Or.inr (by simp))
      (fun _ hx ↦ Or.inl hx))
    (fun x hx ↦ hx.elim Subgroup.mem_sup_right fun hnx ↦ by
      have hneg : (-1 : SL₂(R)) ∈ Subgroup.closure ({-1} : Set SL₂(R)) ⊔ K :=
        Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _))
      simpa using mul_mem hneg (Subgroup.mem_sup_right hnx))
  rw [hEq]; rfl
end PrivateHelpers

/-! ### Part 1: $2 \times 2$ Determinant and Adjugate Identities -/
namespace Matrix
variable {R : Type*} [CommRing R]
/-- Determinant sum formula: $\det(Y + Z) = \det Y + \det Z + \mathrm{tr}(Y^\sharp Z)$. -/
theorem det_add_eq (Y Z : Matrix (Fin 2) (Fin 2) R) :
    (Y + Z).det = Y.det + Z.det + (Y.adjugate * Z).trace := by
  simp only [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]; ring
end Matrix

/-! ### Part 2: Principal Congruence Subgroups and Upper Unipotent Subgroup -/
namespace Matrix.SpecialLinearGroup
local notation "M₂(" R ")" => Matrix (Fin 2) (Fin 2) R
local notation "SL₂(" R ")" => SpecialLinearGroup (Fin 2) R
section CongruenceSubgroups
variable {R : Type*} [CommRing R]
/-- Principal congruence subgroup $\mathrm{SL}(2, R, (\varpi^m))$, matrices $\equiv I_2$. -/
@[expose] def congruenceSubgroup (ϖ : R) (m : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) R) where
  carrier := {g | ∀ i j, ϖ ^ m ∣ ((g : M₂(R)) - 1) i j}
  one_mem' _ _ := by simp
  mul_mem' {g h} hg hh i j := by
    rw [show (((g * h : SL₂(R)) : M₂(R)) - 1) = ((g : M₂(R)) - 1) * (h : M₂(R)) + ((h : M₂(R)) - 1)
      by simp [sub_mul], Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hg i k) _) (hh i j)
  inv_mem' {g} hg i j := by
    rw [show (((g⁻¹ : SL₂(R)) : M₂(R)) - 1) = -(((g⁻¹ : SL₂(R)) : M₂(R)) * ((g : M₂(R)) - 1)) by
        rw [mul_sub, ← coe_mul, inv_mul_cancel, coe_one, Matrix.mul_one, neg_sub],
      Matrix.neg_apply, Matrix.mul_apply]
    exact dvd_neg.mpr (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hg k j) _)
/-- Defining formula for `Matrix.SpecialLinearGroup.congruenceSubgroup`. -/
theorem congruenceSubgroup_def (ϖ : R) (m : ℕ) :
    (congruenceSubgroup ϖ m : Set (SpecialLinearGroup (Fin 2) R)) =
      {g : SpecialLinearGroup (Fin 2) R |
        ∀ i j, ϖ ^ m ∣ ((g : Matrix (Fin 2) (Fin 2) R) - 1) i j} := rfl
@[simp, grind =] theorem mem_congruenceSubgroup_iff {ϖ : R} {m : ℕ}
    {g : SpecialLinearGroup (Fin 2) R} :
    g ∈ congruenceSubgroup ϖ m ↔ ∀ i j, ϖ ^ m ∣ ((g : Matrix (Fin 2) (Fin 2) R) - 1) i j := Iff.rfl
@[simp] theorem congruenceSubgroup_zero (ϖ : R) : congruenceSubgroup ϖ 0 = ⊤ := by ext g; simp
/-- Principal congruence subgroups decrease with the level exponent. -/
theorem congruenceSubgroup_antitone {ϖ : R} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    congruenceSubgroup ϖ m₂ ≤ congruenceSubgroup ϖ m₁ :=
  fun _ hg i j ↦ dvd_trans (pow_dvd_pow ϖ h) (hg i j)
/-- Principal congruence subgroups are invariant under $\mathrm{GL}(2, R)$-conjugation. -/
theorem conj_gl_mem_congruenceSubgroup {ϖ : R} {m : ℕ} (g : GL (Fin 2) R)
    {h h' : SpecialLinearGroup (Fin 2) R} (hh : h ∈ congruenceSubgroup ϖ m)
    (hh' : (h' : Matrix (Fin 2) (Fin 2) R) = g.1 * (h : Matrix (Fin 2) (Fin 2) R) * g⁻¹.1) :
    h' ∈ congruenceSubgroup ϖ m := fun i j ↦ by
  rw [show (h' : M₂(R)) - 1 = g.1 * ((h : M₂(R)) - 1) * g⁻¹.1 by
    rw [hh', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, g.mul_inv], Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
  rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (hh l k) _
instance congruenceSubgroup_normal (ϖ : R) (m : ℕ) : (congruenceSubgroup ϖ m).Normal where
  conj_mem h hh g := conj_gl_mem_congruenceSubgroup (toGL g) hh (by
    change ((g * h * g⁻¹ : SL₂(R)) : M₂(R)) = (g : M₂(R)) * (h : M₂(R)) * ((g⁻¹ : SL₂(R)) : M₂(R))
    rw [coe_mul, coe_mul])
/-- The signed principal congruence subgroup $\pm\mathrm{SL}(2, R, (\varpi^m))$. -/
@[expose] def congruenceSubgroupWithNeg (ϖ : R) (m : ℕ) :
    Subgroup (SpecialLinearGroup (Fin 2) R) :=
  Subgroup.closure ({-1} : Set (SpecialLinearGroup (Fin 2) R)) ⊔ congruenceSubgroup ϖ m
/-- Defining formula for `Matrix.SpecialLinearGroup.congruenceSubgroupWithNeg`. -/
theorem congruenceSubgroupWithNeg_def (ϖ : R) (m : ℕ) :
    congruenceSubgroupWithNeg ϖ m =
      Subgroup.closure ({-1} : Set (SpecialLinearGroup (Fin 2) R)) ⊔ congruenceSubgroup ϖ m := rfl
@[simp, grind =] theorem mem_congruenceSubgroupWithNeg_iff {ϖ : R} {m : ℕ}
    {g : SpecialLinearGroup (Fin 2) R} :
    g ∈ congruenceSubgroupWithNeg ϖ m ↔
      g ∈ congruenceSubgroup ϖ m ∨ -g ∈ congruenceSubgroup ϖ m := mem_closure_neg_one_sup_iff
@[simp] theorem congruenceSubgroupWithNeg_zero (ϖ : R) :
    congruenceSubgroupWithNeg ϖ 0 = ⊤ := by ext g; simp
theorem congruenceSubgroup_le_congruenceSubgroupWithNeg (ϖ : R) (m : ℕ) :
    congruenceSubgroup ϖ m ≤ congruenceSubgroupWithNeg ϖ m := le_sup_right
theorem neg_one_mem_congruenceSubgroupWithNeg (ϖ : R) (m : ℕ) :
    (-1 : SpecialLinearGroup (Fin 2) R) ∈ congruenceSubgroupWithNeg ϖ m :=
  mem_congruenceSubgroupWithNeg_iff.mpr (Or.inr (by simp))
theorem congruenceSubgroupWithNeg_antitone {ϖ : R} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    congruenceSubgroupWithNeg ϖ m₂ ≤ congruenceSubgroupWithNeg ϖ m₁ :=
  sup_le_sup_left (congruenceSubgroup_antitone h) _
/-- Over a domain with irreducible $\varpi$ and $\varpi^e \sim 2$,
$-1 \in \mathrm{SL}(2, R, (\varpi^m)) \iff m \le e$. -/
theorem neg_one_mem_congruenceSubgroup_iff [IsDomain R] {ϖ : R} (hϖ : Irreducible ϖ)
    {e m : ℕ} (h2 : Associated (ϖ ^ e) (2 : R)) :
    (-1 : SpecialLinearGroup (Fin 2) R) ∈ congruenceSubgroup ϖ m ↔ m ≤ e := by
  rw [mem_congruenceSubgroup_iff]; refine ⟨fun h ↦ ?_, fun hle i j ↦ ?_⟩
  · have h00 := h 0 0
    simp only [coe_neg, coe_one, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    rw [show (-1 : R) - 1 = -2 by ring, dvd_neg] at h00; exact (pow_dvd_of_associated hϖ h2).mp h00
  · by_cases hij : i = j
    · subst hij; simp only [coe_neg, coe_one, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.one_apply_eq, show (-1 : R) - 1 = -2 by ring]
      exact dvd_neg.mpr ((pow_dvd_of_associated hϖ h2).mpr hle)
    · simp [Matrix.one_apply_ne hij]
/-- When $m \le e$, the signed and unsigned principal congruence subgroups coincide. -/
theorem congruenceSubgroupWithNeg_eq_congruenceSubgroup_of_le [IsDomain R] {ϖ : R}
    (hϖ : Irreducible ϖ) {e m : ℕ} (h2 : Associated (ϖ ^ e) (2 : R)) (hle : m ≤ e) :
    congruenceSubgroupWithNeg ϖ m = congruenceSubgroup ϖ m := by
  rw [congruenceSubgroupWithNeg_def, sup_eq_right, Subgroup.closure_le, Set.singleton_subset_iff]
  exact (neg_one_mem_congruenceSubgroup_iff hϖ h2).mpr hle
end CongruenceSubgroups

/-- The upper-triangular unipotent subgroup $U(R) \le \mathrm{SL}(2, R)$. -/
@[expose] def upperUnipotent (R : Type*) [CommRing R] :
    Subgroup (SpecialLinearGroup (Fin 2) R) where
  carrier := {g | g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1}
  one_mem' := by simp
  mul_mem' {_ _} hg hh := ⟨by simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hh.1,
    hh.2.1], by simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg.2.1, hg.2.2, hh.2.1],
    by simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg.2.1, hg.2.2, hh.2.2]⟩
  inv_mem' {_} hg := by refine ⟨?_, ?_, ?_⟩ <;> simp [hg.1, hg.2.1, hg.2.2]
/-- Defining formula for `Matrix.SpecialLinearGroup.upperUnipotent`. -/
theorem upperUnipotent_def (R : Type*) [CommRing R] :
    (upperUnipotent R : Set (SpecialLinearGroup (Fin 2) R)) =
      {g | g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1} := rfl
@[simp, grind =] theorem mem_upperUnipotent_iff {R : Type*} [CommRing R]
    {g : SpecialLinearGroup (Fin 2) R} :
    g ∈ upperUnipotent R ↔ g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1 := Iff.rfl

/-! ### Part 3: The Trace Condition $(\mathrm{T}_n)$ and Congruence Trace Bounds -/
section TraceCondition
variable {R : Type*} [CommRing R]
/-- A subgroup $H \le \mathrm{SL}(2, R)$ satisfies $(\mathrm{T}_n)$ relative to $\varpi$ if every
$h \in H$ has $\varpi^{2n} \mid (\mathrm{tr}\,h - 2\varepsilon)$ for some $\varepsilon = \pm 1$. -/
@[expose] def HasTraceCondition (H : Subgroup (SpecialLinearGroup (Fin 2) R)) (ϖ : R)
    (n : ℕ) : Prop :=
  ∀ h ∈ H, ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
    ϖ ^ (2 * n) ∣ (Matrix.trace (h : Matrix (Fin 2) (Fin 2) R) - 2 * ε)
/-- Defining formula for `Matrix.SpecialLinearGroup.HasTraceCondition`. -/
theorem hasTraceCondition_def (H : Subgroup (SpecialLinearGroup (Fin 2) R)) (ϖ : R) (n : ℕ) :
    HasTraceCondition H ϖ n ↔
      ∀ h ∈ H, ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
        ϖ ^ (2 * n) ∣ (Matrix.trace (h : Matrix (Fin 2) (Fin 2) R) - 2 * ε) := Iff.rfl
/-- The trace condition passes to subgroups. -/
theorem HasTraceCondition.mono {H₁ H₂ : Subgroup (SpecialLinearGroup (Fin 2) R)} {ϖ : R} {n : ℕ}
    (hT : HasTraceCondition H₂ ϖ n) (hle : H₁ ≤ H₂) : HasTraceCondition H₁ ϖ n :=
  fun h hh ↦ hT h (hle hh)
/-- The trace condition passes to smaller levels. -/
theorem HasTraceCondition.of_le {H : Subgroup (SpecialLinearGroup (Fin 2) R)} {ϖ : R} {m n : ℕ}
    (hT : HasTraceCondition H ϖ n) (hle : m ≤ n) : HasTraceCondition H ϖ m := fun h hh ↦
  let ⟨ε, hε, hd⟩ := hT h hh; ⟨ε, hε, dvd_trans (pow_dvd_pow ϖ (Nat.mul_le_mul_left 2 hle)) hd⟩
/-- Every subgroup satisfies the level-$0$ trace condition $(\mathrm{T}_0)$. -/
theorem hasTraceCondition_zero (H : Subgroup (SpecialLinearGroup (Fin 2) R)) (ϖ : R) :
    HasTraceCondition H ϖ 0 := fun _ _ ↦ ⟨1, Or.inl rfl, by simp⟩
/-- A subgroup $H$ satisfies $(\mathrm{T}_n)$ if and only if $\{\pm 1\} H$ does. -/
theorem hasTraceCondition_sup_neg_one_iff (H : Subgroup (SpecialLinearGroup (Fin 2) R)) (ϖ : R)
    (n : ℕ) :
    HasTraceCondition (Subgroup.closure ({-1} : Set (SpecialLinearGroup (Fin 2) R)) ⊔ H) ϖ n ↔
      HasTraceCondition H ϖ n := by
  refine ⟨fun hT ↦ hT.mono le_sup_right, fun hT h hh ↦
    (mem_closure_neg_one_sup_iff.mp hh).elim (hT h) fun hh' ↦ ?_⟩
  obtain ⟨ε, hε, hdvd⟩ := hT (-h) hh'
  refine ⟨-ε, hε.symm.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]), ?_⟩
  rw [show Matrix.trace (h : M₂(R)) - 2 * (-ε) =
      -(Matrix.trace ((-h : SL₂(R)) : M₂(R)) - 2 * ε) by simp [Matrix.trace_neg]; ring]
  exact dvd_neg.mpr hdvd
/-- The trace condition is invariant under $\mathrm{GL}(2, F)$-conjugation. -/
theorem HasTraceCondition.of_gl_conj {F : Type*} [Field F] [Algebra R F] [FaithfulSMul R F]
    {H H' : Subgroup (SpecialLinearGroup (Fin 2) R)} {ϖ : R} {n : ℕ}
    (hT : HasTraceCondition H ϖ n) (α : GL (Fin 2) F)
    (hconj : ∀ k ∈ H', ∃ h ∈ H, α * mapGL F h * α⁻¹ = mapGL F k) :
    HasTraceCondition H' ϖ n := fun k hk ↦ by
  obtain ⟨h, hh, hEq⟩ := hconj k hk; rw [← trace_eq_of_gl_conj hEq]; exact hT h hh
/-- Every $g \in \mathrm{SL}(2, R, (\varpi^m))$ satisfies $\varpi^{2m} \mid \mathrm{tr}\,g - 2$. -/
theorem pow_two_mul_dvd_trace_sub_two_of_mem_congruenceSubgroup {ϖ : R} {m : ℕ}
    {g : SpecialLinearGroup (Fin 2) R} (hg : g ∈ congruenceSubgroup ϖ m) :
    ϖ ^ (2 * m) ∣ (Matrix.trace (g : Matrix (Fin 2) (Fin 2) R) - 2) := by
  choose X hX using hg; have hgEq : (g : M₂(R)) = 1 + ϖ ^ m • Matrix.of X := by
    ext i j; have hij := hX i j; simp only [Matrix.sub_apply] at hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination hij
  have hdet : (1 + ϖ ^ m • Matrix.of X).det = 1 := hgEq ▸ g.prop
  rw [det_one_add_smul_fin_two] at hdet
  rw [show Matrix.trace (g : M₂(R)) - 2 = -(ϖ ^ (2 * m) * (Matrix.of X).det) by
    rw [show Matrix.trace (g : M₂(R)) = 2 + ϖ ^ m * (Matrix.of X).trace by
        rw [hgEq, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; simp [Matrix.trace_fin_two],
      pow_mul, sq]; linear_combination hdet]
  exact dvd_neg.mpr (dvd_mul_right _ _)
/-- Every $g \in \pm\mathrm{SL}(2, R, (\varpi^m))$ has
$\varpi^{2m} \mid (\mathrm{tr}\,g - 2\varepsilon)$ for some $\varepsilon = \pm 1$. -/
theorem trace_sub_two_mul_mem_pow_of_mem_congruenceSubgroupWithNeg {ϖ : R} {m : ℕ}
    {g : SpecialLinearGroup (Fin 2) R} (hg : g ∈ congruenceSubgroupWithNeg ϖ m) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      ϖ ^ (2 * m) ∣ (Matrix.trace (g : Matrix (Fin 2) (Fin 2) R) - 2 * ε) := by
  rcases mem_congruenceSubgroupWithNeg_iff.mp hg with hg' | hg'
  · exact ⟨1, Or.inl rfl,
      by simpa using pow_two_mul_dvd_trace_sub_two_of_mem_congruenceSubgroup hg'⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [show Matrix.trace (g : M₂(R)) - 2 * (-1) =
        -(Matrix.trace ((-g : SL₂(R)) : M₂(R)) - 2) by simp [Matrix.trace_neg]; ring]
    exact dvd_neg.mpr (pow_two_mul_dvd_trace_sub_two_of_mem_congruenceSubgroup hg')
/-- Every signed principal congruence subgroup $\pm\mathrm{SL}(2, R, (\varpi^m))$ satisfies
$(\mathrm{T}_m)$. -/
theorem hasTraceCondition_congruenceSubgroupWithNeg (ϖ : R) (m : ℕ) :
    HasTraceCondition (congruenceSubgroupWithNeg ϖ m) ϖ m :=
  fun _ hg ↦ trace_sub_two_mul_mem_pow_of_mem_congruenceSubgroupWithNeg hg
/-- When $2 \in R^\times$ and $\varpi$ is prime in a domain $R$, $(\mathrm{T}_n)$ is equivalent
to $\varpi^{2n} \mid (\mathrm{tr}(h)^2 - 4)$ for all $h \in H$. -/
theorem hasTraceCondition_iff_trace_sq_sub_four [IsDomain R] {ϖ : R} (hϖ : Prime ϖ)
    (h2 : IsUnit (2 : R)) (H : Subgroup (SpecialLinearGroup (Fin 2) R)) (n : ℕ) :
    HasTraceCondition H ϖ n ↔
      ∀ h ∈ H, ϖ ^ (2 * n) ∣ (Matrix.trace (h : Matrix (Fin 2) (Fin 2) R) ^ 2 - 4) := by
  refine ⟨fun hT h hh ↦ ?_, fun hSq h hh ↦ ?_⟩
  · obtain ⟨ε, rfl | rfl, hdvd⟩ := hT h hh
    · convert dvd_mul_of_dvd_left hdvd (Matrix.trace (h : M₂(R)) + 2) using 1; ring
    · convert dvd_mul_of_dvd_left hdvd (Matrix.trace (h : M₂(R)) - 2) using 1; ring
  · set t := Matrix.trace (h : M₂(R)); have hfac : ϖ ^ (2 * n) ∣ (t - 2) * (t + 2) := by
      simpa [show (t - 2) * (t + 2) = t ^ 2 - 4 by ring] using hSq h hh
    by_cases h1 : ϖ ∣ (t - 2)
    · have hnot : ¬ ϖ ∣ (t + 2) := fun h2' ↦ hϖ.not_isUnit <| isUnit_of_dvd_unit
        (by simpa [show (t + 2) - (t - 2) = 4 by ring] using dvd_sub h2' h1)
        (by rw [show (4 : R) = 2 * 2 by ring]; exact h2.mul h2)
      exact ⟨1, Or.inl rfl, by
        simpa [t] using prime_pow_dvd_mul_left_of_not_dvd hϖ hnot (2 * n)
          (mul_comm (t - 2) (t + 2) ▸ hfac)⟩
    · exact ⟨-1, Or.inr rfl, by
        simpa [t, show t - 2 * (-1) = t + 2 by ring] using
          prime_pow_dvd_mul_left_of_not_dvd hϖ h1 (2 * n) hfac⟩
end TraceCondition

/-! ### Part 4: Finite-Field Sylow, Nilpotent Subgroups, and Congruence Lie Homomorphism -/
section PreliminaryLemmas
private lemma one_add_pow_of_sq_eq_zero {R : Type*} [Ring R] {N : R} (hN : N ^ 2 = 0) (m : ℕ) :
    (1 + N) ^ m = 1 + (m : R) * N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, mul_assoc, ← sq, hN, mul_zero, add_zero,
      Nat.cast_succ, add_mul, one_mul, add_assoc]
private def upperUnipotentMulEquiv (k : Type*) [CommRing k] :
    upperUnipotent k ≃* Multiplicative k where
  toFun g := Multiplicative.ofAdd (g.1 0 1)
  invFun t :=
    ⟨(⟨mat2 1 (Multiplicative.toAdd t) 0 1, by simp [det_mat2]⟩ : SL₂(k)), ⟨rfl, rfl, rfl⟩⟩
  left_inv g := Subtype.ext <| Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g.2.1, g.2.2.1, g.2.2.2]
  right_inv _ := by simp
  map_mul' g h := by
    simp only [Subgroup.coe_mul, coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      g.2.1, h.2.2.2, one_mul, mul_one, ← ofAdd_add, add_comm]
private lemma card_SL2_field (k : Type*) [Field k] [Finite k] :
    Nat.card SL₂(k) = Nat.card k * (Nat.card k ^ 2 - 1) := by
  classical let _ : Fintype k := Fintype.ofFinite k; rw [Matrix.card_SL_field, Fin.prod_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Nat.card_eq_fintype_card]
  set q := Fintype.card k; rw [show (q ^ 2 - 1) * (q ^ 2 - q) = q * (q ^ 2 - 1) * (q - 1) by
      rw [show q ^ 2 - q = q * (q - 1) by rw [Nat.mul_sub_left_distrib, mul_one, sq]]; ring,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt Fintype.one_lt_card)]
private lemma pow_char_mem_neg_one_of_trace_pm_two {k : Type*} [Field k] {p : ℕ}
    (hp : (p : k) = 0) {x : SL₂(k)}
    (htr : Matrix.trace (x : M₂(k)) = 2 ∨ Matrix.trace (x : M₂(k)) = -2) :
    x ^ p ∈ Subgroup.closure ({-1} : Set SL₂(k)) := by
  have hpow1 (y : SL₂(k)) (h2 : Matrix.trace (y : M₂(k)) = 2) : y ^ p = 1 := by
    have hN2 : ((y : M₂(k)) - 1) ^ 2 = 0 := by
      have hchy := sq_sub_trace_mul_add_det_eq_zero (y : M₂(k))
      rw [det_coe, h2, two_smul, one_smul] at hchy
      rw [sq, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, ← sq]
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hchy
    apply Subtype.ext
    rw [coe_pow, show (y : M₂(k)) = 1 + ((y : M₂(k)) - 1) by simp, one_add_pow_of_sq_eq_zero hN2,
      show (p : M₂(k)) = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.natCast_apply,
        hp], zero_mul, add_zero, coe_one]
  rcases htr with h2 | hm2
  · rw [hpow1 x h2]; exact Subgroup.one_mem _
  · have hmul : (-1 : SL₂(k)) ^ p * x ^ p = 1 := by
      rw [← (show Commute (-1 : SL₂(k)) x by simp [Commute, SemiconjBy]).mul_pow]
      simpa using hpow1 (-x) (by simp [Matrix.trace_neg, hm2])
    have hsq : (-1 : SL₂(k)) ^ p * (-1 : SL₂(k)) ^ p = 1 := by rw [← (Commute.refl _).mul_pow]; simp
    rw [show x ^ p = (-1) ^ p by calc x ^ p = ((-1) ^ p * (-1) ^ p) * x ^ p := by rw [hsq, one_mul]
      _ = (-1) ^ p := by rw [mul_assoc, hmul, mul_one]]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) p
private lemma exists_pSubgroup_sup_neg_one {k : Type*} [Field k] [Finite k] {p : ℕ}
    [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) (P : Subgroup SL₂(k))
    (hZle : Subgroup.closure ({-1} : Set SL₂(k)) ≤ P)
    (hpow : ∀ x ∈ P, x ^ p ∈ Subgroup.closure ({-1} : Set SL₂(k))) :
    ∃ S : Subgroup SL₂(k), IsPGroup p S ∧ P = Subgroup.closure ({-1} : Set SL₂(k)) ⊔ S := by
  classical have hp : p.Prime := Fact.out; let Z : Subgroup SL₂(k) := Subgroup.closure {-1}
  have hnormZ : Z.Normal := ⟨fun z hz g ↦ by
    rcases mem_closure_neg_one_sup_iff.mp (Subgroup.mem_sup_left hz : z ∈ Z ⊔ ⊥) with h1 | hm1
    · rw [show z = 1 by simpa using h1, mul_one, mul_inv_cancel]; exact Z.one_mem
    · rw [show z = -1 from neg_eq_iff_eq_neg.mp (by simpa using hm1),
        show g * -1 * g⁻¹ = -1 by simp [mul_neg, neg_mul]]
      exact Subgroup.subset_closure (Set.mem_singleton _)⟩
  have _ : (Z.subgroupOf P).Normal := ⟨fun z hz y ↦ hnormZ.conj_mem z.1 hz y.1⟩
  obtain ⟨r, hr⟩ := (IsPGroup.iff_card (p := p)).mp <| isPGroup_iff_pow_pow_eq_one.mpr fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Z.subgroupOf P) q
    exact ⟨1, by rw [pow_one, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
                 exact hpow x.1 x.2⟩
  have hm1ne : (-1 : SL₂(k)) ≠ 1 := fun h ↦ hp2 <| (Nat.prime_dvd_prime_iff_eq hp
    Nat.prime_two).mp <| (CharP.cast_eq_zero_iff k p 2).mp <| by
      have h00 : (-1 : k) = 1 := by simpa using congrArg (fun M : SL₂(k) ↦ M 0 0) h
      linear_combination -h00
  have hZcard : Nat.card Z = 2 := by
    have hset : (Z : Set SL₂(k)) = {1, -1} := by
      ext x; rw [SetLike.mem_coe, show x ∈ Z ↔ x ∈ Z ⊔ (⊥ : Subgroup SL₂(k)) by simp,
        mem_closure_neg_one_sup_iff]; simp [neg_eq_iff_eq_neg]
    rw [show Nat.card Z = Nat.card (Z : Set SL₂(k)) from rfl, hset, Nat.card_coe_set_eq,
      Set.ncard_pair hm1ne.symm]
  have hPcard : Nat.card P = 2 * p ^ r := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf P), hr,
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZle).toEquiv).trans hZcard, mul_comm]
  let S₀ : Sylow p P := Sylow.nonempty.some; let S : Subgroup SL₂(k) := S₀.1.map P.subtype
  have hScard : Nat.card S = p ^ r := by
    rw [Subgroup.card_map_of_injective P.subtype_injective, S₀.card_eq_multiplicity, hPcard,
      Nat.factorization_mul (by norm_num) (pow_ne_zero r hp.ne_zero), Finsupp.add_apply,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd
        (fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)), zero_add]
  have hdisj : Disjoint Z S := by
    rw [Subgroup.disjoint_def]; intro x hxZ hxS
    rcases mem_closure_neg_one_sup_iff.mp (Subgroup.mem_sup_left hxZ : x ∈ Z ⊔ ⊥) with h1 | hm1
    · simpa using h1
    · exfalso; have hx : x = -1 := neg_eq_iff_eq_neg.mp (by simpa using hm1)
      have hord : orderOf (-1 : SL₂(k)) = 2 := (orderOf_eq_iff (by norm_num)).mpr
        ⟨by simp, fun m hm _ ↦ by rw [show m = 1 by omega]; simpa using hm1ne⟩
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow
        (by rw [← hord, ← hScard]; exact Subgroup.orderOf_dvd_natCard S (hx ▸ hxS)))).symm
  have hZScard : Nat.card (Z ⊔ S : Subgroup _) = 2 * p ^ r := by
    have hbij : Function.Bijective (fun ab : Z × S ↦
        (⟨ab.1.1 * ab.2.1, Subgroup.mul_mem_sup ab.1.2 ab.2.2⟩ : (Z ⊔ S : Subgroup _))) :=
      ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq ↦ by
        have hmulEq : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val hEq
        have hinv : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
          rw [show a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ by group, hmulEq]; group
        have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp (Subgroup.disjoint_def.mp hdisj
          (Z.mul_mem (Z.inv_mem a₂.2) a₁.2) (hinv ▸ S.mul_mem b₂.2 (S.inv_mem b₁.2)))).symm
        subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmulEq)),
      fun ⟨x, hx⟩ ↦ (mem_closure_neg_one_sup_iff.mp hx).elim
        (fun hxS ↦ ⟨⟨⟨1, Z.one_mem⟩, ⟨x, hxS⟩⟩, Subtype.ext (one_mul x)⟩)
        (fun hnxS ↦ ⟨⟨⟨-1, Subgroup.subset_closure (Set.mem_singleton _)⟩, ⟨-x, hnxS⟩⟩,
          Subtype.ext (by simp)⟩)⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod, hZcard, hScard]
  exact ⟨S, S₀.isPGroup.map P.subtype, (Subgroup.eq_of_le_of_card_ge
    (sup_le hZle (Subgroup.map_subtype_le _)) (by rw [hPcard, hZScard])).symm⟩
private lemma exists_conj_upperUnipotent_of_isPGroup {k : Type*} [Field k] [Finite k] {p : ℕ}
    [Fact p.Prime] [CharP k p] (S : Subgroup SL₂(k)) (hSpg : IsPGroup p S) :
    ∃ g₀ : SL₂(k), ∀ s ∈ S, g₀ * s * g₀⁻¹ ∈ upperUnipotent k := by
  classical let _ : Fintype k := Fintype.ofFinite k; have hp : p.Prime := Fact.out
  obtain ⟨n, _, hcardk⟩ := FiniteField.card k p; obtain ⟨Q, hSQ⟩ := hSpg.exists_le_sylow
  have hkcard : Nat.card k = p ^ (n : ℕ) := Nat.card_eq_fintype_card.trans hcardk
  have hUcard : Nat.card (upperUnipotent k) = p ^ (n : ℕ) := by
    rw [Nat.card_congr (upperUnipotentMulEquiv k).toEquiv, Nat.card_congr Multiplicative.toAdd,
      hkcard]
  have hUindex : ¬ p ∣ (upperUnipotent k).index := fun hdvd ↦ by
    have hlag := Subgroup.index_mul_card (upperUnipotent k)
    rw [card_SL2_field k, hkcard, hUcard] at hlag
    have hidx : (upperUnipotent k).index = (p ^ (n : ℕ)) ^ 2 - 1 :=
      mul_right_cancel₀ (pow_ne_zero (n : ℕ) hp.ne_zero) (by rw [hlag, mul_comm])
    rw [hidx] at hdvd
    have hsub := Nat.dvd_sub (dvd_trans (dvd_pow_self p n.pos.ne')
      (dvd_pow_self _ (by norm_num : 2 ≠ 0))) hdvd
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hp.pos))] at hsub
    exact hp.not_dvd_one hsub
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq SL₂(k) Q ((IsPGroup.of_card hUcard).toSylow hUindex)
  refine ⟨g₀, fun s hs ↦ ?_⟩
  have hmem : g₀ * s * g₀⁻¹ ∈ (g₀ • Q : Sylow p SL₂(k)) := ⟨s, hSQ hs, rfl⟩
  rw [hg₀] at hmem; exact hmem
private lemma isPGroup_of_char_two {k : Type*} [Field k] {p : ℕ} [CharP k p] (hp2 : p = 2)
    (P : Subgroup SL₂(k)) (hpow : ∀ x ∈ P, x ^ p ∈ Subgroup.closure ({-1} : Set SL₂(k))) :
    IsPGroup p P := by
  have hm1 : (-1 : k) = 1 := by
    have h2k : (2 : k) = 0 := by simpa [hp2] using CharP.cast_eq_zero k p
    linear_combination -h2k
  have hZbot : Subgroup.closure ({-1} : Set SL₂(k)) = ⊥ := by
    rw [eq_bot_iff, Subgroup.closure_le, Set.singleton_subset_iff,
      show (-1 : SL₂(k)) = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [hm1]]
    exact Subgroup.one_mem ⊥
  exact isPGroup_iff_pow_pow_eq_one.mpr fun x ↦
    ⟨1, Subtype.ext (by rw [pow_one]; simpa [hZbot] using hpow x.1 x.2)⟩
private lemma exists_conj_upperUnipotent_of_trace_eq_aux {k : Type*} [Field k] [Finite k] {p : ℕ}
    [Fact p.Prime] [CharP k p] (G : Subgroup SL₂(k))
    (htr : ∀ g ∈ G, Matrix.trace (g : M₂(k)) = 2 ∨ Matrix.trace (g : M₂(k)) = -2) :
    ∃ g₀ : SL₂(k), ∀ g ∈ G,
      g₀ * g * g₀⁻¹ ∈ Subgroup.closure ({-1} : Set SL₂(k)) ⊔ upperUnipotent k := by
  let P : Subgroup SL₂(k) := Subgroup.closure ({-1} : Set SL₂(k)) ⊔ G
  have hpow_mem_Z : ∀ x ∈ P, x ^ p ∈ Subgroup.closure ({-1} : Set SL₂(k)) := fun x hx ↦
    pow_char_mem_neg_one_of_trace_pm_two (CharP.cast_eq_zero k p) (by
      rcases mem_closure_neg_one_sup_iff.mp hx with hx' | hx'
      · exact htr x hx'
      · rcases htr (-x) hx' with h | h <;> rw [coe_neg, Matrix.trace_neg] at h
        · right; linear_combination -h
        · left; linear_combination -h)
  obtain ⟨S, hSpg, hPeq⟩ : ∃ S : Subgroup SL₂(k), IsPGroup p S ∧
      P = Subgroup.closure ({-1} : Set SL₂(k)) ⊔ S :=
    if hp2 : p = 2 then
      ⟨P, isPGroup_of_char_two hp2 P hpow_mem_Z, (sup_eq_right.mpr le_sup_left).symm⟩
    else exists_pSubgroup_sup_neg_one hp2 P le_sup_left hpow_mem_Z
  obtain ⟨g₀, hg₀⟩ := exists_conj_upperUnipotent_of_isPGroup S hSpg; refine ⟨g₀, fun g hg ↦ ?_⟩
  have hgP : g ∈ Subgroup.closure ({-1} : Set SL₂(k)) ⊔ S := hPeq ▸ Subgroup.mem_sup_right hg
  exact (mem_closure_neg_one_sup_iff.mp hgP).elim (fun h ↦ Subgroup.mem_sup_right (hg₀ g h))
    fun h ↦ mem_closure_neg_one_sup_iff.mpr <| Or.inr (by simpa [mul_neg, neg_mul] using hg₀ (-g) h)
/-- Over a finite field $k$, every subgroup $G \le \mathrm{SL}(2, k)$ whose elements all have trace
$2$ or $-2$ is $\mathrm{SL}(2, k)$-conjugate into $\{\pm 1\} \cdot U(k)$. -/
theorem exists_conj_upperUnipotent_of_trace_eq {k : Type*} [Field k] [Finite k]
    (G : Subgroup (SpecialLinearGroup (Fin 2) k))
    (htr : ∀ g ∈ G, Matrix.trace (g : Matrix (Fin 2) (Fin 2) k) = 2 ∨
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) k) = -2) :
    ∃ g₀ : SpecialLinearGroup (Fin 2) k, ∀ g ∈ G, g₀ * g * g₀⁻¹ ∈
      Subgroup.closure ({-1} : Set (SpecialLinearGroup (Fin 2) k)) ⊔ upperUnipotent k := by
  obtain ⟨p, hpChar⟩ := CharP.exists k; have hp_ne : p ≠ 0 := fun h0 ↦ by
    have _ : CharP k 0 := h0 ▸ hpChar; have _ : CharZero k := CharP.charP_to_charZero k
    exact not_finite_iff_infinite.mpr
      (Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective) ‹Finite k›
  have _ : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp_ne⟩
  exact exists_conj_upperUnipotent_of_trace_eq_aux G htr
/-- Over any field $k$, every additive subgroup $V \subseteq \mathfrak{sl}_2(k)$ of nilpotent
matrices is $\mathrm{SL}(2, k)$-conjugate into strictly upper-triangular matrices. -/
theorem exists_conj_strictUpper_of_nilpotent {k : Type*} [Field k]
    (V : AddSubgroup (Matrix (Fin 2) (Fin 2) k))
    (htr : ∀ X ∈ V, X.trace = 0) (hnil : ∀ X ∈ V, IsNilpotent X) :
    ∃ g₀ : SpecialLinearGroup (Fin 2) k, ∀ X ∈ V,
      let Y := (g₀ : Matrix (Fin 2) (Fin 2) k) * X *
        ((g₀⁻¹ : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
      Y 0 0 = 0 ∧ Y 1 0 = 0 ∧ Y 1 1 = 0 := by
  have hdet_zero (X : M₂(k)) (hX : X ∈ V) : X.det = 0 :=
    let ⟨_, hm⟩ := hnil X hX; eq_zero_of_pow_eq_zero (by rw [← Matrix.det_pow, hm, Matrix.det_zero])
  by_cases hV : ∀ X ∈ V, X = 0
  · exact ⟨1, fun X hX ↦ by simp [hV X hX]⟩
  · push Not at hV; obtain ⟨X₀, hX₀V, hX₀ne⟩ := hV
    have htr₀ : X₀ 0 0 + X₀ 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr X₀ hX₀V
    have hdet₀ : X₀ 0 0 * X₀ 1 1 - X₀ 0 1 * X₀ 1 0 = 0 := by
      simpa [Matrix.det_fin_two] using hdet_zero X₀ hX₀V
    have hconj₀ : ∃ g₀ : SL₂(k), ∃ b : k, b ≠ 0 ∧
        (g₀ : M₂(k)) * X₀ * ((g₀⁻¹ : SL₂(k)) : M₂(k)) = mat2 0 b 0 0 := by
      by_cases hc : X₀ 1 0 = 0
      · have ha : X₀ 0 0 = 0 := mul_self_eq_zero.mp (by
          linear_combination -hdet₀ + X₀ 0 0 * htr₀ - X₀ 0 1 * hc)
        have hd : X₀ 1 1 = 0 := by linear_combination htr₀ - ha
        exact ⟨1, X₀ 0 1, fun hb0 ↦ hX₀ne (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [ha, hb0, hc, hd]), by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]⟩
      · let g₀ : SL₂(k) :=
          ⟨mat2 0 (X₀ 1 0)⁻¹ (-(X₀ 1 0)) (X₀ 0 0), by rw [det_mat2]; field_simp; ring⟩
        refine ⟨g₀, -(X₀ 1 0)⁻¹, neg_ne_zero.mpr (inv_ne_zero hc), ?_⟩
        have hbc : X₀ 0 1 * X₀ 1 0 = -(X₀ 0 0 * X₀ 0 0) := by
          linear_combination -hdet₀ + X₀ 0 0 * htr₀
        rw [show ((g₀⁻¹ : SL₂(k)) : M₂(k)) = mat2 (X₀ 0 0) (-(X₀ 1 0)⁻¹) (X₀ 1 0) 0 by
            rw [coe_inv, Matrix.adjugate_fin_two]
            ext i j; fin_cases i <;> fin_cases j <;> simp [g₀],
          show (g₀ : M₂(k)) = mat2 0 (X₀ 1 0)⁻¹ (-(X₀ 1 0)) (X₀ 0 0) from rfl,
          show X₀ = mat2 (X₀ 0 0) (X₀ 0 1) (X₀ 1 0) (-(X₀ 0 0)) by
            ext i j; fin_cases i <;> fin_cases j <;> simp; linear_combination htr₀,
          mat2_mul, mat2_mul]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, mat2_00, mat2_01, mat2_10, mat2_11]
        · field_simp; ring
        · field_simp; ring
        · linear_combination -X₀ 1 0 * hbc
        · ring
    obtain ⟨g₀, b, hb, hX₀'⟩ := hconj₀; refine ⟨g₀, fun X hX ↦ ?_⟩
    set Y := (g₀ : M₂(k)) * X * ((g₀⁻¹ : SL₂(k)) : M₂(k))
    have hcd (Z : M₂(k)) : ((g₀ : M₂(k)) * Z * ((g₀⁻¹ : SL₂(k)) : M₂(k))).det = Z.det := by
      rw [Matrix.det_mul, Matrix.det_mul, det_coe, det_coe, one_mul, mul_one]
    have hYtr : Y.trace = 0 := by
      rw [Matrix.trace_mul_cycle, ← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mul]
      exact htr X hX
    have hYdet : Y.det = 0 := (hcd X).trans (hdet_zero X hX)
    have hsum_det : (mat2 0 b 0 0 + Y).det = 0 := by
      rw [← hX₀', show _ + Y = (g₀ : M₂(k)) * (X₀ + X) * ((g₀⁻¹ : SL₂(k)) : M₂(k)) by
        simp [Y, Matrix.mul_add, Matrix.add_mul], hcd]; exact hdet_zero _ (V.add_mem hX₀V hX)
    rw [Matrix.det_add_eq, det_mat2, hYdet] at hsum_det
    have h10 : Y 1 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (by
      rw [show (mat2 0 b 0 0).adjugate = mat2 0 (-b) 0 0 by
            rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp,
        show Y = mat2 (Y 0 0) (Y 0 1) (Y 1 0) (Y 1 1) by
          ext i j; fin_cases i <;> fin_cases j <;> rfl,
        mat2_mul, trace_mat2] at hsum_det; linear_combination hsum_det))).resolve_left hb
    have h00 : Y 0 0 = 0 := by
      rw [Matrix.trace_fin_two] at hYtr; rw [Matrix.det_fin_two, h10] at hYdet
      exact mul_self_eq_zero.mp (by linear_combination -hYdet + Y 0 0 * hYtr)
    exact ⟨h00, h10, by rw [Matrix.trace_fin_two, h00, zero_add] at hYtr; exact hYtr⟩

section LieAlgebra
variable {R : Type*} [CommRing R]
/-- For $h \in \mathrm{SL}(2, R, (\varpi^m))$, the matrix $X_h$ with $h = I_2 + \varpi^m X_h$. -/
noncomputable def congruenceMatrix (ϖ : R) (m : ℕ) (h : congruenceSubgroup ϖ m) :
    Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ Classical.choose (h.2 i j)
/-- Fundamental expansion $h = I_2 + \varpi^m X_h$. -/
theorem one_add_pow_smul_congruenceMatrix (ϖ : R) (m : ℕ) (h : congruenceSubgroup ϖ m) :
    (h.1 : Matrix (Fin 2) (Fin 2) R) = 1 + ϖ ^ m • congruenceMatrix ϖ m h := by
  ext i j; have hspec := Classical.choose_spec (h.2 i j)
  change (h.1 : M₂(R)) i j = (1 : M₂(R)) i j + ϖ ^ m * Classical.choose (h.2 i j)
  change (h.1 : M₂(R)) i j - (1 : M₂(R)) i j = ϖ ^ m * Classical.choose (h.2 i j) at hspec
  linear_combination hspec
/-- Uniqueness of the expansion $h = I_2 + \varpi^m X$ when $\varpi \ne 0$ in a domain. -/
theorem congruenceMatrix_unique [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) {m : ℕ}
    (h : congruenceSubgroup ϖ m) {X : Matrix (Fin 2) (Fin 2) R}
    (hX : (h.1 : Matrix (Fin 2) (Fin 2) R) = 1 + ϖ ^ m • X) : congruenceMatrix ϖ m h = X := by
  ext i j
  have hij := congrFun (congrFun ((one_add_pow_smul_congruenceMatrix ϖ m h).symm.trans hX) i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ (pow_ne_zero m hϖ) (add_left_cancel hij)
@[simp] theorem congruenceMatrix_one [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) (m : ℕ) :
    congruenceMatrix ϖ m 1 = 0 := congruenceMatrix_unique hϖ 1 (by simp)
/-- For $h = 1 + \varpi^m X_h$, we have $\mathrm{tr}\,X_h = -\varpi^m \det X_h$. -/
theorem trace_congruenceMatrix [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) {m : ℕ}
    (h : congruenceSubgroup ϖ m) :
    (congruenceMatrix ϖ m h).trace = -(ϖ ^ m * (congruenceMatrix ϖ m h).det) := by
  have hdet : (1 + ϖ ^ m • congruenceMatrix ϖ m h).det = 1 := by
    rw [← one_add_pow_smul_congruenceMatrix, det_coe]
  rw [det_one_add_smul_fin_two] at hdet; apply mul_left_cancel₀ (pow_ne_zero m hϖ)
  linear_combination hdet
/-- For $h = 1 + \varpi^m X_h$, we have $\mathrm{tr}\,h - 2 = -\varpi^{2m} \det X_h$. -/
theorem trace_sub_two_eq_neg_pow_mul_det_congruenceMatrix [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0)
    {m : ℕ} (h : congruenceSubgroup ϖ m) :
    Matrix.trace (h.1 : Matrix (Fin 2) (Fin 2) R) - 2 =
      -(ϖ ^ (2 * m) * (congruenceMatrix ϖ m h).det) := by
  rw [show Matrix.trace (h.1 : M₂(R)) = 2 + ϖ ^ m * (congruenceMatrix ϖ m h).trace by
      rw [one_add_pow_smul_congruenceMatrix, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      simp [Matrix.trace_fin_two],
    trace_congruenceMatrix hϖ h, pow_mul, sq]; ring
/-- Product law $X_{h h'} = X_h + X_{h'} + \varpi^m X_h X_{h'}$. -/
theorem congruenceMatrix_mul [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) {m : ℕ}
    (h₁ h₂ : congruenceSubgroup ϖ m) :
    congruenceMatrix ϖ m (h₁ * h₂) = congruenceMatrix ϖ m h₁ + congruenceMatrix ϖ m h₂ +
        ϖ ^ m • (congruenceMatrix ϖ m h₁ * congruenceMatrix ϖ m h₂) := by
  apply congruenceMatrix_unique hϖ
  rw [Subgroup.coe_mul, coe_mul, one_add_pow_smul_congruenceMatrix ϖ m h₁,
    one_add_pow_smul_congruenceMatrix ϖ m h₂]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_assoc]
/-- Inversion law $X_{h^{-1}} = X_h^\sharp$. -/
theorem congruenceMatrix_inv [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) {m : ℕ}
    (h : congruenceSubgroup ϖ m) :
    congruenceMatrix ϖ m h⁻¹ = (congruenceMatrix ϖ m h).adjugate := by
  apply congruenceMatrix_unique hϖ
  rw [Subgroup.coe_inv, coe_inv, Matrix.adjugate_fin_two_eq_trace_smul_one_sub,
    Matrix.adjugate_fin_two_eq_trace_smul_one_sub, one_add_pow_smul_congruenceMatrix ϖ m h,
    show (1 + ϖ ^ m • congruenceMatrix ϖ m h).trace = 2 + ϖ ^ m * (congruenceMatrix ϖ m h).trace by
      rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; simp [Matrix.trace_fin_two]]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
/-- Conjugation law $X_{g h g^{-1}} = g X_h g^{-1}$ for $g \in \mathrm{GL}(2, R)$. -/
theorem congruenceMatrix_conj_gl [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) {m : ℕ}
    (g : GL (Fin 2) R) (h h' : congruenceSubgroup ϖ m)
    (hh' : (h'.1 : Matrix (Fin 2) (Fin 2) R) = g.1 * (h.1 : Matrix (Fin 2) (Fin 2) R) * g⁻¹.1) :
    congruenceMatrix ϖ m h' = g.1 * congruenceMatrix ϖ m h * g⁻¹.1 := by
  apply congruenceMatrix_unique hϖ
  rw [hh', one_add_pow_smul_congruenceMatrix ϖ m h, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, g.mul_inv, Matrix.mul_smul, Matrix.smul_mul]
/-- The congruence Lie homomorphism $\mathrm{SL}(2, R, \mathfrak{p}^m) \to \mathfrak{sl}_2(k)$
sending $1 + \varpi^m X_h \mapsto \overline{X_h}$ for $m \ge 1$. -/
@[expose] noncomputable def congruenceLieHom [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) (m : ℕ) (hm : 1 ≤ m) :
    congruenceSubgroup ϖ m →*
      Multiplicative (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField R)) where
  toFun h := Multiplicative.ofAdd ((congruenceMatrix ϖ m h).map (IsLocalRing.residue R))
  map_one' := by rw [congruenceMatrix_one hϖ.ne_zero]; ext i j; simp
  map_mul' h₁ h₂ := by
    rw [congruenceMatrix_mul hϖ.ne_zero, ← ofAdd_add]; congr 1
    have hϖ0 := (hϖ.residue_eq_zero_iff_dvd _).mpr (dvd_pow_self ϖ (by omega : m ≠ 0))
    ext i j; simp [Matrix.map_apply, map_add, map_mul, hϖ0]
/-- Formula for `Matrix.SpecialLinearGroup.congruenceLieHom`. -/
@[simp] theorem congruenceLieHom_apply [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) (m : ℕ) (hm : 1 ≤ m) (h : congruenceSubgroup ϖ m) :
    Multiplicative.toAdd (congruenceLieHom hϖ m hm h) =
      (congruenceMatrix ϖ m h).map (IsLocalRing.residue R) := rfl
/-- The image of `congruenceLieHom` lies in $\mathfrak{sl}_2(k)$ (trace-zero matrices). -/
theorem trace_congruenceLieHom [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) (m : ℕ) (hm : 1 ≤ m) (h : congruenceSubgroup ϖ m) :
    Matrix.trace (Multiplicative.toAdd (congruenceLieHom hϖ m hm h)) = 0 := by
  rw [congruenceLieHom_apply, show Matrix.trace ((congruenceMatrix ϖ m h).map
      (IsLocalRing.residue R)) = IsLocalRing.residue R (congruenceMatrix ϖ m h).trace by
      simp [Matrix.trace_fin_two], trace_congruenceMatrix hϖ.ne_zero, map_neg, map_mul,
    (hϖ.residue_eq_zero_iff_dvd _).mpr (dvd_pow_self ϖ (by omega)), zero_mul, neg_zero]
/-- The kernel of `congruenceLieHom` at level $m \ge 1$ is
$\mathrm{SL}(2, R, \mathfrak{p}^{m+1})$. -/
theorem ker_congruenceLieHom [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) (m : ℕ) (hm : 1 ≤ m) : (congruenceLieHom hϖ m hm).ker =
      (congruenceSubgroup ϖ (m + 1)).subgroupOf (congruenceSubgroup ϖ m) := by
  ext h; simp only [Subgroup.mem_subgroupOf, mem_congruenceSubgroup_iff]
  rw [show h ∈ (congruenceLieHom hϖ m hm).ker ↔
      ∀ i j, IsLocalRing.residue R (congruenceMatrix ϖ m h i j) = 0 from
    ⟨fun h1 i j ↦ by
        have h0 : (congruenceMatrix ϖ m h).map (IsLocalRing.residue R) = 0 :=
          (congruenceLieHom_apply hϖ m hm h).symm.trans (by rw [MonoidHom.mem_ker.mp h1]; rfl)
        simpa using congrFun (congrFun h0 i) j,
      fun h0 ↦ MonoidHom.mem_ker.mpr <| Multiplicative.toAdd.injective <| by
        rw [congruenceLieHom_apply, toAdd_one]; ext i j; simpa using h0 i j⟩]
  refine forall₂_congr fun i j ↦ ?_; rw [hϖ.residue_eq_zero_iff_dvd, show ((h.1 : M₂(R)) - 1) i j =
      ϖ ^ m * congruenceMatrix ϖ m h i j by
    have hEq := congrFun (congrFun (one_add_pow_smul_congruenceMatrix ϖ m h) i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hEq
    simp only [Matrix.sub_apply]; linear_combination hEq,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hϖ.ne_zero)]
end LieAlgebra
end PreliminaryLemmas

/-! ### Part 5: The Inductive Step -/
/-- Central sign embedding $\{\pm 1\} \to \mathrm{SL}(2, R)$, sending $\pm 1 \mapsto \pm I_2$. -/
@[expose] def signSL {R : Type*} [CommRing R] : ℤˣ →* SpecialLinearGroup (Fin 2) R where
  toFun u := if u = 1 then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp
@[simp] theorem signSL_one {R : Type*} [CommRing R] : signSL (R := R) 1 = 1 := rfl
@[simp] theorem signSL_neg_one {R : Type*} [CommRing R] : signSL (R := R) (-1) = -1 := by
  simp [signSL]
private lemma signSL_coe_matrix {R : Type*} [CommRing R] (u : ℤˣ) :
    ((signSL (R := R) u : SL₂(R)) : M₂(R)) = ((u : ℤ) : R) • (1 : M₂(R)) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signSL]
private lemma signSL_mul_self {R : Type*} [CommRing R] (u : ℤˣ) :
    signSL (R := R) u * signSL u = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma signSL_comm {R : Type*} [CommRing R] (u : ℤˣ) (g : SL₂(R)) :
    signSL u * g = g * signSL u := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The diagonal matrix $\alpha_0 = \mathrm{diag}(\varpi, 1) \in \mathrm{GL}(2, F)$ for a nonzero
element $\varpi \in F$. -/
@[expose] def diagUniformizer {F : Type*} [Field F] {a : F} (ha : a ≠ 0) : GL (Fin 2) F :=
  ⟨Matrix.of ![![a, 0], ![0, 1]], Matrix.of ![![a⁻¹, 0], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha]⟩
/-- Defining formula for `Matrix.SpecialLinearGroup.diagUniformizer`. -/
theorem diagUniformizer_coe {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    ((diagUniformizer ha : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![a, 0], ![0, 1]] := rfl
@[simp] theorem diagUniformizer_00 {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    ((diagUniformizer ha : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = a := rfl
@[simp] theorem diagUniformizer_01 {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    ((diagUniformizer ha : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := rfl
@[simp] theorem diagUniformizer_10 {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    ((diagUniformizer ha : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := rfl
@[simp] theorem diagUniformizer_11 {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    ((diagUniformizer ha : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := rfl

section InductiveStep
variable {R : Type*} [CommRing R] [IsDomain R]
/-- Key congruence step: if $\epsilon : H \to \{\pm 1\}$ satisfies $\epsilon(h) h = 1 + \varpi^m
X_h$ with $(X_h)_{00}, (X_h)_{10}, (X_h)_{11} \in (\varpi)$ and $\varpi^{2m+2} \mid
\mathrm{tr}(\epsilon(h) h) - 2$, then $H$ or $\mathrm{diag}(\varpi, 1) H \mathrm{diag}(\varpi,
1)^{-1}$ lies in $\pm\mathrm{SL}(2, R, (\varpi^{m+1}))$. -/
theorem exists_conj_step_of_upperTriangularMod {F : Type*} [Field F] [Algebra R F]
    [FaithfulSMul R F] {ϖ : R} (hϖ : Prime ϖ) {m : ℕ}
    {H : Subgroup (SpecialLinearGroup (Fin 2) R)} (ε : H →* ℤˣ)
    (hcong : ∀ h : H, signSL (ε h) * h.1 ∈ congruenceSubgroup ϖ m)
    (hupper : ∀ h : H, let X := congruenceMatrix ϖ m ⟨signSL (ε h) * h.1, hcong h⟩
      ϖ ∣ X 0 0 ∧ ϖ ∣ X 1 0 ∧ ϖ ∣ X 1 1)
    (htr : ∀ h : H, ϖ ^ (2 * m + 2) ∣
      (Matrix.trace ((signSL (ε h) * h.1 : SpecialLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) - 2))
    (hϖF : algebraMap R F ϖ ≠ 0 := fun h0 ↦
      hϖ.ne_zero (FaithfulSMul.algebraMap_injective R F (by simpa using h0))) :
    H ≤ congruenceSubgroupWithNeg ϖ (m + 1) ∨
      ∀ h ∈ H, ∃ k ∈ congruenceSubgroupWithNeg ϖ (m + 1),
        diagUniformizer hϖF * mapGL F h * (diagUniformizer hϖF)⁻¹ = mapGL F k := by
  let φ : H →* congruenceSubgroup ϖ m :=
    { toFun := fun h ↦ ⟨signSL (ε h) * h.1, hcong h⟩, map_one' := by ext i j; simp
      map_mul' := fun h₁ h₂ ↦ Subtype.ext <| by
        change signSL (ε (h₁ * h₂)) * (h₁.1 * h₂.1) =
          (signSL (ε h₁) * h₁.1) * (signSL (ε h₂) * h₂.1)
        rw [map_mul, map_mul, mul_assoc, ← mul_assoc (signSL (ε h₂)), signSL_comm (ε h₂) h₁.1]
        group }
  let X (h : H) : M₂(R) := congruenceMatrix ϖ m (φ h)
  have hprod (h : H) : ϖ ^ 2 ∣ X h 0 1 * X h 1 0 := by
    have htr' : ϖ ^ (2 * m + 2) ∣ (Matrix.trace ((φ h).1 : M₂(R)) - 2) := htr h
    rw [trace_sub_two_eq_neg_pow_mul_det_congruenceMatrix hϖ.ne_zero (φ h), dvd_neg, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero (2 * m) hϖ.ne_zero), Matrix.det_fin_two] at htr'
    change ϖ ^ 2 ∣ X h 0 0 * X h 1 1 - X h 0 1 * X h 1 0 at htr'
    simpa [sub_sub_cancel] using dvd_sub (show ϖ ^ 2 ∣ X h 0 0 * X h 1 1 by
      rw [pow_two]; exact mul_dvd_mul (hupper h).1 (hupper h).2.2) htr'
  have hdich : (∀ h : H, ϖ ∣ X h 0 1) ∨ (∀ h : H, ϖ ^ 2 ∣ X h 1 0) := by
    by_contra hboth; push Not at hboth; obtain ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ := hboth
    have h1_10 : ϖ ^ 2 ∣ X h₁ 1 0 := prime_pow_dvd_mul_left_of_not_dvd hϖ hh₁ 2 (hprod h₁)
    have h2_01 : ϖ ∣ X h₂ 0 1 := by_contra fun hn ↦
      hh₂ (prime_pow_dvd_mul_left_of_not_dvd hϖ hn 2 (hprod h₂))
    have hmul : X (h₁ * h₂) = X h₁ + X h₂ + ϖ ^ m • (X h₁ * X h₂) := by
      dsimp [X]; rw [map_mul, congruenceMatrix_mul hϖ.ne_zero]
    have h12_01 : ϖ ∣ (X h₁ * X h₂) 0 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left (hupper h₁).1 _) (dvd_mul_of_dvd_right (hupper h₂).2.2 _)
    have h12_10 : ϖ ^ 2 ∣ (X h₁ * X h₂) 1 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; exact dvd_add (dvd_mul_of_dvd_left h1_10 _)
        (by rw [pow_two]; exact mul_dvd_mul (hupper h₁).2.2 (hupper h₂).2.1)
    have h3_01 : ¬ ϖ ∣ X (h₁ * h₂) 0 1 := fun hd ↦ hh₁ <| by
      rw [hmul, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hd
      convert dvd_sub hd (dvd_add h2_01 (dvd_mul_of_dvd_right h12_01 (ϖ ^ m))) using 1; ring
    have h3_10 : ¬ ϖ ^ 2 ∣ X (h₁ * h₂) 1 0 := fun hd ↦ hh₂ <| by
      rw [hmul, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hd
      convert dvd_sub hd (dvd_add h1_10 (dvd_mul_of_dvd_right h12_10 (ϖ ^ m))) using 1; ring
    exact h3_10 (prime_pow_dvd_mul_left_of_not_dvd hϖ h3_01 2 (hprod (h₁ * h₂)))
  rcases hdich with h01 | h10
  · left; intro h hh; let h' : H := ⟨h, hh⟩
    have hmem : signSL (ε h') * h ∈ congruenceSubgroup ϖ (m + 1) := fun i j ↦ by
      have hEq := congrFun (congrFun (one_add_pow_smul_congruenceMatrix ϖ m (φ h')) i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hEq
      rw [show (((signSL (ε h') * h : SL₂(R)) : M₂(R)) - 1) i j = ϖ ^ m * X h' i j by
          simp only [Matrix.sub_apply]; linear_combination hEq, pow_succ]
      apply mul_dvd_mul_left (ϖ ^ m); fin_cases i <;> fin_cases j <;>
        first | exact (hupper h').1 | exact h01 h' | exact (hupper h').2.1 | exact (hupper h').2.2
    rcases Int.units_eq_one_or (ε h') with h1 | hm1 <;>
      [exact mem_congruenceSubgroupWithNeg_iff.mpr (Or.inl (by simpa [h1] using hmem));
       exact mem_congruenceSubgroupWithNeg_iff.mpr (Or.inr (by simpa [hm1] using hmem))]
  · right; intro h hh; let h' : H := ⟨h, hh⟩; obtain ⟨z, hz⟩ := h10 h'
    let Y : M₂(R) := mat2 (X h' 0 0) (ϖ * X h' 0 1) (ϖ * z) (X h' 1 1)
    let k₀ : SL₂(R) := ⟨1 + ϖ ^ m • Y, by
      have htrY : Y.trace = (X h').trace := by rw [trace_mat2, Matrix.trace_fin_two]
      have hdetY : Y.det = (X h').det := by rw [det_mat2, Matrix.det_fin_two, hz, pow_two]; ring
      rw [det_one_add_smul_fin_two, htrY, hdetY, ← det_one_add_smul_fin_two,
        ← one_add_pow_smul_congruenceMatrix, det_coe]⟩
    have hk₀ : k₀ ∈ congruenceSubgroup ϖ (m + 1) := fun i j ↦ by
      rw [show ((k₀ : M₂(R)) - 1) i j = ϖ ^ m * Y i j by
        simp [k₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply], pow_succ]
      apply mul_dvd_mul_left (ϖ ^ m); fin_cases i <;> fin_cases j <;>
        first | exact (hupper h').1 | exact dvd_mul_right ϖ _ | exact (hupper h').2.2
    let k : SL₂(R) := signSL (ε h') * k₀
    refine ⟨k, by rcases Int.units_eq_one_or (ε h') with h1 | hm1 <;>
        [exact mem_congruenceSubgroupWithNeg_iff.mpr (Or.inl (by simp [k, h1, hk₀]));
         exact mem_congruenceSubgroupWithNeg_iff.mpr (Or.inr (by simp [k, hm1, hk₀]))], ?_⟩
    rw [mul_inv_eq_iff_eq_mul]; apply Units.ext
    have hEqR : mat2 ϖ 0 0 1 * (1 + ϖ ^ m • X h') = (1 + ϖ ^ m • Y) * mat2 ϖ 0 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Y, Matrix.mul_apply, Fin.sum_univ_two, hz, pow_two] <;> ring
    have hEqR' : mat2 ϖ 0 0 1 * (h : M₂(R)) = (k : M₂(R)) * mat2 ϖ 0 0 1 := by
      rw [show (h : M₂(R)) = ((signSL (ε h') : SL₂(R)) : M₂(R)) * (1 + ϖ ^ m • X h') by
        rw [show h = signSL (ε h') * (φ h').1 by
            change h = signSL (ε h') * (signSL (ε h') * h); rw [← mul_assoc, signSL_mul_self,
              one_mul], coe_mul, one_add_pow_smul_congruenceMatrix]]
      change mat2 ϖ 0 0 1 * _ = ((signSL (ε h') : SL₂(R)) : M₂(R)) * (1 + ϖ ^ m • Y) * mat2 ϖ 0 0 1
      rw [signSL_coe_matrix, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, hEqR]
    have hF := congrArg (Matrix.map · (algebraMap R F)) hEqR'
    have hmat : (mat2 ϖ 0 0 1).map (algebraMap R F) = (diagUniformizer hϖF).1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [Matrix.map_mul, Matrix.map_mul, hmat] at hF
    simpa [mapGL_coe_matrix] using hF
private lemma det_congruenceMatrix_mul_add_trace_dvd {ϖ : R} (hϖ : Irreducible ϖ)
    {h₁ h₂ : congruenceSubgroup ϖ 1} (hd₁ : ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 h₁).det)
    (hd₂ : ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 h₂).det) :
    ϖ ^ 2 ∣ ((congruenceMatrix ϖ 1 (h₁ * h₂)).det +
      (congruenceMatrix ϖ 1 h₁ * congruenceMatrix ϖ 1 h₂).trace) := by
  set A := congruenceMatrix ϖ 1 h₁; set B := congruenceMatrix ϖ 1 h₂
  have htr1 (h : congruenceSubgroup ϖ 1) : ϖ ∣ (congruenceMatrix ϖ 1 h).trace := by
    rw [trace_congruenceMatrix hϖ.ne_zero h, pow_one, dvd_neg]; exact dvd_mul_right ϖ _
  have hsq_dvd (h : congruenceSubgroup ϖ 1) (hd : ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 h).det) (i j) :
      ϖ ∣ (congruenceMatrix ϖ 1 h ^ 2) i j := by
    set M := congruenceMatrix ϖ 1 h
    have hch := congrFun (congrFun (sq_sub_trace_mul_add_det_eq_zero M) i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hch
    rw [show (M ^ 2) i j = M.trace * M i j - M.det * (1 : M₂(R)) i j by linear_combination hch]
    exact dvd_sub (dvd_mul_of_dvd_left (htr1 h) _)
      (dvd_mul_of_dvd_left (dvd_trans (dvd_pow_self ϖ (by norm_num)) hd) _)
  have h1 : ϖ ^ 2 ∣ ((A + B).det + (A * B).trace) := by
    rw [show (A + B).det + (A * B).trace = A.det + B.det + A.trace * B.trace by
      rw [Matrix.det_add_eq, Matrix.adjugate_fin_two_eq_trace_smul_one_sub, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]; ring]
    exact dvd_add (dvd_add hd₁ hd₂) (by rw [pow_two]; exact mul_dvd_mul (htr1 h₁) (htr1 h₂))
  have htr_br : ϖ ∣ ((A + B).adjugate * (A * B)).trace := by
    rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul,
      show (A * (A * B) + B * (A * B)).trace = (A ^ 2 * B).trace + (A * B ^ 2).trace by
        rw [Matrix.trace_add, ← Matrix.mul_assoc, ← sq, Matrix.trace_mul_comm B (A * B),
          Matrix.mul_assoc, ← sq]]
    have htrAB : ϖ ∣ (A + B).trace := by rw [Matrix.trace_add]; exact dvd_add (htr1 h₁) (htr1 h₂)
    refine dvd_sub (dvd_mul_of_dvd_left htrAB _) (dvd_add ?_ ?_)
    · rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]; exact dvd_add
        (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hsq_dvd h₁ hd₁ 0 k) _)
        (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hsq_dvd h₁ hd₁ 1 k) _)
    · rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]; exact dvd_add
        (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hsq_dvd h₂ hd₂ k 0) _)
        (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hsq_dvd h₂ hd₂ k 1) _)
  have h2' : ϖ ^ 2 ∣ (((A + B) + ϖ • (A * B)).det - (A + B).det) := by
    rw [show ((A + B) + ϖ • (A * B)).det - (A + B).det =
        ϖ ^ 2 * (A * B).det + ϖ * ((A + B).adjugate * (A * B)).trace by
      rw [Matrix.det_add_eq, Matrix.det_smul, Fintype.card_fin, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]; ring]
    exact dvd_add (dvd_mul_right _ _) (by rw [pow_two]; exact mul_dvd_mul_left ϖ htr_br)
  rw [show congruenceMatrix ϖ 1 (h₁ * h₂) = (A + B) + ϖ • (A * B) by
    simpa [A, B, pow_one] using congruenceMatrix_mul hϖ.ne_zero h₁ h₂]
  convert dvd_add h2' h1 using 1; ring
private lemma det_congruenceMatrix_mul_dvd_of_unramified_two {ϖ : R} (hϖ : Irreducible ϖ)
    {u : Rˣ} (h2eq : (2 : R) = ϖ * u) {h₁ h₂ : congruenceSubgroup ϖ 1}
    (hd₁ : ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 h₁).det) (hd₂ : ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 h₂).det)
    (h12 : ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 (h₁ * h₂)).det ∨
      ϖ ^ 2 ∣ ((u : R) ^ 2 - (congruenceMatrix ϖ 1 (h₁ * h₂)).det))
    (h12' : ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 (h₁ * h₂⁻¹)).det ∨
      ϖ ^ 2 ∣ ((u : R) ^ 2 - (congruenceMatrix ϖ 1 (h₁ * h₂⁻¹)).det)) :
    ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 (h₁ * h₂)).det := by
  have hc1 := det_congruenceMatrix_mul_add_trace_dvd hϖ hd₁ hd₂
  have hc2 : ϖ ^ 2 ∣ ((congruenceMatrix ϖ 1 (h₁ * h₂⁻¹)).det +
      (congruenceMatrix ϖ 1 h₁ * (congruenceMatrix ϖ 1 h₂).adjugate).trace) := by
    have h := det_congruenceMatrix_mul_add_trace_dvd hϖ hd₁ (by
      rw [congruenceMatrix_inv hϖ.ne_zero, Matrix.det_adjugate, Fintype.card_fin]; simpa using hd₂)
    rwa [congruenceMatrix_inv hϖ.ne_zero] at h
  have htr1 (h : congruenceSubgroup ϖ 1) : ϖ ∣ (congruenceMatrix ϖ 1 h).trace := by
    rw [trace_congruenceMatrix hϖ.ne_zero h, pow_one, dvd_neg]; exact dvd_mul_right ϖ _
  have htr_sum : ϖ ^ 2 ∣ ((congruenceMatrix ϖ 1 h₁ * congruenceMatrix ϖ 1 h₂).trace +
      (congruenceMatrix ϖ 1 h₁ * (congruenceMatrix ϖ 1 h₂).adjugate).trace) := by
    set A := congruenceMatrix ϖ 1 h₁; set B := congruenceMatrix ϖ 1 h₂
    rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      show (A * B).trace + (B.trace * A.trace - (A * B).trace) = B.trace * A.trace by ring, pow_two]
    exact mul_dvd_mul (htr1 h₂) (htr1 h₁)
  have hdet_sum : ϖ ^ 2 ∣ ((congruenceMatrix ϖ 1 (h₁ * h₂)).det +
      (congruenceMatrix ϖ 1 (h₁ * h₂⁻¹)).det) := by
    convert dvd_sub (dvd_add hc1 hc2) htr_sum using 1; ring
  by_contra hnot; rcases h12' with h0 | hu2
  · exact hnot (by simpa [add_sub_cancel_right] using dvd_sub hdet_sum h0)
  · have h2u2 : ϖ ^ 2 ∣ (2 * (u : R) ^ 2) := by
      convert dvd_add (dvd_add (h12.resolve_left hnot) hu2) hdet_sum using 1; ring
    rw [h2eq, mul_assoc, pow_two, mul_dvd_mul_iff_left hϖ.ne_zero] at h2u2
    exact hϖ.not_isUnit (isUnit_of_dvd_unit h2u2 (u.isUnit.mul (u.isUnit.pow 2)))
/-- Sign-subgroup extraction: for $m \ge 1$ with $m \ne e$ or $m = e = 1$, if
$H \le \pm\mathrm{SL}(2, R, (\varpi^m))$ contains $-1$ and satisfies $(\mathrm{T}_{m+1})$, then
$H^+ = \{h \in H \cap \mathrm{SL}(2, R, (\varpi^m)) \mid \varpi^{2m+2} \mid (\mathrm{tr}\,h - 2)\}$
is a subgroup with $H = \{\pm 1\} H^+$. -/
theorem exists_signSubgroup_of_hasTraceCondition {ϖ : R} (hϖ : Irreducible ϖ)
    {e m : ℕ} (h2 : Associated (ϖ ^ e) (2 : R)) (hm : 1 ≤ m) (hme : m ≠ e ∨ (m = 1 ∧ e = 1))
    {H : Subgroup (SpecialLinearGroup (Fin 2) R)} (hH : H ≤ congruenceSubgroupWithNeg ϖ m)
    (hneg : (-1 : SpecialLinearGroup (Fin 2) R) ∈ H) (hT : HasTraceCondition H ϖ (m + 1)) :
    ∃ Hplus : Subgroup (SpecialLinearGroup (Fin 2) R),
      (∀ h, h ∈ Hplus ↔ h ∈ H ∧ h ∈ congruenceSubgroup ϖ m ∧
        ϖ ^ (2 * (m + 1)) ∣ (Matrix.trace (h : Matrix (Fin 2) (Fin 2) R) - 2)) ∧
      H = Subgroup.closure ({-1} : Set (SpecialLinearGroup (Fin 2) R)) ⊔ Hplus := by
  have h4 : Associated (ϖ ^ (2 * e)) (4 : R) := by
    have hsq := associated_pow_of_associated h2 2; rw [← pow_mul, mul_comm] at hsq
    simpa [show (2 : R) ^ 2 = 4 by norm_num] using hsq
  have hcl : Subgroup.closure ({-1} : Set SL₂(R)) ≤ H := by
    rw [Subgroup.closure_le, Set.singleton_subset_iff]; exact hneg
  rcases lt_trichotomy m e with hlt | rfl | hgt
  · have hHle := hH.trans (congruenceSubgroupWithNeg_eq_congruenceSubgroup_of_le hϖ h2 hlt.le).le
    refine ⟨H, fun h ↦ ⟨fun hh ↦ ⟨hh, hHle hh, ?_⟩, fun ⟨hh, _, _⟩ ↦ hh⟩,
      (sup_eq_right.mpr hcl).symm⟩
    obtain ⟨ε, rfl | rfl, hdvd⟩ := hT h hh
    · simpa using hdvd
    · convert dvd_sub hdvd ((pow_dvd_of_associated hϖ h4).mpr (by omega)) using 1; ring
  · have hm1 : m = 1 := hme.elim (fun h ↦ absurd rfl h) And.left; subst hm1
    have hHle := hH.trans (congruenceSubgroupWithNeg_eq_congruenceSubgroup_of_le hϖ h2 le_rfl).le
    rw [pow_one] at h2; obtain ⟨u, hu⟩ := h2; have h2eq : (2 : R) = ϖ * u := hu.symm
    have hmem_iff (g : congruenceSubgroup ϖ 1) :
        ϖ ^ (2 * (1 + 1)) ∣ (Matrix.trace (g.1 : M₂(R)) - 2) ↔
          ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 g).det := by
      rw [trace_sub_two_eq_neg_pow_mul_det_congruenceMatrix hϖ.ne_zero g, dvd_neg,
        show 2 * (1 + 1) = 2 * 1 + 2 by rfl, pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero (2 * 1) hϖ.ne_zero)]
    have hT_det (g : congruenceSubgroup ϖ 1) (hg : g.1 ∈ H) :
        ϖ ^ 2 ∣ (congruenceMatrix ϖ 1 g).det ∨
          ϖ ^ 2 ∣ ((u : R) ^ 2 - (congruenceMatrix ϖ 1 g).det) := by
      obtain ⟨ε, rfl | rfl, hdvd⟩ := hT g.1 hg
      · exact Or.inl ((hmem_iff g).mp (by simpa using hdvd))
      · right; have hplus : Matrix.trace (g.1 : M₂(R)) - 2 * (-1) =
            ϖ ^ 2 * ((u : R) ^ 2 - (congruenceMatrix ϖ 1 g).det) := by
          have htr := trace_sub_two_eq_neg_pow_mul_det_congruenceMatrix hϖ.ne_zero g
          have h4eq : (4 : R) = ϖ ^ 2 * (u : R) ^ 2 := by
            rw [show (4 : R) = 2 * 2 by norm_num, h2eq]; ring
          have : ϖ ^ (2 * 1) = ϖ ^ 2 := by ring
          linear_combination htr + h4eq
        rwa [hplus, show 2 * (1 + 1) = 2 + 2 by rfl, pow_add,
          mul_dvd_mul_iff_left (pow_ne_zero 2 hϖ.ne_zero)] at hdvd
    let Hplus : Subgroup SL₂(R) :=
      { carrier := {h | h ∈ H ∧ ϖ ^ (2 * (1 + 1)) ∣ (Matrix.trace (h : M₂(R)) - 2)}
        one_mem' := ⟨H.one_mem, by simp⟩
        inv_mem' := fun {h} ⟨hh, hd⟩ ↦ ⟨H.inv_mem hh, by
          rwa [show Matrix.trace ((h⁻¹ : SL₂(R)) : M₂(R)) = Matrix.trace (h : M₂(R)) by
            rw [coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
            simp [add_comm]]⟩
        mul_mem' := fun {h₁ h₂} ⟨hh₁, hd₁⟩ ⟨hh₂, hd₂⟩ ↦
          let g₁ : congruenceSubgroup ϖ 1 := ⟨h₁, hHle hh₁⟩
          let g₂ : congruenceSubgroup ϖ 1 := ⟨h₂, hHle hh₂⟩
          ⟨H.mul_mem hh₁ hh₂, (hmem_iff (g₁ * g₂)).mpr <|
            det_congruenceMatrix_mul_dvd_of_unramified_two hϖ h2eq ((hmem_iff g₁).mp hd₁)
              ((hmem_iff g₂).mp hd₂) (hT_det (g₁ * g₂) (H.mul_mem hh₁ hh₂))
              (hT_det (g₁ * g₂⁻¹) (H.mul_mem hh₁ (H.inv_mem hh₂)))⟩ }
    refine ⟨Hplus, fun h ↦ ⟨fun ⟨hh, hd⟩ ↦ ⟨hh, hHle hh, hd⟩, fun ⟨hh, _, hd⟩ ↦ ⟨hh, hd⟩⟩,
      le_antisymm (fun h hh ↦ ?_) (sup_le hcl fun _ ⟨hh, _⟩ ↦ hh)⟩
    rw [mem_closure_neg_one_sup_iff]; obtain ⟨ε, rfl | rfl, hdvd⟩ := hT h hh
    · exact Or.inl ⟨hh, by simpa using hdvd⟩
    · refine Or.inr ⟨by simpa using H.mul_mem hneg hh, ?_⟩
      rw [show Matrix.trace ((-h : SL₂(R)) : M₂(R)) - 2 = -(Matrix.trace (h : M₂(R)) - 2 * (-1)) by
        simp [Matrix.trace_neg]; ring]; exact dvd_neg.mpr hdvd
  · refine ⟨H ⊓ congruenceSubgroup ϖ m, fun h ↦ ⟨fun ⟨hh, hcm⟩ ↦ ⟨hh, hcm, ?_⟩,
      fun ⟨hh, hcm, _⟩ ↦ ⟨hh, hcm⟩⟩, le_antisymm (fun h hh ↦ ?_) (sup_le hcl inf_le_left)⟩
    · obtain ⟨ε, rfl | rfl, hdvd⟩ := hT h hh
      · simpa using hdvd
      · exfalso; have h4dvd : ϖ ^ (2 * m) ∣ (4 : R) := by
          convert dvd_sub (dvd_trans (pow_dvd_pow ϖ (by omega : 2 * m ≤ 2 * (m + 1))) hdvd)
            (pow_two_mul_dvd_trace_sub_two_of_mem_congruenceSubgroup hcm) using 1; ring
        have hle := (pow_dvd_of_associated hϖ h4).mp h4dvd; omega
    · rw [mem_closure_neg_one_sup_iff]
      exact (mem_congruenceSubgroupWithNeg_iff.mp (hH hh)).imp (fun hcm ↦ ⟨hh, hcm⟩)
        (fun hncm ↦ ⟨by simpa using H.mul_mem hneg hh, hncm⟩)
omit [IsDomain R] in
private lemma exists_gl_conj_of_step {F : Type*} [Field F] [Algebra R F] {ϖ : R} {m : ℕ}
    {H : Subgroup SL₂(R)} (g : SL₂(R)) {α₀ : GL (Fin 2) F}
    (hstep : H.map (MulAut.conj g).toMonoidHom ≤ congruenceSubgroupWithNeg ϖ m ∨
      ∀ h ∈ H.map (MulAut.conj g).toMonoidHom,
        ∃ k ∈ congruenceSubgroupWithNeg ϖ m, α₀ * mapGL F h * α₀⁻¹ = mapGL F k) :
    ∃ α : GL (Fin 2) F, ∀ h ∈ H, ∃ k ∈ congruenceSubgroupWithNeg ϖ m,
      α * mapGL F h * α⁻¹ = mapGL F k :=
  hstep.elim (fun hle ↦ ⟨mapGL F g, fun h hh ↦
      ⟨g * h * g⁻¹, hle ⟨h, hh, rfl⟩, by simp [mul_assoc]⟩⟩)
    (fun hα₀ ↦ ⟨α₀ * mapGL F g, fun h hh ↦ by
      obtain ⟨k, hk, hEq⟩ := hα₀ (g * h * g⁻¹) ⟨h, hh, rfl⟩
      exact ⟨k, hk, by simpa [mul_assoc] using hEq⟩⟩)
private lemma exists_gl_conj_one_of_hasTraceCondition [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)] {F : Type*} [Field F] [Algebra R F] [FaithfulSMul R F]
    {ϖ : R} (hϖ : Irreducible ϖ) {H : Subgroup SL₂(R)} (hT : HasTraceCondition H ϖ 1) :
    ∃ α : GL (Fin 2) F, ∀ h ∈ H, ∃ k ∈ congruenceSubgroupWithNeg ϖ 1,
      α * mapGL F h * α⁻¹ = mapGL F k := by
  classical
  have hϖ_prime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
  let red : SL₂(R) →* SL₂(IsLocalRing.ResidueField R) := map (IsLocalRing.residue R)
  have htr_red : ∀ g ∈ H.map red, Matrix.trace (g : M₂(IsLocalRing.ResidueField R)) = 2 ∨
      Matrix.trace (g : M₂(IsLocalRing.ResidueField R)) = -2 := by
    rintro _ ⟨h, hh, rfl⟩; have htr : Matrix.trace ((red h : SL₂(_)) : M₂(_)) =
        IsLocalRing.residue R (Matrix.trace (h : M₂(R))) := by simp [red, Matrix.trace_fin_two]
    obtain ⟨ε, rfl | rfl, hdvd⟩ := hT h hh <;> [left; right]
    · have h0 := (hϖ.residue_eq_zero_iff_dvd (Matrix.trace (h : M₂(R)) - 2)).mpr
        (dvd_trans (dvd_pow_self ϖ (by norm_num : 2 * 1 ≠ 0)) (by simpa using hdvd))
      rw [htr]; rw [map_sub, map_ofNat, sub_eq_zero] at h0; exact h0
    · have h0 := (hϖ.residue_eq_zero_iff_dvd (Matrix.trace (h : M₂(R)) + 2)).mpr
        (dvd_trans (dvd_pow_self ϖ (by norm_num : 2 * 1 ≠ 0)) (by convert hdvd using 1; ring))
      rw [htr]; rw [map_add, map_ofNat] at h0; exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨g0, hg0⟩ := exists_conj_upperUnipotent_of_trace_eq (H.map red) htr_red
  obtain ⟨g, rfl⟩ := sl2_residue_surjective g0
  let H' : Subgroup SL₂(R) := H.map (MulAut.conj g).toMonoidHom
  have hH'T : HasTraceCondition H' ϖ 1 :=
    hT.of_gl_conj (mapGL F g) fun _ ⟨h, hh, hEq⟩ ↦ ⟨h, hh, by rw [← hEq]; simp [MulAut.conj_apply]⟩
  have hH'red : ∀ h ∈ H', red h ∈ Subgroup.closure ({-1} : Set SL₂(IsLocalRing.ResidueField R)) ⊔
      upperUnipotent (IsLocalRing.ResidueField R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa [red, MulAut.conj_apply] using hg0 (red h) (Subgroup.mem_map_of_mem red hh)
  have hupper_of (g' : SL₂(R)) (hU : red g' ∈ upperUnipotent (IsLocalRing.ResidueField R)) :
      let X := congruenceMatrix ϖ 0 ⟨g', by simp⟩; ϖ ∣ X 0 0 ∧ ϖ ∣ X 1 0 ∧ ϖ ∣ X 1 1 := by
    rw [congruenceMatrix_unique hϖ.ne_zero _
      (show (g' : M₂(R)) = 1 + ϖ ^ 0 • ((g' : M₂(R)) - 1) by simp)]
    exact ⟨(hϖ.residue_eq_zero_iff_dvd _).mp
        (by simp [Matrix.sub_apply, show IsLocalRing.residue R (g' 0 0) = 1 from hU.1]),
      (hϖ.residue_eq_zero_iff_dvd _).mp
        (by simp [Matrix.sub_apply, show IsLocalRing.residue R (g' 1 0) = 0 from hU.2.1]),
      (hϖ.residue_eq_zero_iff_dvd _).mp
        (by simp [Matrix.sub_apply, show IsLocalRing.residue R (g' 1 1) = 1 from hU.2.2])⟩
  have hϖF : algebraMap R F ϖ ≠ 0 := fun h0 ↦
    hϖ.ne_zero (FaithfulSMul.algebraMap_injective R F (by simpa using h0))
  refine exists_gl_conj_of_step g (α₀ := diagUniformizer hϖF) ?_
  by_cases h2k : (2 : IsLocalRing.ResidueField R) = 0
  · have hm1 : (-1 : IsLocalRing.ResidueField R) = 1 := by linear_combination -h2k
    have hϖdvd2 : ϖ ∣ (2 : R) := (hϖ.residue_eq_zero_iff_dvd 2).mp (by rw [map_ofNat]; exact h2k)
    refine exists_conj_step_of_upperTriangularMod hϖ_prime (1 : H' →* ℤˣ)
      (fun _ ↦ by simp) (fun h ↦ hupper_of _ ?_) (fun h ↦ ?_)
    · rw [MonoidHom.one_apply, signSL_one, one_mul]
      rcases mem_closure_neg_one_sup_iff.mp (hH'red h.1 h.2) with hu | hnu
      · exact hu
      · have ha : -red h.1 0 0 = 1 := hnu.1; have hc : -red h.1 1 1 = 1 := hnu.2.2
        exact ⟨by linear_combination -ha + hm1, by simpa using hnu.2.1,
          by linear_combination -hc + hm1⟩
    · simp only [MonoidHom.one_apply, signSL_one, one_mul]
      obtain ⟨ε, rfl | rfl, hdvd⟩ := hH'T h.1 h.2
      · simpa using hdvd
      · convert dvd_sub (show ϖ ^ 2 ∣ _ from hdvd) (show ϖ ^ 2 ∣ (4 : R) by
          rw [show (4 : R) = 2 * 2 by norm_num, pow_two]; exact mul_dvd_mul hϖdvd2 hϖdvd2)
          using 1; ring
  · have h1ne : (1 : IsLocalRing.ResidueField R) ≠ -1 := fun hEq ↦ h2k (by linear_combination hEq)
    have hdiag_sign (h : H') : (red h.1 0 0 = 1 ∧ red h.1 1 0 = 0 ∧ red h.1 1 1 = 1) ∨
        (red h.1 0 0 = -1 ∧ red h.1 1 0 = 0 ∧ red h.1 1 1 = -1) :=
      (mem_closure_neg_one_sup_iff.mp (hH'red h.1 h.2)).imp id fun hnu ↦
        ⟨by simpa [neg_eq_iff_eq_neg] using hnu.1, by simpa using hnu.2.1,
          by simpa [neg_eq_iff_eq_neg] using hnu.2.2⟩
    let ε : H' →* ℤˣ :=
      { toFun := fun h ↦ if red h.1 0 0 = 1 then 1 else -1, map_one' := by simp [red]
        map_mul' := fun h₁ h₂ ↦ by
          have hm00 : red (h₁ * h₂).1 0 0 = red h₁.1 0 0 * red h₂.1 0 0 := by
            rw [Subgroup.coe_mul, map_mul, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
              (hdiag_sign h₂).elim (·.2.1) (·.2.1), mul_zero, add_zero]
          rcases hdiag_sign h₁ with ⟨h1a, _, _⟩ | ⟨h1a, _, _⟩ <;>
            rcases hdiag_sign h₂ with ⟨h2a, _, _⟩ | ⟨h2a, _, _⟩ <;>
            change (if red (h₁ * h₂).1 0 0 = 1 then (1 : ℤˣ) else -1) = _ <;>
            rw [hm00, h1a, h2a] <;> simp [h1ne.symm] }
    have hU_of (h : H') :
        red (signSL (ε h) * h.1) ∈ upperUnipotent (IsLocalRing.ResidueField R) := by
      rcases hdiag_sign h with ⟨h00, h10, h11⟩ | ⟨h00, h10, h11⟩
      · rw [show ε h = 1 by simp [ε, h00], signSL_one, one_mul]; exact ⟨h00, h10, h11⟩
      · rw [show ε h = -1 by simp [ε, h00, h1ne.symm], signSL_neg_one, map_mul,
          show red (-1 : SL₂(R)) = -1 by ext i j; fin_cases i <;> fin_cases j <;> simp [red],
          neg_one_mul]; exact ⟨by simp [h00], by simp [h10], by simp [h11]⟩
    refine exists_conj_step_of_upperTriangularMod hϖ_prime ε
      (fun _ ↦ by simp) (fun h ↦ hupper_of _ (hU_of h)) (fun h ↦ ?_)
    let g' : SL₂(R) := signSL (ε h) * h.1
    have hmem_sup : g' ∈ Subgroup.closure ({-1} : Set SL₂(R)) ⊔ H' := by
      rcases Int.units_eq_one_or (ε h) with h1 | hm1
      · exact mem_closure_neg_one_sup_iff.mpr (Or.inl (by simp [g', h1]))
      · exact mem_closure_neg_one_sup_iff.mpr (Or.inr (by simp [g', hm1]))
    obtain ⟨δ, rfl | rfl, hdvd⟩ := (hasTraceCondition_sup_neg_one_iff H' ϖ 1).mpr hH'T g' hmem_sup
    · simpa only [g', mul_one, zero_add, mul_zero] using hdvd
    · exfalso; have hU := hU_of h
      have htr0 : IsLocalRing.residue R (Matrix.trace (g' : M₂(R)) - 2 * (-1)) = 0 :=
        (hϖ.residue_eq_zero_iff_dvd _).mpr
          (dvd_trans (dvd_pow_self ϖ (by norm_num : 2 * 1 ≠ 0)) hdvd)
      rw [map_sub, map_mul, map_ofNat, map_neg, map_one, Matrix.trace_fin_two, map_add,
        show IsLocalRing.residue R (g' 0 0) = 1 from hU.1,
        show IsLocalRing.residue R (g' 1 1) = 1 from hU.2.2] at htr0
      exact h2k (mul_self_eq_zero.mp (by linear_combination htr0))
/-- One-step inductive conjugation: if $m \ne e$ or $e \le 1$, and $H \le \pm\mathrm{SL}(2, R,
\mathfrak{p}^m)$ satisfies $(\mathrm{T}_{m+1})$, then there exists $\alpha \in \mathrm{GL}(2, F)$
with $\alpha H \alpha^{-1} \subseteq \pm\mathrm{SL}(2, R, \mathfrak{p}^{m+1})$. -/
theorem exists_gl_conj_succ_of_le [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {F : Type*} [Field F] [Algebra R F] [FaithfulSMul R F]
    {ϖ : R} (hϖ : Irreducible ϖ) {e m : ℕ} (h2 : Associated (ϖ ^ e) (2 : R))
    (hme : m ≠ e ∨ e ≤ 1) {H : Subgroup (SpecialLinearGroup (Fin 2) R)}
    (hH : H ≤ congruenceSubgroupWithNeg ϖ m) (hT : HasTraceCondition H ϖ (m + 1)) :
    ∃ α : GL (Fin 2) F, ∀ h ∈ H, ∃ k ∈ congruenceSubgroupWithNeg ϖ (m + 1),
      α * mapGL F h * α⁻¹ = mapGL F k := by
  classical
  rcases m with _ | m'
  · exact exists_gl_conj_one_of_hasTraceCondition hϖ hT
  · set m := m' + 1
    have hϖ_prime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le m')
    let red : SL₂(R) →* SL₂(IsLocalRing.ResidueField R) := map (IsLocalRing.residue R)
    let Hhat : Subgroup SL₂(R) := Subgroup.closure ({-1} : Set SL₂(R)) ⊔ H
    have hHhat_le : Hhat ≤ congruenceSubgroupWithNeg ϖ m := sup_le (by
      rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact neg_one_mem_congruenceSubgroupWithNeg ϖ m) hH
    have hme' : m ≠ e ∨ (m = 1 ∧ e = 1) :=
      hme.elim Or.inl fun _ ↦ (em (m = e)).elim (fun _ ↦ Or.inr ⟨by omega, by omega⟩) Or.inl
    obtain ⟨Hplus, hHplus_mem, hHhat_eq⟩ := exists_signSubgroup_of_hasTraceCondition hϖ h2 hm1 hme'
      hHhat_le (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _)))
      ((hasTraceCondition_sup_neg_one_iff H ϖ (m + 1)).mpr hT)
    have hHplus_cong : Hplus ≤ congruenceSubgroup ϖ m := fun h hh ↦ ((hHplus_mem h).mp hh).2.1
    let incl : Hplus →* congruenceSubgroup ϖ m := Subgroup.inclusion hHplus_cong
    let φ : Hplus →* Multiplicative M₂(IsLocalRing.ResidueField R) :=
      (congruenceLieHom hϖ m hm1).comp incl
    let V : AddSubgroup M₂(IsLocalRing.ResidueField R) :=
      { carrier := {X | ∃ h : Hplus, Multiplicative.toAdd (φ h) = X}
        zero_mem' := ⟨1, by rw [map_one]; rfl⟩
        add_mem' := by rintro _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩; exact ⟨h₁ * h₂, by rw [map_mul, toAdd_mul]⟩
        neg_mem' := by rintro _ ⟨h, rfl⟩; exact ⟨h⁻¹, by rw [map_inv, toAdd_inv]⟩ }
    have hVnil : ∀ X ∈ V, IsNilpotent X := by
      rintro _ ⟨h, rfl⟩
      have hdet0 : (Multiplicative.toAdd (φ h)).det = 0 := by
        have hdvd : ϖ ^ (2 * (m + 1)) ∣ (Matrix.trace ((incl h).1 : M₂(R)) - 2) :=
          ((hHplus_mem h.1).mp h.2).2.2
        rw [trace_sub_two_eq_neg_pow_mul_det_congruenceMatrix hϖ.ne_zero (incl h), dvd_neg,
          show 2 * (m + 1) = 2 * m + 2 by ring, pow_add,
          mul_dvd_mul_iff_left (pow_ne_zero (2 * m) hϖ.ne_zero)] at hdvd
        rw [show (Multiplicative.toAdd (φ h)).det =
          IsLocalRing.residue R (congruenceMatrix ϖ m (incl h)).det by
          simp [φ, congruenceLieHom_apply, RingHom.map_det]]
        exact (hϖ.residue_eq_zero_iff_dvd _).mpr (dvd_trans (dvd_pow_self ϖ (by norm_num)) hdvd)
      have htr0 : (Multiplicative.toAdd (φ h)).trace = 0 := trace_congruenceLieHom hϖ m hm1 (incl h)
      have hch := sq_sub_trace_mul_add_det_eq_zero (Multiplicative.toAdd (φ h))
      rw [htr0, hdet0, zero_smul, zero_smul, sub_zero, add_zero] at hch; exact ⟨2, hch⟩
    obtain ⟨g0, hg0⟩ := exists_conj_strictUpper_of_nilpotent V
      (by rintro _ ⟨h, rfl⟩; exact trace_congruenceLieHom hϖ m hm1 (incl h)) hVnil
    obtain ⟨g, rfl⟩ := sl2_residue_surjective g0
    let Hplus' : Subgroup SL₂(R) := Hplus.map (MulAut.conj g).toMonoidHom
    have hHplus'_cong : ∀ h : Hplus', signSL ((1 : Hplus' →* ℤˣ) h) * h.1 ∈
        congruenceSubgroup ϖ m := by
      rintro ⟨_, ⟨h₀, hh₀, rfl⟩⟩
      simpa [MulAut.conj_apply] using
        (congruenceSubgroup_normal ϖ m).conj_mem h₀ (hHplus_cong hh₀) g
    have hstep := exists_conj_step_of_upperTriangularMod (F := F) hϖ_prime (1 : Hplus' →* ℤˣ)
      hHplus'_cong (fun h' ↦ by
        obtain ⟨h₀, hh₀, hh'eq⟩ := h'.2; have hconj_eq : h'.1 = g * h₀ * g⁻¹ := hh'eq.symm
        have hXh : congruenceMatrix ϖ m ⟨signSL ((1 : Hplus' →* ℤˣ) h') * h'.1, hHplus'_cong h'⟩ =
            (g : M₂(R)) * congruenceMatrix ϖ m ⟨h₀, hHplus_cong hh₀⟩ * ((g⁻¹ : SL₂(R)) : M₂(R)) :=
          congruenceMatrix_conj_gl hϖ.ne_zero (toGL g) ⟨h₀, hHplus_cong hh₀⟩ _ (by
            change ((signSL (1 : ℤˣ) * h'.1 : SL₂(R)) : M₂(R)) =
              (g : M₂(R)) * (h₀ : M₂(R)) * ((g⁻¹ : SL₂(R)) : M₂(R))
            rw [signSL_one, one_mul, hconj_eq, coe_mul, coe_mul])
        have hY := hg0 _ ⟨⟨h₀, hh₀⟩, rfl⟩
        have hmap_eq : (congruenceMatrix ϖ m ⟨signSL ((1 : Hplus' →* ℤˣ) h') * h'.1,
            hHplus'_cong h'⟩).map (IsLocalRing.residue R) = ((red g : SL₂(_)) : M₂(_)) *
              Multiplicative.toAdd (φ ⟨h₀, hh₀⟩) * (((red g)⁻¹ : SL₂(_)) : M₂(_)) := by
          rw [hXh, Matrix.map_mul, Matrix.map_mul,
            show (((g⁻¹ : SL₂(R)) : M₂(R)).map (IsLocalRing.residue R)) =
              (((red g)⁻¹ : SL₂(_)) : M₂(_)) by
              rw [coe_inv, coe_inv, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
              ext i j; fin_cases i <;> fin_cases j <;> simp [red]]; rfl
        exact ⟨(hϖ.residue_eq_zero_iff_dvd _).mp
            (by simpa using (congrFun (congrFun hmap_eq 0) 0).trans hY.1),
          (hϖ.residue_eq_zero_iff_dvd _).mp
            (by simpa using (congrFun (congrFun hmap_eq 1) 0).trans hY.2.1),
          (hϖ.residue_eq_zero_iff_dvd _).mp
            (by simpa using (congrFun (congrFun hmap_eq 1) 1).trans hY.2.2)⟩)
      (fun h' ↦ by
        obtain ⟨h₀, hh₀, hh'eq⟩ := h'.2; have hconj_eq : h'.1 = g * h₀ * g⁻¹ := hh'eq.symm
        rw [show Matrix.trace ((signSL ((1 : Hplus' →* ℤˣ) h') * h'.1 : SL₂(R)) : M₂(R)) =
            Matrix.trace (h₀ : M₂(R)) by
          rw [MonoidHom.one_apply, signSL_one, one_mul, hconj_eq, coe_mul, coe_mul,
            Matrix.trace_mul_cycle, ← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mul],
          show 2 * m + 2 = 2 * (m + 1) by ring]
        exact ((hHplus_mem h₀).mp hh₀).2.2)
    obtain ⟨α, hα⟩ := exists_gl_conj_of_step g hstep; refine ⟨α, fun h hh ↦ ?_⟩
    have hh_hat : h ∈ Subgroup.closure ({-1} : Set SL₂(R)) ⊔ Hplus := by
      rw [← hHhat_eq]; exact Subgroup.mem_sup_right hh
    rcases mem_closure_neg_one_sup_iff.mp hh_hat with hh' | hnh'
    · exact hα h hh'
    · obtain ⟨k, hk, hEq⟩ := hα (-h) hnh'
      refine ⟨-k, (mem_congruenceSubgroupWithNeg_iff.mp hk).elim
        (fun hk' ↦ mem_congruenceSubgroupWithNeg_iff.mpr (Or.inr (by simpa using hk')))
        (fun hnk' ↦ mem_congruenceSubgroupWithNeg_iff.mpr (Or.inl (by simpa using hnk'))),
        Units.ext <| by simpa [Units.val_mul, mapGL_coe_matrix, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.map_neg] using congrArg (fun M ↦ -M) (congrArg Units.val hEq)⟩
end InductiveStep

/-! ### Part 6: The Local Conjugation Theorem -/
/-- **Local conjugation theorem**: over a DVR $R$ with uniformizer $\varpi$, finite residue field,
fraction field $F$, and $\varpi^e \sim 2$, assume $e \le 1$ or $n \le e$. If $H \le
\mathrm{SL}(2, R)$ satisfies $(\mathrm{T}_n)$, then $\alpha H \alpha^{-1} \subseteq
\pm\mathrm{SL}(2, R, \mathfrak{p}^n)$ for some $\alpha \in \mathrm{GL}(2, F)$. -/
theorem exists_gl_conj_congruenceSubgroupWithNeg_of_hasTraceCondition
    {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)] [Field F] [Algebra R F] [IsFractionRing R F]
    {ϖ : R} (hϖ : Irreducible ϖ) {e n : ℕ} (h2 : Associated (ϖ ^ e) (2 : R))
    (hen : e ≤ 1 ∨ n ≤ e) {H : Subgroup (SpecialLinearGroup (Fin 2) R)}
    (hT : HasTraceCondition H ϖ n) :
    ∃ α : GL (Fin 2) F, ∀ h ∈ H, ∃ k ∈ congruenceSubgroupWithNeg ϖ n,
      α * mapGL F h * α⁻¹ = mapGL F k := by
  induction n with
  | zero => exact ⟨1, fun h _ ↦ ⟨h, by simp, by simp⟩⟩
  | succ n ih =>
    obtain ⟨α₁, hα₁⟩ := ih (hen.imp id Nat.le_of_succ_le) (hT.of_le (Nat.le_succ n))
    let H₁ : Subgroup SL₂(R) := ((H.map (mapGL F)).map (MulAut.conj α₁).toMonoidHom).comap (mapGL F)
    obtain ⟨α₂, hα₂⟩ := exists_gl_conj_succ_of_le (F := F) (H := H₁) hϖ h2
      (hen.symm.imp (fun h ↦ by omega) id)
      (fun k ⟨_, ⟨h, hh, rfl⟩, hEq⟩ ↦
        let ⟨_, hk', hEq'⟩ := hα₁ h hh; (mapGL_injective (S := F) (hEq'.symm.trans hEq)) ▸ hk')
      (hT.of_gl_conj α₁ fun _ ⟨_, ⟨h, hh, rfl⟩, hEq⟩ ↦ ⟨h, hh, hEq⟩)
    refine ⟨α₂ * α₁, fun h hh ↦ ?_⟩; obtain ⟨k₁, hk₁, hEq₁⟩ := hα₁ h hh
    obtain ⟨k₂, hk₂, hEq₂⟩ := hα₂ k₁ ⟨mapGL F h, Subgroup.mem_map_of_mem _ hh, hEq₁⟩
    exact ⟨k₂, hk₂, by rw [show α₂ * α₁ * mapGL F h * (α₂ * α₁)⁻¹ =
      α₂ * (α₁ * mapGL F h * α₁⁻¹) * α₂⁻¹ by group, hEq₁, hEq₂]⟩
/-- Pure trace characterization of subgroups of $\mathrm{SL}(2, R)$ conjugate in $\mathrm{GL}(2, F)$
into $\pm\mathrm{SL}(2, R, \mathfrak{p}^n)$ when $e \le 1$ or $n \le e$. -/
theorem hasTraceCondition_iff_exists_gl_conj_congruenceSubgroupWithNeg
    {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)] [Field F] [Algebra R F] [IsFractionRing R F]
    {ϖ : R} (hϖ : Irreducible ϖ) {e n : ℕ} (h2 : Associated (ϖ ^ e) (2 : R))
    (hen : e ≤ 1 ∨ n ≤ e) {H : Subgroup (SpecialLinearGroup (Fin 2) R)} :
    HasTraceCondition H ϖ n ↔ ∃ α : GL (Fin 2) F, ∀ h ∈ H,
      ∃ k ∈ congruenceSubgroupWithNeg ϖ n, α * mapGL F h * α⁻¹ = mapGL F k :=
  ⟨exists_gl_conj_congruenceSubgroupWithNeg_of_hasTraceCondition hϖ h2 hen, fun ⟨_, hα⟩ h hh ↦ by
    obtain ⟨k, hk, hEq⟩ := hα h hh; rw [trace_eq_of_gl_conj hEq]
    exact trace_sub_two_mul_mem_pow_of_mem_congruenceSubgroupWithNeg hk⟩

/-! ### Part 7: Dyadic Sharpness Counterexample and Concrete Witnesses -/
/-- **Dyadic sharpness counterexample**: over any integral domain $R$ with an irreducible
element $\varpi$, fraction field $F$, and $\varpi^e \sim 2$ with $e \ge 2$, the image of
$\mathrm{SL}(2, \mathbb{Z}, 2)$ in $\mathrm{SL}(2, R)$ satisfies $(\mathrm{T}_{e+1})$ yet is not
$\mathrm{GL}(2, F)$-conjugate into $\pm\mathrm{SL}(2, R, \mathfrak{p}^{e+1})$. -/
theorem exists_hasTraceCondition_not_gl_conj_of_two_le
    {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [FaithfulSMul R F]
    {ϖ : R} (hϖ : Irreducible ϖ) {e : ℕ} (h2 : Associated (ϖ ^ e) (2 : R)) (he : 2 ≤ e) :
    let H := (congruenceSubgroup (2 : ℤ) 1).map (map (Int.castRingHom R))
    HasTraceCondition H ϖ (e + 1) ∧
      ¬ ∃ α : GL (Fin 2) F, ∀ h ∈ H, ∃ k ∈ congruenceSubgroupWithNeg ϖ (e + 1),
        α * mapGL F h * α⁻¹ = mapGL F k := by
  intro H; have hpow (k : ℕ) : Associated (ϖ ^ (k * e)) ((2 : R) ^ k) := by
    have h := associated_pow_of_associated h2 k; rwa [← pow_mul, mul_comm] at h
  have h4 : Associated (ϖ ^ (2 * e)) (4 : R) := by
    simpa [show (2 : R) ^ 2 = 4 by norm_num] using hpow 2
  have h8 : Associated (ϖ ^ (3 * e)) (8 : R) := by
    simpa [show (2 : R) ^ 3 = 8 by norm_num] using hpow 3
  refine ⟨?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩; let X := congruenceMatrix (2 : ℤ) 1 ⟨g, hg⟩
    have htrZ : Matrix.trace (g : M₂(ℤ)) - 2 = -(4 * X.det) := by
      simpa [show (2 : ℤ) ^ (2 * 1) = 4 by norm_num] using
        trace_sub_two_eq_neg_pow_mul_det_congruenceMatrix (by norm_num : (2 : ℤ) ≠ 0) ⟨g, hg⟩
    have htrR : Matrix.trace ((map (Int.castRingHom R) g : SL₂(R)) : M₂(R)) =
        ((Matrix.trace (g : M₂(ℤ)) : ℤ) : R) := by simp [Matrix.trace_fin_two]
    have h8dvd : ϖ ^ (2 * (e + 1)) ∣ (8 : R) := (pow_dvd_of_associated hϖ h8).mpr (by omega)
    rcases Int.even_or_odd X.det with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hR : ((Matrix.trace (g : M₂(ℤ)) : ℤ) : R) - 2 = 8 * ((-k : ℤ) : R) := by
        simpa using congrArg (Int.cast (R := R))
          (show Matrix.trace (g : M₂(ℤ)) - 2 = 8 * (-k) by linear_combination htrZ - 4 * hk)
      rw [htrR, mul_one, hR]; exact dvd_mul_of_dvd_left h8dvd _
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hR : ((Matrix.trace (g : M₂(ℤ)) : ℤ) : R) - 2 * (-1) = 8 * ((-k : ℤ) : R) := by
        simpa [sub_neg_eq_add] using congrArg (Int.cast (R := R))
          (show Matrix.trace (g : M₂(ℤ)) + 2 = 8 * (-k) by linear_combination htrZ - 4 * hk)
      rw [htrR, hR]; exact dvd_mul_of_dvd_left h8dvd _
  · rintro ⟨α, hα⟩; let u₁Z : SL₂(ℤ) := ⟨mat2 1 2 0 1, by simp [det_mat2]⟩
    let u₂Z : SL₂(ℤ) := ⟨mat2 1 0 2 1, by simp [det_mat2]⟩
    let u₁ : SL₂(R) := map (Int.castRingHom R) u₁Z; let u₂ : SL₂(R) := map (Int.castRingHom R) u₂Z
    obtain ⟨k₁, hk₁, hEq₁⟩ := hα u₁ (Subgroup.mem_map_of_mem _ fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [u₁Z])
    obtain ⟨k₂, hk₂, hEq₂⟩ := hα u₂ (Subgroup.mem_map_of_mem _ fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [u₂Z])
    have hnot_neg (u k : SL₂(R)) (htr : Matrix.trace (u : M₂(R)) = 2)
        (hEq : α * mapGL F u * α⁻¹ = mapGL F k) (hk : k ∈ congruenceSubgroupWithNeg ϖ (e + 1)) :
        k ∈ congruenceSubgroup ϖ (e + 1) :=
      (mem_congruenceSubgroupWithNeg_iff.mp hk).elim id fun hnk' ↦ by
        have hdvd := pow_two_mul_dvd_trace_sub_two_of_mem_congruenceSubgroup hnk'
        rw [show Matrix.trace ((-k : SL₂(R)) : M₂(R)) - 2 = -4 by
          simp [Matrix.trace_neg, (trace_eq_of_gl_conj hEq).symm.trans htr]; norm_num, dvd_neg]
          at hdvd
        have hle := (pow_dvd_of_associated hϖ h4).mp hdvd; omega
    have hu1_entry (i j : Fin 2) : u₁ i j = ((u₁Z i j : ℤ) : R) := rfl
    have hu2_entry (i j : Fin 2) : u₂ i j = ((u₂Z i j : ℤ) : R) := rfl
    have hk₁' := hnot_neg u₁ k₁
      (by rw [Matrix.trace_fin_two, hu1_entry, hu1_entry]; simp [u₁Z]; norm_num) hEq₁ hk₁
    have hk₂' := hnot_neg u₂ k₂
      (by rw [Matrix.trace_fin_two, hu2_entry, hu2_entry]; simp [u₂Z]; norm_num) hEq₂ hk₂
    let Y₁ := congruenceMatrix ϖ (e + 1) ⟨k₁, hk₁'⟩; let Y₂ := congruenceMatrix ϖ (e + 1) ⟨k₂, hk₂'⟩
    have hconj_sub (u k : SL₂(R)) (hEq : α * mapGL F u * α⁻¹ = mapGL F k) :
        α.1 * ((u : M₂(R)) - 1).map (algebraMap R F) * α⁻¹.1 =
          ((k : M₂(R)) - 1).map (algebraMap R F) := by
      rw [Matrix.map_sub _ (map_sub (algebraMap R F)), Matrix.map_sub _ (map_sub (algebraMap R F)),
        Matrix.map_one (algebraMap R F) (map_zero _) (map_one _), Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, α.mul_inv, show α.1 * (u : M₂(R)).map (algebraMap R F) * α⁻¹.1 =
          (k : M₂(R)).map (algebraMap R F) by simpa [mapGL_coe_matrix] using congrArg Units.val hEq]
    let M : M₂(R) := ((u₁ : M₂(R)) - 1) + ((u₂ : M₂(R)) - 1)
    have hsum : α.1 * M.map (algebraMap R F) * α⁻¹.1 =
        (ϖ ^ (e + 1) • (Y₁ + Y₂)).map (algebraMap R F) := by
      dsimp [M]; rw [Matrix.map_add _ (map_add (algebraMap R F)), Matrix.mul_add, Matrix.add_mul,
        hconj_sub u₁ k₁ hEq₁, hconj_sub u₂ k₂ hEq₂, ← Matrix.map_add _ (map_add (algebraMap R F))]
      congr 1; rw [show (k₁ : M₂(R)) - 1 = ϖ ^ (e + 1) • Y₁ by
          rw [one_add_pow_smul_congruenceMatrix ϖ (e + 1) ⟨k₁, hk₁'⟩, add_sub_cancel_left],
        show (k₂ : M₂(R)) - 1 = ϖ ^ (e + 1) • Y₂ by
          rw [one_add_pow_smul_congruenceMatrix ϖ (e + 1) ⟨k₂, hk₂'⟩, add_sub_cancel_left],
        smul_add]
    have hdet := congrArg Matrix.det hsum
    have hdet_map (A : M₂(R)) : (A.map (algebraMap R F)).det = algebraMap R F A.det :=
      (RingHom.map_det (algebraMap R F) A).symm
    have hLHS : (α.1 * M.map (algebraMap R F) * α⁻¹.1).det = algebraMap R F (-4) := by
      have hαdet : α.1.det * α⁻¹.1.det = 1 := by rw [← Matrix.det_mul, α.mul_inv, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hαdet, one_mul, hdet_map]; congr 1
      rw [show M = mat2 0 2 2 0 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, hu1_entry, hu2_entry, u₁Z, u₂Z], det_mat2]
      norm_num
    rw [hLHS, hdet_map, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at hdet
    have hle := (pow_dvd_of_associated hϖ h4).mp
      (dvd_neg.mp ⟨(Y₁ + Y₂).det, FaithfulSMul.algebraMap_injective R F hdet⟩); omega
/-- Concrete ramified dyadic DVR witness ($e = 2$, $n = 3$) on $\mathbb{Z}[i]_{(1+i)}$: a DVR $R$
with finite residue field, uniformizer $\varpi$ with $\varpi^2 \sim 2$, and $H \le \mathrm{SL}(2,
R)$ satisfying $(\mathrm{T}_3)$ that is not $\mathrm{GL}(2, \mathrm{Frac}(R))$-conjugate into
$\pm\mathrm{SL}(2, R, \mathfrak{p}^3)$. -/
theorem exists_ramified_dyadic_dvr_hasTraceCondition_not_gl_conj :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Finite (IsLocalRing.ResidueField R)) (ϖ : R),
      Irreducible ϖ ∧ Associated (ϖ ^ 2) (2 : R) ∧ ∃ H : Subgroup (SpecialLinearGroup (Fin 2) R),
        HasTraceCondition H ϖ 3 ∧ ¬ ∃ α : GL (Fin 2) (FractionRing R), ∀ h ∈ H,
          ∃ k ∈ congruenceSubgroupWithNeg ϖ 3,
            α * mapGL (FractionRing R) h * α⁻¹ = mapGL (FractionRing R) k := by
  let π : GaussianInt := ⟨1, 1⟩; have h2z : (2 : ZMod 2) = 0 := by decide
  let φ : GaussianInt →+* ZMod 2 :=
    { toFun := fun z ↦ (z.re : ZMod 2) + (z.im : ZMod 2), map_one' := by decide
      map_zero' := by simp
      map_mul' := fun x y ↦ by
        change (((x.re * y.re + (-1) * x.im * y.im : ℤ) : ZMod 2) +
          ((x.re * y.im + x.im * y.re : ℤ) : ZMod 2)) =
          ((x.re : ZMod 2) + (x.im : ZMod 2)) * ((y.re : ZMod 2) + (y.im : ZMod 2))
        push_cast; linear_combination -(x.im : ZMod 2) * (y.im : ZMod 2) * h2z
      map_add' := fun x y ↦ by
        change (((x.re + y.re : ℤ) : ZMod 2) + ((x.im + y.im : ℤ) : ZMod 2)) =
          ((x.re : ZMod 2) + (x.im : ZMod 2)) + ((y.re : ZMod 2) + (y.im : ZMod 2))
        push_cast; ring }
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨⟨c.val, 0⟩, by change ((c.val : ℤ) : ZMod 2) + ((0 : ℤ) : ZMod 2) = c; simp⟩
  have hker : RingHom.ker φ = Ideal.span {π} := by
    ext z; rw [RingHom.mem_ker, Ideal.mem_span_singleton]; refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re + z.im) 2).mp
        (by push_cast; exact hz : ((z.re + z.im : ℤ) : ZMod 2) = 0)
      exact ⟨⟨k, z.im - k⟩, by ext <;> [ (simp [π]; omega) ; simp [π] ]⟩
    · subst hw; change (((1 * w.re + (-1) * 1 * w.im : ℤ) : ZMod 2) +
        ((1 * w.im + 1 * w.re : ℤ) : ZMod 2)) = 0
      push_cast; linear_combination (w.re : ZMod 2) * h2z
  let P : Ideal GaussianInt := Ideal.span {π}
  have hPmax : P.IsMaximal := by
    change (Ideal.span {π}).IsMaximal; rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective φ hφ_surj
  have _ : P.IsPrime := hPmax.isPrime; have hPne : P ≠ ⊥ := fun hbot ↦ by
    have hmem : π ∈ (⊥ : Ideal GaussianInt) := hbot ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hmem; have : (1 : ℤ) = 0 := congrArg Zsqrtd.re hmem; norm_num at this
  let R := Localization.AtPrime P
  have _ : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain GaussianInt hPne R
  have hres_fin : Finite (IsLocalRing.ResidueField R) := Finite.of_equiv (ZMod 2)
    (((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hφ_surj)).symm.trans
      (IsLocalization.AtPrime.equivQuotMaximalIdeal P R).toRingEquiv).toEquiv
  let ϖ : R := algebraMap GaussianInt R π; have hϖ_irr : Irreducible ϖ := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal P R]; simp [P, ϖ, Ideal.map_span]
  have hassoc2 : Associated (ϖ ^ 2) (2 : R) := by
    let iu : GaussianIntˣ :=
      { val := ⟨0, 1⟩, inv := ⟨0, -1⟩, val_inv := by ext <;> decide, inv_val := by ext <;> decide }
    have hmap := congrArg (algebraMap GaussianInt R)
      (show π ^ 2 = (iu : GaussianInt) * 2 by ext <;> decide)
    rw [map_pow, map_mul, map_ofNat] at hmap
    refine ⟨Units.map (algebraMap GaussianInt R).toMonoidHom iu⁻¹, ?_⟩
    change ϖ ^ 2 * algebraMap GaussianInt R ((iu⁻¹ : GaussianIntˣ) : GaussianInt) = 2
    rw [hmap, mul_comm (algebraMap GaussianInt R (iu : GaussianInt)) 2, mul_assoc, ← map_mul,
      Units.mul_inv, map_one, mul_one]
  obtain ⟨hT, hnot⟩ := exists_hasTraceCondition_not_gl_conj_of_two_le (F := FractionRing R)
    hϖ_irr hassoc2 le_rfl
  exact ⟨R, inferInstance, inferInstance, inferInstance, hres_fin, ϖ, hϖ_irr, hassoc2,
    (congruenceSubgroup (2 : ℤ) 1).map (map (Int.castRingHom R)), hT, hnot⟩
/-- Positive witness: $\mathrm{SL}(2, \mathbb{Z}, 3)$ is nontrivial and meets $(\mathrm{T}_1)$. -/
theorem hasTraceCondition_int_three_witness :
    HasTraceCondition (congruenceSubgroup (3 : ℤ) 1) 3 1 ∧
      ∃ g ∈ congruenceSubgroup (3 : ℤ) 1, g ≠ 1 := by
  refine ⟨(hasTraceCondition_congruenceSubgroupWithNeg (3 : ℤ) 1).mono
    (congruenceSubgroup_le_congruenceSubgroupWithNeg 3 1), ⟨mat2 1 3 0 1, by simp [det_mat2]⟩,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun h ↦ by
      have h01 : (3 : ℤ) = 0 := by simpa using congrArg (fun M : SL₂(ℤ) ↦ M 0 1) h
      norm_num at h01⟩
/-- Negative witness: $\mathrm{SL}(2, \mathbb{Z})$ fails $(\mathrm{T}_1)$ relative to $3$. -/
theorem not_hasTraceCondition_top_int_three :
    ¬ HasTraceCondition (⊤ : Subgroup (SpecialLinearGroup (Fin 2) ℤ)) 3 1 := by
  intro hT; let S : SL₂(ℤ) := ⟨mat2 0 (-1) 1 0, by simp [det_mat2]⟩
  obtain ⟨ε, rfl | rfl, hdvd⟩ := hT S trivial <;> simp [S, Matrix.trace_fin_two] at hdvd
end Matrix.SpecialLinearGroup
