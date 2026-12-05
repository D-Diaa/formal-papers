module

public import PaperLib.RingTheory.BigCohenMacaulay.BartijnStrooker
public import PaperLib.RingTheory.BigCohenMacaulay.ModificationExtract

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Coordinate Algebras and Polynomial Witness Bridges

This helper module packages the explicit rank-`r` commutative `K`-algebra `CoordAlg K r c o μ`
together with the cleared-denominator evaluation bridges for `ModWitness` equations used in
equal-characteristic `0` descent.
-/

@[expose] public section

universe u

namespace BigCohenMacaulay

namespace EquicharZeroBcm

open IsLocalRing AlgebraModification RingTheory.Sequence

section CoordAlgebra

/-- Explicit rank-`r` `K`-algebra with coordinates `Fin r → K`, denominator `c`, unit `o / c`,
and multiplication `(a * b)_l = c⁻¹ * ∑ i j, a_i * b_j * μ_{ijl}`. -/
@[ext]
structure CoordAlg (K : Type u) (r : ℕ) (c : K) (o : Fin r → K)
    (μ : Fin r → Fin r → Fin r → K) where
  /-- Coordinate vector in `Fin r → K`. -/
  toFun : Fin r → K

/-- Unnormalized bilinear product `(a ⋆ b)_l = ∑ i j, a_i * b_j * μ_{ijl}` in any ring `B`. -/
def mulStar {B : Type*} [CommRing B] {r : ℕ} (μ : Fin r → Fin r → Fin r → B)
    (a b : Fin r → B) : Fin r → B :=
  fun l ↦ ∑ i : Fin r, ∑ j : Fin r, a i * b j * μ i j l

@[simp]
lemma mulStar_apply {B : Type*} [CommRing B] {r : ℕ} (μ : Fin r → Fin r → Fin r → B)
    (a b : Fin r → B) (l : Fin r) :
    mulStar μ a b l = ∑ i : Fin r, ∑ j : Fin r, a i * b j * μ i j l := rfl

/-- Unnormalized `n`-th power satisfying `powStar o μ v n = c^(2n+1) • (v / c)^n`. -/
def powStar {B : Type*} [CommRing B] {r : ℕ} (o : Fin r → B)
    (μ : Fin r → Fin r → Fin r → B) (v : Fin r → B) : ℕ → Fin r → B
  | 0 => o
  | n + 1 => mulStar μ (powStar o μ v n) v

@[simp] lemma powStar_zero {B : Type*} [CommRing B] {r : ℕ} (o : Fin r → B)
    (μ : Fin r → Fin r → Fin r → B) (v : Fin r → B) :
    powStar o μ v 0 = o := rfl

@[simp] lemma powStar_succ {B : Type*} [CommRing B] {r : ℕ} (o : Fin r → B)
    (μ : Fin r → Fin r → Fin r → B) (v : Fin r → B) (n : ℕ) :
    powStar o μ v (n + 1) = mulStar μ (powStar o μ v n) v := rfl

/-- Hypothesis bundle making `CoordAlg K r c o μ` a nontrivial commutative `K`-algebra. -/
structure CoordAlgSpec (K : Type u) [Field K] (r : ℕ) (c : K) (o : Fin r → K)
    (μ : Fin r → Fin r → Fin r → K) : Prop where
  /-- Rank is positive. -/
  r_pos : 0 < r
  /-- Denominator `c` is nonzero. -/
  c_ne_zero : c ≠ 0
  /-- Commutativity of structure constants. -/
  comm : ∀ i j l, μ i j l = μ j i l
  /-- Associativity of structure constants. -/
  assoc : ∀ i j k m, ∑ l, μ i j l * μ l k m = ∑ l, μ j k l * μ i l m
  /-- Left unit law with `o / c`. -/
  unit_left : ∀ j l, ∑ i, o i * μ i j l = if j = l then c ^ 2 else 0

section Instances

variable {K : Type u} [Field K] {r : ℕ} {c : K} {o : Fin r → K}
  {μ : Fin r → Fin r → Fin r → K}

noncomputable instance : Zero (CoordAlg K r c o μ) := ⟨⟨0⟩⟩

noncomputable instance : One (CoordAlg K r c o μ) := ⟨⟨fun l ↦ o l / c⟩⟩

noncomputable instance : Add (CoordAlg K r c o μ) :=
  ⟨fun a b ↦ ⟨fun l ↦ a.toFun l + b.toFun l⟩⟩

noncomputable instance : Neg (CoordAlg K r c o μ) :=
  ⟨fun a ↦ ⟨fun l ↦ -a.toFun l⟩⟩

noncomputable instance : Sub (CoordAlg K r c o μ) :=
  ⟨fun a b ↦ ⟨fun l ↦ a.toFun l - b.toFun l⟩⟩

noncomputable instance : Mul (CoordAlg K r c o μ) :=
  ⟨fun a b ↦ ⟨fun l ↦ c⁻¹ * mulStar μ a.toFun b.toFun l⟩⟩

noncomputable instance : SMul K (CoordAlg K r c o μ) :=
  ⟨fun k a ↦ ⟨fun l ↦ k * a.toFun l⟩⟩

lemma coordAlg_zero_toFun (l : Fin r) : (0 : CoordAlg K r c o μ).toFun l = 0 := rfl

lemma coordAlg_one_toFun (l : Fin r) :
    (1 : CoordAlg K r c o μ).toFun l = o l / c := rfl

lemma coordAlg_add_toFun (a b : CoordAlg K r c o μ) (l : Fin r) :
    (a + b).toFun l = a.toFun l + b.toFun l := rfl

lemma coordAlg_neg_toFun (a : CoordAlg K r c o μ) (l : Fin r) :
    (-a).toFun l = -a.toFun l := rfl

lemma coordAlg_sub_toFun (a b : CoordAlg K r c o μ) (l : Fin r) :
    (a - b).toFun l = a.toFun l - b.toFun l := rfl

lemma coordAlg_mul_toFun (a b : CoordAlg K r c o μ) (l : Fin r) :
    (a * b).toFun l = c⁻¹ * ∑ i : Fin r, ∑ j : Fin r, a.toFun i * b.toFun j * μ i j l := rfl

lemma coordAlg_smul_toFun (k : K) (a : CoordAlg K r c o μ) (l : Fin r) :
    (k • a).toFun l = k * a.toFun l := rfl

lemma coordAlg_mul_assoc (h : CoordAlgSpec K r c o μ)
    (a b d : CoordAlg K r c o μ) : (a * b) * d = a * (b * d) := by
  ext m
  simp only [coordAlg_mul_toFun, Finset.sum_mul, Finset.mul_sum]
  simp_rw [mul_assoc]
  have hL :
      (∑ x : Fin r, ∑ x_1 : Fin r, ∑ x_2 : Fin r, ∑ x_3 : Fin r,
        c⁻¹ * (c⁻¹ * (a.toFun x_2 * (b.toFun x_3 *
          (μ x_2 x_3 x * (d.toFun x_1 * μ x x_1 m)))))) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
        c⁻¹ * c⁻¹ * a.toFun i * b.toFun j * d.toFun k *
          ∑ l : Fin r, μ i j l * μ l k m := by
    rw [Finset.sum_comm]
    have h1 :
        (∑ x_1 : Fin r, ∑ x : Fin r, ∑ x_2 : Fin r, ∑ x_3 : Fin r,
          c⁻¹ * (c⁻¹ * (a.toFun x_2 * (b.toFun x_3 *
            (μ x_2 x_3 x * (d.toFun x_1 * μ x x_1 m)))))) =
        ∑ x_1 : Fin r, ∑ x_2 : Fin r, ∑ x_3 : Fin r, ∑ x : Fin r,
          c⁻¹ * c⁻¹ * a.toFun x_2 * b.toFun x_3 * d.toFun x_1 *
            (μ x_2 x_3 x * μ x x_1 m) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  have hR :
      (∑ x : Fin r, ∑ x_1 : Fin r, ∑ x_2 : Fin r, ∑ x_3 : Fin r,
        c⁻¹ * (a.toFun x * (c⁻¹ * (b.toFun x_2 * (d.toFun x_3 *
          (μ x_2 x_3 x_1 * μ x x_1 m)))))) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
        c⁻¹ * c⁻¹ * a.toFun i * b.toFun j * d.toFun k *
          ∑ l : Fin r, μ j k l * μ i l m := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h.assoc i j k m]

lemma coordAlg_one_mul (h : CoordAlgSpec K r c o μ)
    (a : CoordAlg K r c o μ) : (1 : CoordAlg K r c o μ) * a = a := by
  ext l
  simp only [coordAlg_mul_toFun, coordAlg_one_toFun]
  rw [Finset.sum_comm]
  have hsum : (∑ j : Fin r, ∑ i : Fin r, o i / c * a.toFun j * μ i j l) =
      ∑ j : Fin r, a.toFun j * c⁻¹ * (∑ i : Fin r, o i * μ i j l) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv]
    ring
  rw [hsum]
  have hl : (∑ j : Fin r, a.toFun j * c⁻¹ * (∑ i : Fin r, o i * μ i j l)) =
      a.toFun l * c⁻¹ * c ^ 2 := by
    rw [Finset.sum_eq_single l]
    · simp [h.unit_left l l]
    · intro j _ hj
      simp [h.unit_left j l, hj]
    · intro hl'
      exact absurd (Finset.mem_univ l) hl'
  rw [hl]
  have hc := h.c_ne_zero
  field_simp

lemma coordAlg_mul_comm (h : CoordAlgSpec K r c o μ)
    (a b : CoordAlg K r c o μ) : a * b = b * a := by
  ext l
  simp only [coordAlg_mul_toFun]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h.comm j i l]
  ring

/-- Commutative ring structure on `CoordAlg K r c o μ`. -/
@[instance_reducible]
noncomputable def coordAlgCommRing (h : CoordAlgSpec K r c o μ) :
    CommRing (CoordAlg K r c o μ) where
  add := (· + ·)
  add_assoc a b d := by ext l; exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext l; exact zero_add _
  add_zero a := by ext l; exact add_zero _
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext l; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by ext l; exact neg_add_cancel _
  add_comm a b := by ext l; exact add_comm _ _
  mul := (· * ·)
  mul_assoc := coordAlg_mul_assoc h
  zero_mul a := by
    ext l
    simp [coordAlg_mul_toFun, coordAlg_zero_toFun]
  mul_zero a := by
    ext l
    simp [coordAlg_mul_toFun, coordAlg_zero_toFun]
  one := 1
  one_mul := coordAlg_one_mul h
  mul_comm := coordAlg_mul_comm h
  mul_one a := by rw [coordAlg_mul_comm h, coordAlg_one_mul h]
  left_distrib a b d := by
    ext l
    simp only [coordAlg_mul_toFun, coordAlg_add_toFun]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib a b d := by
    ext l
    simp only [coordAlg_mul_toFun, coordAlg_add_toFun]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]

/-- `K`-algebra instance on `CoordAlg K r c o μ`. -/
lemma coordAlg_smul_mul (h : CoordAlgSpec K r c o μ) (k : K)
    (a b : CoordAlg K r c o μ) :
    let _ := coordAlgCommRing h
    (k • a) * b = k • (a * b) := by
  extract_lets _
  ext l
  rw [coordAlg_mul_toFun, coordAlg_smul_toFun, coordAlg_mul_toFun]
  simp only [Finset.mul_sum, coordAlg_smul_toFun]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma coordAlg_finset_sum_toFun {ι : Type} (h : CoordAlgSpec K r c o μ)
    (S : Finset ι) (F : ι → CoordAlg K r c o μ) (l : Fin r) :
    let _ := coordAlgCommRing h
    (∑ i ∈ S, F i).toFun l = ∑ i ∈ S, (F i).toFun l := by
  extract_lets _
  classical
  induction S using Finset.induction_on with
  | empty => simp [coordAlg_zero_toFun]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coordAlg_add_toFun, ih]

/-- `K`-algebra instance on `CoordAlg K r c o μ`. -/
@[instance_reducible]
noncomputable def coordAlgAlgebra (h : CoordAlgSpec K r c o μ) :
    @Algebra K (CoordAlg K r c o μ) _ (coordAlgCommRing h).toSemiring :=
  let _ := coordAlgCommRing h
  { smul := (· • ·)
    algebraMap :=
      { toFun := fun k ↦ k • (1 : CoordAlg K r c o μ)
        map_one' := by ext l; simp [coordAlg_smul_toFun, coordAlg_one_toFun]
        map_mul' k₁ k₂ := by
          rw [coordAlg_smul_mul h, one_mul]
          ext l
          simp only [coordAlg_smul_toFun]
          ring
        map_zero' := by ext l; simp [coordAlg_smul_toFun, coordAlg_zero_toFun]
        map_add' k₁ k₂ := by
          ext l
          simp [coordAlg_smul_toFun, coordAlg_add_toFun, add_mul] }
    commutes' k a := mul_comm _ _
    smul_def' k a := by
      change k • a = (k • (1 : CoordAlg K r c o μ)) * a
      rw [coordAlg_smul_mul h, one_mul] }

lemma coordAlg_nontrivial (h : CoordAlgSpec K r c o μ) :
    Nontrivial (CoordAlg K r c o μ) :=
  ⟨⟨⟨fun _ ↦ 1⟩, ⟨fun _ ↦ 0⟩, fun heq ↦
    one_ne_zero (congrFun (congrArg CoordAlg.toFun heq) ⟨0, h.r_pos⟩)⟩⟩

lemma coordAlg_pow_div {h : CoordAlgSpec K r c o μ} (v : Fin r → K) (n : ℕ) (l : Fin r) :
    let _ := coordAlgCommRing h
    ((⟨fun j ↦ v j / c⟩ : CoordAlg K r c o μ) ^ n).toFun l =
      powStar o μ v n l / c ^ (2 * n + 1) := by
  extract_lets instCR
  induction n generalizing l with
  | zero =>
    simp [powStar, coordAlg_one_toFun]
  | succ n ih =>
    rw [pow_succ, coordAlg_mul_toFun]
    have hc := h.c_ne_zero
    have hsum : (∑ i : Fin r, ∑ j : Fin r,
        ((⟨fun m ↦ v m / c⟩ : CoordAlg K r c o μ) ^ n).toFun i * (v j / c) * μ i j l) =
        (∑ i : Fin r, ∑ j : Fin r, powStar o μ v n i * v j * μ i j l) /
          (c ^ (2 * n + 1) * c) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := ih i
      simp only [div_eq_mul_inv] at h1
      rw [h1]
      ring
    rw [hsum, powStar]
    change c⁻¹ * (mulStar μ (powStar o μ v n) v l / (c ^ (2 * n + 1) * c)) =
      mulStar μ (powStar o μ v n) v l / c ^ (2 * (n + 1) + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, pow_succ, pow_succ]
    field_simp
    ring

end Instances

end CoordAlgebra

section PolynomialWitness

/-- Coefficient lookup of `r ∈ R` inside a finite list `z : Fin q → R`. -/
noncomputable def lookupCoeff {R : Type u} [DecidableEq R] (q : ℕ) (z : Fin q → R)
    (r : R) : Option (Fin q) :=
  (Finset.univ.filter (fun m : Fin q ↦ z m = r)).toList.head?

lemma lookupCoeff_spec {R : Type u} [DecidableEq R] [Zero R] {q : ℕ} {z : Fin q → R}
    (hz_surj : ∀ r, r = 0 ∨ ∃ m : Fin q, z m = r) {r : R} (hr : r ≠ 0) :
    ∃ m : Fin q, lookupCoeff q z r = some m ∧ z m = r := by
  classical
  have hmem : ∃ m : Fin q, z m = r := (hz_surj r).resolve_left hr
  let s := Finset.univ.filter (fun m : Fin q ↦ z m = r)
  have hs_ne : s.toList ≠ [] := by
    obtain ⟨m, hm⟩ := hmem
    intro hnil
    have h1 : m ∈ s.toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    rw [hnil] at h1
    simp at h1
  cases hl : s.toList with
  | nil => exact absurd hl hs_ne
  | cons m tl =>
    refine ⟨m, ?_, ?_⟩
    · simp [lookupCoeff, s, hl]
    · have hm_mem : m ∈ s.toList := by rw [hl]; exact List.mem_cons_self
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hm_mem)).2

/-- Finite set of monomials containing the support of both sides of `w.stepEq t` in any ring. -/
noncomputable def suppStep {R : Type u} [CommRing R] {x : List R} {B₀ : Type u} [CommRing B₀]
    [Algebra R B₀] (w : ModWitness R x B₀) (t : Fin w.len) :
    Finset (VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) := by
  classical
  exact (w.stepA t).support ∪
    (Finset.univ.biUnion fun j : Fin (w.idx t).val ↦ (w.stepR t j).support) ∪
    (Finset.univ.biUnion fun s : Fin t.val ↦
      let hs : s.val < w.len := lt_trans s.isLt t.isLt
      let hst : s.val ≤ t.val := le_of_lt s.isLt
      let A_s_supp := (w.stepA ⟨s.val, hs⟩).support.image
        (Finsupp.mapDomain (varLift w.idx (hs := le_of_lt hs) (ht := le_of_lt t.isLt) hst))
      let X_supp : Finset (VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :=
        Finset.univ.image fun j : Fin (w.idx ⟨s.val, hs⟩).val ↦ Finsupp.single ⟨s, j⟩ 1
      (w.stepH t s).support.biUnion fun α ↦ (A_s_supp ∪ X_supp).image (α + ·))

/-- Finite set of monomials containing the support of both sides of `w.solEq` in any ring. -/
noncomputable def suppSol {R : Type u} [CommRing R] {x : List R} {B₀ : Type u} [CommRing B₀]
    [Algebra R B₀] (w : ModWitness R x B₀) :
    Finset (VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) := by
  classical
  exact {0} ∪
    (Finset.univ.biUnion fun k : Fin x.length ↦ (w.solQ k).support) ∪
    (Finset.univ.biUnion fun t : Fin w.len ↦
      let A_t_supp := (w.stepA t).support.image
        (Finsupp.mapDomain
          (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt)))
      let X_supp : Finset (VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :=
        Finset.univ.image fun j : Fin (w.idx t).val ↦ Finsupp.single ⟨t, j⟩ 1
      (w.solK t).support.biUnion fun α ↦ (A_t_supp ∪ X_supp).image (α + ·))

/-- Push a polynomial `P : MvPolynomial σ B₀` into `MvPolynomial σ B₁` coefficientwise along
`f : B₀ → B₁` (requiring `f 0 = 0`). -/
noncomputable def mapPolyCoeff {σ : Type*} {B₀ B₁ : Type*} [CommRing B₀] [CommRing B₁]
    (f : B₀ → B₁) (P : MvPolynomial σ B₀) : MvPolynomial σ B₁ :=
  ∑ α ∈ P.support, MvPolynomial.monomial α (f (P.coeff α))

lemma mapPolyCoeff_eq_sum {σ : Type*} {B₀ B₁ : Type*} [CommRing B₀] [CommRing B₁]
    (f : B₀ → B₁) (P : MvPolynomial σ B₀) :
    mapPolyCoeff f P = ∑ α ∈ P.support, MvPolynomial.monomial α (f (P.coeff α)) := rfl

lemma coeff_mapPolyCoeff {σ : Type*} {B₀ B₁ : Type*} [CommRing B₀] [CommRing B₁]
    (f : B₀ → B₁) (hf0 : f 0 = 0) (P : MvPolynomial σ B₀) (α : σ →₀ ℕ) :
    (mapPolyCoeff f P).coeff α = f (P.coeff α) := by
  classical
  rw [mapPolyCoeff, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [hβα]
    · intro hnot
      exact absurd hα hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hα, hf0]
    · intro β hβ
      have hne : β ≠ α := fun heq ↦ hα (heq ▸ hβ)
      simp [hne]

lemma coeff_rename_mapPolyCoeff {σ τ B₀ B₁ : Type*} [CommRing B₀] [CommRing B₁]
    [DecidableEq τ] (g : B₀ → B₁) (f : σ → τ)
    (P : MvPolynomial σ B₀) (γ : τ →₀ ℕ) :
    (MvPolynomial.rename f (mapPolyCoeff g P)).coeff γ =
      ∑ β ∈ P.support, if Finsupp.mapDomain f β = γ then g (P.coeff β) else 0 := by
  rw [mapPolyCoeff, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]

lemma stepEq_of_coeff_supp {R : Type u} [CommRing R] {x : List R} {B₀ : Type u} [CommRing B₀]
    [Algebra R B₀] (w : ModWitness R x B₀) {B₁ : Type u} [CommRing B₁]
    (f : B₀ → B₁) (hf0 : f 0 = 0) (x₁ : Fin x.length → B₁) (t : Fin w.len)
    (hcoeff : ∀ α ∈ suppStep w t,
      (MvPolynomial.C (x₁ (w.idx t)) * mapPolyCoeff f (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
            mapPolyCoeff f (w.stepR t j)).coeff α =
      (∑ s : Fin t.val,
        mapPolyCoeff f (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff f (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                MvPolynomial.X ⟨s, j⟩)).coeff α) :
    MvPolynomial.C (x₁ (w.idx t)) * mapPolyCoeff f (w.stepA t) -
      ∑ j : Fin (w.idx t).val,
        MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
          mapPolyCoeff f (w.stepR t j) =
    ∑ s : Fin t.val,
      mapPolyCoeff f (w.stepH t s) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
              (le_of_lt s.isLt))
            (mapPolyCoeff f (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
          ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
            MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
              (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
              MvPolynomial.X ⟨s, j⟩) := by
  classical
  ext α
  by_cases hα : α ∈ suppStep w t
  · exact hcoeff α hα
  · have hlhs :
        (MvPolynomial.C (x₁ (w.idx t)) * mapPolyCoeff f (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
              mapPolyCoeff f (w.stepR t j)).coeff α = 0 := by
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
        coeff_mapPolyCoeff f hf0]
      have hA : (w.stepA t).coeff α = 0 := MvPolynomial.notMem_support_iff.mp fun hm ↦
        hα (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hR : ∀ j : Fin (w.idx t).val, (w.stepR t j).coeff α = 0 := fun j ↦
        MvPolynomial.notMem_support_iff.mp fun hm ↦
          hα (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hm⟩)))
      simp [hA, hR, hf0]
    have hrhs :
        (∑ s : Fin t.val,
          mapPolyCoeff f (w.stepH t s) *
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                  (le_of_lt s.isLt))
                (mapPolyCoeff f (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
              ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
                MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
                  (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                  MvPolynomial.X ⟨s, j⟩)).coeff α = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases hp1 : p.1 ∈ (w.stepH t s).support
      · have hp2_zero :
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                  (le_of_lt s.isLt))
                (mapPolyCoeff f (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
              ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
                MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
                  (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                  MvPolynomial.X ⟨s, j⟩).coeff p.2 = 0 := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
          have hren :
              (MvPolynomial.rename
                  (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                    (ht := le_of_lt t.isLt) (le_of_lt s.isLt))
                  (mapPolyCoeff f
                    (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩))).coeff p.2 = 0 := by
            rw [coeff_rename_mapPolyCoeff]
            refine Finset.sum_eq_zero fun β hβ ↦ ?_
            split_ifs with hmap
            · exfalso
              apply hα
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩⟩)
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨β, hβ, hmap⟩)
              · exact Finset.mem_antidiagonal.mp hp
            · rfl
          have hX : ∀ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              (MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                MvPolynomial.X (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt))).coeff p.2 =
                0 := by
            intro j
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            split_ifs with hpeq
            · exfalso
              apply hα
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hpeq⟩)
              · exact Finset.mem_antidiagonal.mp hp
            · exact mul_zero _
          simp [hren, hX]
        rw [hp2_zero, mul_zero]
      · have hp1_zero : (mapPolyCoeff f (w.stepH t s)).coeff p.1 = 0 := by
          rw [coeff_mapPolyCoeff f hf0, MvPolynomial.notMem_support_iff.mp hp1, hf0]
        rw [hp1_zero, zero_mul]
    rw [hlhs, hrhs]

lemma solEq_of_coeff_supp {R : Type u} [CommRing R] {x : List R} {B₀ : Type u} [CommRing B₀]
    [Algebra R B₀] (w : ModWitness R x B₀) {B₁ : Type u} [CommRing B₁]
    (f : B₀ → B₁) (hf0 : f 0 = 0) (x₁ : Fin x.length → B₁)
    (hcoeff : ∀ α ∈ suppSol w,
      ((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) B₁) -
        ∑ k : Fin x.length, MvPolynomial.C (x₁ k) * mapPolyCoeff f (w.solQ k)).coeff α =
      (∑ t : Fin w.len,
        mapPolyCoeff f (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff f (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                MvPolynomial.X ⟨t, j⟩)).coeff α) :
    (1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) B₁) -
      ∑ k : Fin x.length, MvPolynomial.C (x₁ k) * mapPolyCoeff f (w.solQ k) =
    ∑ t : Fin w.len,
      mapPolyCoeff f (w.solK t) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (mapPolyCoeff f (w.stepA t)) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
              MvPolynomial.X ⟨t, j⟩) := by
  classical
  ext α
  by_cases hα : α ∈ suppSol w
  · exact hcoeff α hα
  · have hα0 : α ≠ 0 := fun h0 ↦ hα (h0 ▸ Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_singleton_self 0)))
    have hlhs :
        ((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) B₁) -
          ∑ k : Fin x.length, MvPolynomial.C (x₁ k) * mapPolyCoeff f (w.solQ k)).coeff α =
          0 := by
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, coeff_mapPolyCoeff f hf0]
      have hQ : ∀ k : Fin x.length, (w.solQ k).coeff α = 0 := fun k ↦
        MvPolynomial.notMem_support_iff.mp fun hm ↦
          hα (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hm⟩)))
      simp [hα0.symm, hQ, hf0]
    have hrhs :
        (∑ t : Fin w.len,
          mapPolyCoeff f (w.solK t) *
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
                (mapPolyCoeff f (w.stepA t)) -
              ∑ j : Fin (w.idx t).val,
                MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                  MvPolynomial.X ⟨t, j⟩)).coeff α = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases hp1 : p.1 ∈ (w.solK t).support
      · have hp2_zero :
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
                (mapPolyCoeff f (w.stepA t)) -
              ∑ j : Fin (w.idx t).val,
                MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                  MvPolynomial.X ⟨t, j⟩).coeff p.2 = 0 := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
          have hren :
              (MvPolynomial.rename
                  (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
                  (mapPolyCoeff f (w.stepA t))).coeff p.2 = 0 := by
            rw [coeff_rename_mapPolyCoeff]
            refine Finset.sum_eq_zero fun β hβ ↦ ?_
            split_ifs with hmap
            · exfalso
              apply hα
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩⟩)
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨β, hβ, hmap⟩)
              · exact Finset.mem_antidiagonal.mp hp
            · rfl
          have hX : ∀ j : Fin (w.idx t).val,
              (MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                MvPolynomial.X (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len))).coeff p.2 =
                0 := by
            intro j
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            split_ifs with hpeq
            · exfalso
              apply hα
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hpeq⟩)
              · exact Finset.mem_antidiagonal.mp hp
            · exact mul_zero _
          simp [hren, hX]
        rw [hp2_zero, mul_zero]
      · have hp1_zero : (mapPolyCoeff f (w.solK t)).coeff p.1 = 0 := by
          rw [coeff_mapPolyCoeff f hf0, MvPolynomial.notMem_support_iff.mp hp1, hf0]
        rw [hp1_zero, zero_mul]
    rw [hlhs, hrhs]

/-- Abstract formula linking cleared-denominator step equation to `CoordAlg` coefficients. -/
lemma stepEq_coordAlg_bridge {R : Type u} [CommRing R] {x : List R} (w : ModWitness R x R)
    {B K : Type u} [CommRing B] [Field K] (toK : B →+* K) {r : ℕ}
    {c : B} {o : Fin r → B} {μ : Fin r → Fin r → Fin r → B}
    (hspec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l)))
    (xd : Fin x.length → B) (f : R → Fin r → B) (hf0 : f 0 = 0)
    (t : Fin w.len) (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l : Fin r) :
    let _ := coordAlgCommRing hspec
    let _ := coordAlgAlgebra hspec
    let E := CoordAlg K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
    let g : R → E := fun y ↦ ⟨fun l' ↦ toK (f y l') / toK c⟩
    let xE : Fin x.length → E := fun k ↦ algebraMap K E (toK (xd k))
    toK (c ^ 2 * xd (w.idx t) * f ((w.stepA t).coeff α) l -
      (∑ j : Fin (w.idx t).val,
        c ^ 2 * xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ * f ((w.stepR t j).coeff α) l) -
      (∑ s : Fin t.val, ∑ p ∈ Finset.antidiagonal α,
        ((mulStar μ (f ((w.stepH t s).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
              f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
            else 0) l) -
        (∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
          if p.2 = Finsupp.single
              (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
            c ^ 2 * xd ⟨j.val, lt_trans j.isLt
              (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ * f ((w.stepH t s).coeff p.1) l
          else 0)))) =
      (((MvPolynomial.C (xE (w.idx t)) * mapPolyCoeff g (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (xE ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
            mapPolyCoeff g (w.stepR t j)) -
      ∑ s : Fin t.val,
        mapPolyCoeff g (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff g (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (xE ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                MvPolynomial.X (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)))).coeff
          α).toFun l * (toK c) ^ 3 := by
  classical
  extract_lets instCR instAlg E g xE
  have hg0 : g 0 = 0 := by ext l'; simp [g, hf0, coordAlg_zero_toFun]
  have hcK := hspec.c_ne_zero
  have hscale : ∀ (k : Fin x.length) (r' : R),
      toK (c ^ 2 * xd k * f r' l) = (xE k * g r').toFun l * (toK c) ^ 3 := by
    intro k r'
    have hsm : xE k * g r' = toK (xd k) • g r' := by
      simpa only [xE] using (Algebra.smul_def (R := K) (A := E) (toK (xd k)) (g r')).symm
    rw [hsm, coordAlg_smul_toFun]
    simp only [map_mul, map_pow, g]
    field_simp
  have hmul : ∀ (v₁ v₂ : Fin r → B),
      toK (mulStar μ v₁ v₂ l) =
        ((⟨fun l' ↦ toK (v₁ l') / toK c⟩ : E) *
          ⟨fun l' ↦ toK (v₂ l') / toK c⟩).toFun l * (toK c) ^ 3 := by
    intro v₁ v₂
    rw [coordAlg_mul_toFun]
    simp only [mulStar, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [MvPolynomial.coeff_sub, coordAlg_sub_toFun, sub_mul]
  simp only [map_sub, map_sum]
  congr 1
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
      coeff_mapPolyCoeff g hg0, coordAlg_sub_toFun, sub_mul, hscale]
    congr 1
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, coeff_mapPolyCoeff g hg0, hscale]
  · rw [MvPolynomial.coeff_sum]
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.coeff_mul]
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_mapPolyCoeff g hg0, MvPolynomial.coeff_sub, mul_sub, coordAlg_sub_toFun, sub_mul]
    congr 1
    · rw [coeff_rename_mapPolyCoeff]
      let rhsVec : Fin r → B := fun l' ↦
        ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
            f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
          else 0
      have hrhs_eq : (∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
            g ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β)
          else 0) = ⟨fun l' ↦ toK (rhsVec l') / toK c⟩ := by
        ext l'
        erw [coordAlg_finset_sum_toFun hspec]
        simp only [rhsVec, map_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs <;> simp [g, coordAlg_zero_toFun, div_eq_mul_inv]
      rw [hrhs_eq]
      exact hmul _ rhsVec
    · rw [MvPolynomial.coeff_sum, Finset.mul_sum]
      erw [coordAlg_finset_sum_toFun hspec]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases hp2 : p.2 = Finsupp.single
          (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1
      · simp only [hp2, ↓reduceIte, mul_one]
        rw [mul_comm (g ((w.stepH t s).coeff p.1)),
          hscale ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ _]
      · simp only [hp2, Ne.symm hp2, ↓reduceIte, mul_zero, map_zero, coordAlg_zero_toFun,
          zero_mul]

/-- Abstract formula linking cleared-denominator `solEq` to `CoordAlg` coefficients. -/
lemma solEq_coordAlg_bridge {R : Type u} [CommRing R] {x : List R} (w : ModWitness R x R)
    {B K : Type u} [CommRing B] [Field K] (toK : B →+* K) {r : ℕ}
    {c : B} {o : Fin r → B} {μ : Fin r → Fin r → Fin r → B}
    (hspec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l)))
    (xd : Fin x.length → B) (f : R → Fin r → B) (hf0 : f 0 = 0)
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l : Fin r) :
    let _ := coordAlgCommRing hspec
    let _ := coordAlgAlgebra hspec
    let E := CoordAlg K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
    let g : R → E := fun y ↦ ⟨fun l' ↦ toK (f y l') / toK c⟩
    let xE : Fin x.length → E := fun k ↦ algebraMap K E (toK (xd k))
    toK ((if α = 0 then c ^ 2 * o l else 0) -
      (∑ k' : Fin x.length, c ^ 2 * xd k' * f ((w.solQ k').coeff α) l) -
      (∑ t : Fin w.len, ∑ p ∈ Finset.antidiagonal α,
        ((mulStar μ (f ((w.solK t).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA t).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
                (le_of_lt t.isLt)) β = p.2 then
              f ((w.stepA t).coeff β) l'
            else 0) l) -
        (∑ j : Fin (w.idx t).val,
          if p.2 = Finsupp.single
              (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
            c ^ 2 * xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ * f ((w.solK t).coeff p.1) l
          else 0)))) =
      ((((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E) -
        ∑ k' : Fin x.length, MvPolynomial.C (xE k') * mapPolyCoeff g (w.solQ k')) -
      ∑ t : Fin w.len,
        mapPolyCoeff g (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff g (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (xE ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                MvPolynomial.X (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)))).coeff
          α).toFun l * (toK c) ^ 3 := by
  classical
  extract_lets instCR instAlg E g xE
  have hg0 : g 0 = 0 := by ext l'; simp [g, hf0, coordAlg_zero_toFun]
  have hcK := hspec.c_ne_zero
  have hscale : ∀ (k : Fin x.length) (r' : R),
      toK (c ^ 2 * xd k * f r' l) = (xE k * g r').toFun l * (toK c) ^ 3 := by
    intro k r'
    have hsm : xE k * g r' = toK (xd k) • g r' := by
      simpa only [xE] using (Algebra.smul_def (R := K) (A := E) (toK (xd k)) (g r')).symm
    rw [hsm, coordAlg_smul_toFun]
    simp only [map_mul, map_pow, g]
    field_simp
  have hmul : ∀ (v₁ v₂ : Fin r → B),
      toK (mulStar μ v₁ v₂ l) =
        ((⟨fun l' ↦ toK (v₁ l') / toK c⟩ : E) *
          ⟨fun l' ↦ toK (v₂ l') / toK c⟩).toFun l * (toK c) ^ 3 := by
    intro v₁ v₂
    rw [coordAlg_mul_toFun]
    simp only [mulStar, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [MvPolynomial.coeff_sub, coordAlg_sub_toFun, sub_mul]
  simp only [map_sub, map_sum]
  congr 1
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_sum,
      coordAlg_sub_toFun, sub_mul]
    congr 1
    · by_cases h0 : α = 0
      · subst h0
        simp [coordAlg_one_toFun]
        field_simp
      · simp only [h0, Ne.symm h0, ↓reduceIte, map_zero, coordAlg_zero_toFun, zero_mul]
    · erw [coordAlg_finset_sum_toFun hspec]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, coeff_mapPolyCoeff g hg0, hscale]
  · rw [MvPolynomial.coeff_sum]
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [MvPolynomial.coeff_mul]
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_mapPolyCoeff g hg0, MvPolynomial.coeff_sub, mul_sub, coordAlg_sub_toFun, sub_mul]
    congr 1
    · rw [coeff_rename_mapPolyCoeff]
      let rhsVec : Fin r → B := fun l' ↦
        ∑ β ∈ (w.stepA t).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
              (le_of_lt t.isLt)) β = p.2 then
            f ((w.stepA t).coeff β) l'
          else 0
      have hrhs_eq : (∑ β ∈ (w.stepA t).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
              (le_of_lt t.isLt)) β = p.2 then
            g ((w.stepA t).coeff β)
          else 0) = ⟨fun l' ↦ toK (rhsVec l') / toK c⟩ := by
        ext l'
        erw [coordAlg_finset_sum_toFun hspec]
        simp only [rhsVec, map_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs <;> simp [g, coordAlg_zero_toFun, div_eq_mul_inv]
      rw [hrhs_eq]
      exact hmul _ rhsVec
    · rw [MvPolynomial.coeff_sum, Finset.mul_sum]
      erw [coordAlg_finset_sum_toFun hspec]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases hp2 : p.2 = Finsupp.single
          (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1
      · simp only [hp2, ↓reduceIte, mul_one]
        rw [mul_comm (g ((w.solK t).coeff p.1)),
          hscale ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ _]
      · simp only [hp2, Ne.symm hp2, ↓reduceIte, mul_zero, map_zero, coordAlg_zero_toFun,
          zero_mul]

lemma isAdicComplete_of_radical_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] {I : Ideal R}
    (hle : I ≤ maximalIdeal R) (hrad : I.radical = maximalIdeal R) :
    IsAdicComplete I R := by
  obtain ⟨N₁, hN₁⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge
    (IsNoetherian.noetherian (maximalIdeal R))
  have hpow : maximalIdeal R ^ max N₁ 1 ≤ I :=
    (Ideal.pow_le_pow_right (le_max_left N₁ 1)).trans hN₁
  have hk : max N₁ 1 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₁ 1))
  exact (BartijnStrooker.isAdicComplete_iff_of_le_of_pow_le (R := R) hk hle hpow).mpr ‹_›

lemma eval_int_coordAlg_eq_zero {A K R : Type u} [CommRing A] [Field K] [Algebra A K]
    [CommRing R] [Algebra A R] {r : ℕ} {c : A} {o : Fin r → A} {μ : Fin r → Fin r → Fin r → A}
    (hK_spec : CoordAlgSpec K r (algebraMap A K c) (fun l ↦ algebraMap A K (o l))
      (fun i j l ↦ algebraMap A K (μ i j l)))
    {zm : R} {coords_zm : Fin r → A}
    {Pz : Polynomial A} (hPz_monic : Pz.Monic)
    (hPz_eval : Polynomial.eval₂ (algebraMap A R) zm Pz = 0) :
    let _ := coordAlgCommRing hK_spec
    let _ := coordAlgAlgebra hK_spec
    ∀ (repR : R →+* CoordAlg K r (algebraMap A K c) (fun l ↦ algebraMap A K (o l))
      (fun i j l ↦ algebraMap A K (μ i j l))),
      (∀ a : A, repR (algebraMap A R a) = algebraMap K _ (algebraMap A K a)) →
      repR zm = ⟨fun l ↦ algebraMap A K (coords_zm l) / algebraMap A K c⟩ →
      ∀ l : Fin r,
        algebraMap A K (powStar o μ coords_zm Pz.natDegree l +
          ∑ e : Fin Pz.natDegree, Pz.coeff e.val * c ^ (2 * (Pz.natDegree - e.val)) *
            powStar o μ coords_zm e.val l) = 0 := by
  extract_lets instCR instAlg
  intro repR hrepR_alg hrep_zm l
  let toK : A →+* K := algebraMap A K
  let deg := Pz.natDegree
  have hP_K : ((repR zm) ^ deg +
      ∑ e : Fin deg, algebraMap K _ (toK (Pz.coeff e.val)) * (repR zm) ^ e.val).toFun l = 0 := by
    have hrep_poly := congrArg repR hPz_eval
    rw [map_zero, Polynomial.hom_eval₂] at hrep_poly
    have hsum_deg : Polynomial.eval₂ (repR.comp (algebraMap A R)) (repR zm) Pz =
        (repR zm) ^ deg +
        ∑ e : Fin deg, algebraMap K _ (toK (Pz.coeff e.val)) * (repR zm) ^ e.val := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        Polynomial.coeff_natDegree, hPz_monic.leadingCoeff, map_one, one_mul, add_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun e ↦
        algebraMap K _ (toK (Pz.coeff e)) * (repR zm) ^ e)]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      simp only [RingHom.comp_apply, hrepR_alg]
      rfl
    have h0 := congrArg CoordAlg.toFun hrep_poly
    rw [hsum_deg] at h0
    exact congrFun h0 l
  have hcK : toK c ≠ 0 := hK_spec.c_ne_zero
  have hmul_zero := congrArg (· * (toK c) ^ (2 * deg + 1)) hP_K
  rw [zero_mul, coordAlg_add_toFun, add_mul] at hmul_zero
  have hdiv : ∀ (n' : ℕ) (l' : Fin r),
      powStar (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
        (fun j ↦ toK (coords_zm j)) n' l' =
        toK (powStar o μ coords_zm n' l') := by
    intro n'
    induction n' with
    | zero => intro l'; simp [powStar]
    | succ k'' ih =>
      intro l'
      simp only [powStar, mulStar, map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [ih a]
  have hpow_lift : ∀ n' : ℕ,
      ((repR zm ^ n').toFun l) * (toK c) ^ (2 * n' + 1) =
        toK (powStar o μ coords_zm n' l) := by
    intro n'
    rw [hrep_zm, coordAlg_pow_div, hdiv n' l]
    change (toK (powStar o μ coords_zm n' l) / toK c ^ (2 * n' + 1)) * toK c ^ (2 * n' + 1) = _
    field_simp
  have hpow_sum :
      (∑ e : Fin deg, algebraMap K _ (toK (Pz.coeff e.val)) * (repR zm) ^ e.val).toFun l *
        (toK c) ^ (2 * deg + 1) =
      ∑ e : Fin deg,
        toK (Pz.coeff e.val) * toK c ^ (2 * (deg - e.val)) *
          toK (powStar o μ coords_zm e.val l) := by
    have hfin_sum : (∑ e : Fin deg,
        algebraMap K _ (toK (Pz.coeff e.val)) * (repR zm) ^ e.val).toFun l =
        ∑ e : Fin deg, toK (Pz.coeff e.val) * ((repR zm) ^ e.val).toFun l := by
      clear hmul_zero
      induction (Finset.univ : Finset (Fin deg)) using Finset.induction_on with
      | empty => simp [coordAlg_zero_toFun]
      | @insert e s he ih =>
        rw [Finset.sum_insert he, Finset.sum_insert he, coordAlg_add_toFun, ih]
        congr 1
        have hsm : algebraMap K (CoordAlg K r (toK c) (fun l ↦ toK (o l))
            (fun i j l ↦ toK (μ i j l))) (toK (Pz.coeff e.val)) * (repR zm) ^ e.val =
            toK (Pz.coeff e.val) • ((repR zm) ^ e.val) :=
          (Algebra.smul_def (toK (Pz.coeff e.val)) ((repR zm) ^ e.val)).symm
        rw [hsm, coordAlg_smul_toFun]
    rw [hfin_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hexp : 2 * deg + 1 = 2 * (deg - e.val) + (2 * e.val + 1) := by omega
    have hlft := hpow_lift e.val
    calc toK (Pz.coeff e.val) * ((repR zm) ^ e.val).toFun l * (toK c) ^ (2 * deg + 1)
        = toK (Pz.coeff e.val) * (toK c) ^ (2 * (deg - e.val)) *
            (((repR zm) ^ e.val).toFun l * (toK c) ^ (2 * e.val + 1)) := by
          rw [hexp, pow_add]; ring
      _ = _ := by rw [hlft]
  rw [hpow_lift deg, hpow_sum] at hmul_zero
  simpa only [toK, map_add, map_sum, map_mul, map_pow] using hmul_zero

lemma stepEq_coordAlg_eq_zero {R : Type u} [CommRing R] {x : List R} (w : ModWitness R x R)
    {B K : Type u} [CommRing B] [Field K] (toK : B →+* K) {r : ℕ}
    {c : B} {o : Fin r → B} {μ : Fin r → Fin r → Fin r → B}
    (hspec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l)))
    (xd : Fin x.length → B) (f : R → Fin r → B) (hf0 : f 0 = 0)
    (t : Fin w.len) (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l : Fin r) :
    let _ := coordAlgCommRing hspec
    let _ := coordAlgAlgebra hspec
    let E := CoordAlg K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
    ∀ (repR : R →+* E),
      (∀ y : R, repR y = ⟨fun l' ↦ toK (f y l') / toK c⟩) →
      (∀ k' : Fin x.length, algebraMap K E (toK (xd k')) = repR x[k']) →
      toK (c ^ 2 * xd (w.idx t) * f ((w.stepA t).coeff α) l -
        (∑ j : Fin (w.idx t).val,
          c ^ 2 * xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ * f ((w.stepR t j).coeff α) l) -
        (∑ s : Fin t.val, ∑ p ∈ Finset.antidiagonal α,
          ((mulStar μ (f ((w.stepH t s).coeff p.1))
            (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
              if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                  (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
                f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
              else 0) l) -
          (∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
            if p.2 = Finsupp.single
                (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
              c ^ 2 * xd ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ * f ((w.stepH t s).coeff p.1) l
            else 0)))) = 0 := by
  extract_lets instCR instAlg E
  intro repR hrep_fun hrep_x
  rw [stepEq_coordAlg_bridge w toK hspec xd f hf0 t α l]
  have hmap_id : ∀ {σ : Type} (P : MvPolynomial σ R),
      mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) P =
        MvPolynomial.map repR P := fun P ↦ by
    ext α'
    rw [coeff_mapPolyCoeff _ (by ext l'; simp [hf0, coordAlg_zero_toFun]),
      MvPolynomial.coeff_map, hrep_fun]
  have hstep_map := congrArg (MvPolynomial.map repR) (w.stepEq t)
  simp only [map_sub, map_mul, map_sum, MvPolynomial.map_C, MvPolynomial.map_rename,
    MvPolynomial.map_X] at hstep_map
  have hzero :
      ((MvPolynomial.C (algebraMap K E (toK (xd (w.idx t)))) *
          mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (algebraMap K E (toK (xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
            mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.stepR t j)) -
      ∑ s : Fin t.val,
        mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E))
                (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (algebraMap K E (toK (xd ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩))) *
                MvPolynomial.X (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)))) = 0 := by
    simp only [hmap_id, hrep_x]
    rw [sub_eq_zero]
    exact hstep_map
  have hcz : (0 : MvPolynomial (VarIdx w.idx t.val (le_of_lt t.isLt)) E).coeff α = 0 := by simp
  rw [hzero, hcz, coordAlg_zero_toFun, zero_mul]

lemma solEq_coordAlg_eq_zero {R : Type u} [CommRing R] {x : List R} (w : ModWitness R x R)
    {B K : Type u} [CommRing B] [Field K] (toK : B →+* K) {r : ℕ}
    {c : B} {o : Fin r → B} {μ : Fin r → Fin r → Fin r → B}
    (hspec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l)))
    (xd : Fin x.length → B) (f : R → Fin r → B) (hf0 : f 0 = 0)
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l : Fin r) :
    let _ := coordAlgCommRing hspec
    let _ := coordAlgAlgebra hspec
    let E := CoordAlg K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
    ∀ (repR : R →+* E),
      (∀ y : R, repR y = ⟨fun l' ↦ toK (f y l') / toK c⟩) →
      (∀ k' : Fin x.length, algebraMap K E (toK (xd k')) = repR x[k']) →
      toK ((if α = 0 then c ^ 2 * o l else 0) -
        (∑ k' : Fin x.length, c ^ 2 * xd k' * f ((w.solQ k').coeff α) l) -
        (∑ t : Fin w.len, ∑ p ∈ Finset.antidiagonal α,
          ((mulStar μ (f ((w.solK t).coeff p.1))
            (fun l' ↦ ∑ β ∈ (w.stepA t).support,
              if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
                  (le_of_lt t.isLt)) β = p.2 then
                f ((w.stepA t).coeff β) l'
              else 0) l) -
          (∑ j : Fin (w.idx t).val,
            if p.2 = Finsupp.single
                (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
              c ^ 2 * xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ * f ((w.solK t).coeff p.1) l
            else 0)))) = 0 := by
  extract_lets instCR instAlg E
  intro repR hrep_fun hrep_x
  rw [solEq_coordAlg_bridge w toK hspec xd f hf0 α l]
  have hmap_id : ∀ {σ : Type} (P : MvPolynomial σ R),
      mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) P =
        MvPolynomial.map repR P := fun P ↦ by
    ext α'
    rw [coeff_mapPolyCoeff _ (by ext l'; simp [hf0, coordAlg_zero_toFun]),
      MvPolynomial.coeff_map, hrep_fun]
  have hsol_map := congrArg (MvPolynomial.map repR) w.solEq
  simp only [map_sub, map_one, map_mul, map_sum, MvPolynomial.map_C, MvPolynomial.map_rename,
    MvPolynomial.map_X] at hsol_map
  have hzero :
      (((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E) -
        ∑ k' : Fin x.length, MvPolynomial.C (algebraMap K E (toK (xd k'))) *
          mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.solQ k')) -
      ∑ t : Fin w.len,
        mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (algebraMap K E (toK (xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
                MvPolynomial.X (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)))) = 0 := by
    simp only [hmap_id, hrep_x]
    rw [sub_eq_zero]
    exact hsol_map
  have hcz : (0 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E).coeff α = 0 := by simp
  rw [hzero, hcz, coordAlg_zero_toFun, zero_mul]

end PolynomialWitness

end EquicharZeroBcm

end BigCohenMacaulay
