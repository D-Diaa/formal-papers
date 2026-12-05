/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.LocalFourier
public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.Basic

import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Smooth Abelian Lattice Fourier Decomposition and Abstract `p`-Adic Clifford Theory

Under standard Lean axioms, smooth character-orthogonality decomposition on $F^d$ and abstract
Mackey--Clifford
isomorphism for smooth representations over a nonarchimedean local field $F$:

1. **Standard dot pairing and twisted character coinvariant kernels**: `PadicGL.dotPair`,
   `PadicGL.twistedSpan`, `PadicGL.sub_mem_twistedSpan`, and `PadicGL.dotPair_nontrivial_witness`.
2. **Smooth finite-coset Fourier idempotent decomposition on $F^d$**: for any smooth additive
   action $\alpha$ of $(F^d, +)$ on $W$ and smooth unitary additive character
   $\psi : F \to \mathbb{C}^\times$, averaging over $L_m / L_n$ splits every $w \in W$ into its
   trivial component and finitely many nonzero character-isotypic components, identifying
   `twistedSpan α ψ 0` with vectors supported on nonzero characters.
3. **Abstract smooth $p$-adic Clifford Mackey isomorphism** (`PadicGL.abstract_clifford_equiv`):
   for a locally profinite group $S$ acting compatibly on $W$ and linearly/transitively on
   $F^d \setminus \{0\}$ with stabilizer $N = \mathrm{Stab}_S(e_0)$ and open local continuous
   sections $F^d \setminus \{0\} \to S$, evaluating isotypic stalk projections along $S$ gives an
   $S$-equivariant isomorphism `twistedSpan α ψ 0 ≃ₗ[ℂ] c-Ind_N^S(W / twistedSpan α ψ e₀)`.

## Main declarations

* `PadicGL.dotPair`, `PadicGL.dotPair_nontrivial_witness`
* `PadicGL.twistedSpan`, `PadicGL.twistedSpan_def`, `PadicGL.sub_mem_twistedSpan`
* `PadicGL.abstract_clifford_equiv`
-/

@[expose] public section

open Finset Filter Topology ValuativeRel
open scoped Pointwise

namespace PadicGL

universe u v

/-! ### Section 1: Standard dot pairing on $F^d$ and non-vacuity witness -/

section DotPair

/-- Standard symmetric coordinate dot pairing $(x, y) \mapsto \sum_{i=0}^{d-1} x_i y_i$ on $F^d$. -/
def dotPair {R : Type*} [Semiring R] (d : ℕ) (x y : Fin d → R) : R :=
  ∑ i : Fin d, x i * y i

/-- Definitional expansion of `PadicGL.dotPair`. -/
lemma dotPair_def {R : Type*} [Semiring R] (d : ℕ) (x y : Fin d → R) :
    dotPair d x y = ∑ i : Fin d, x i * y i := rfl

/-- Symmetry of `PadicGL.dotPair` over a commutative semiring. -/
theorem dotPair_comm {R : Type*} [CommSemiring R] (d : ℕ) (x y : Fin d → R) :
    dotPair d x y = dotPair d y x := by simp_rw [dotPair, mul_comm]

/-- Left zero law for `PadicGL.dotPair`. -/
@[simp, grind =] lemma dotPair_zero_left {R : Type*} [Semiring R] (d : ℕ) (y : Fin d → R) :
    dotPair d 0 y = 0 := by simp [dotPair]

/-- Right zero law for `PadicGL.dotPair`. -/
@[simp, grind =] lemma dotPair_zero_right {R : Type*} [Semiring R] (d : ℕ) (x : Fin d → R) :
    dotPair d x 0 = 0 := by simp [dotPair]

/-- Evaluation of `PadicGL.dotPair` on a standard basis vector `Pi.single i a` on the left. -/
@[simp, grind =] lemma dotPair_single_left {R : Type*} [Semiring R] {d : ℕ} (i : Fin d) (a : R)
    (y : Fin d → R) : dotPair d (Pi.single i a) y = a * y i := by
  rw [dotPair, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Evaluation of `PadicGL.dotPair` on a standard basis vector `Pi.single i a` on the right. -/
@[simp, grind =] lemma dotPair_single_right {R : Type*} [CommSemiring R] {d : ℕ} (x : Fin d → R)
    (i : Fin d) (a : R) : dotPair d x (Pi.single i a) = x i * a := by
  rw [dotPair_comm, dotPair_single_left, mul_comm]

private lemma dotPair_add_left {R : Type*} [Semiring R] (d : ℕ) (x₁ x₂ y : Fin d → R) :
    dotPair d (x₁ + x₂) y = dotPair d x₁ y + dotPair d x₂ y := by
  simp_rw [dotPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dotPair_add_right {R : Type*} [CommSemiring R] (d : ℕ) (x y₁ y₂ : Fin d → R) :
    dotPair d x (y₁ + y₂) = dotPair d x y₁ + dotPair d x y₂ := by
  rw [dotPair_comm, dotPair_add_left, dotPair_comm d y₁, dotPair_comm d y₂]

private lemma dotPair_neg_left {R : Type*} [Ring R] (d : ℕ) (x y : Fin d → R) :
    dotPair d (-x) y = -dotPair d x y := by
  simp_rw [dotPair, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma dotPair_neg_right {R : Type*} [Ring R] (d : ℕ) (x y : Fin d → R) :
    dotPair d x (-y) = -dotPair d x y := by
  simp_rw [dotPair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma dotPair_sub_left {R : Type*} [Ring R] (d : ℕ) (x₁ x₂ y : Fin d → R) :
    dotPair d (x₁ - x₂) y = dotPair d x₁ y - dotPair d x₂ y := by
  rw [sub_eq_add_neg, dotPair_add_left, dotPair_neg_left, sub_eq_add_neg]

private lemma dotPair_sub_right {R : Type*} [CommRing R] (d : ℕ) (x y₁ y₂ : Fin d → R) :
    dotPair d x (y₁ - y₂) = dotPair d x y₁ - dotPair d x y₂ := by
  rw [sub_eq_add_neg, dotPair_add_right, dotPair_neg_right, sub_eq_add_neg]

/-- Non-vacuity and separation witness for `PadicGL.dotPair` over any `[Nontrivial R]` semiring and
$d \ge 1$: standard basis vectors pair nontrivially with themselves and vanish against `0`. -/
theorem dotPair_nontrivial_witness (R : Type*) [Semiring R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d) :
    ∃ x y : Fin d → R, dotPair d x y ≠ 0 ∧ dotPair d x 0 = 0 := by
  let e : Fin d → R := Pi.single ⟨0, hd⟩ 1
  refine ⟨e, e, ?_, dotPair_zero_right d e⟩
  dsimp only [e]; rw [dotPair_single_left, Pi.single_eq_same, one_mul]; exact one_ne_zero

end DotPair

/-! ### Section 2: Twisted character spans and lattice coset Fourier orthogonality -/

section TwistedSpanAndOrthogonality

/-- Twisted coinvariant kernel $\mathrm{Span}_{\mathbb{C}}\{\alpha(a)w - \psi(\langle b, a\rangle)w
: a \in F^d,\, w \in W\}$ for an additive action $\alpha : F^d \to \mathrm{End}_{\mathbb{C}}(W)$ and
character parameter $b \in F^d$. -/
def twistedSpan {F : Type*} [Semiring F] {W : Type*} [AddCommGroup W] [Module ℂ W] {d : ℕ}
    (α : (Fin d → F) → W →ₗ[ℂ] W) (ψ : AddChar F ℂ) (b : Fin d → F) : Submodule ℂ W :=
  Submodule.span ℂ {u : W | ∃ (a : Fin d → F) (w : W), u = α a w - ψ (dotPair d b a) • w}

/-- Definitional expansion of `PadicGL.twistedSpan`. -/
lemma twistedSpan_def {F : Type*} [Semiring F] {W : Type*} [AddCommGroup W] [Module ℂ W] {d : ℕ}
    (α : (Fin d → F) → W →ₗ[ℂ] W) (ψ : AddChar F ℂ) (b : Fin d → F) :
    twistedSpan α ψ b =
      Submodule.span ℂ {u : W | ∃ (a : Fin d → F) (w : W), u = α a w - ψ (dotPair d b a) • w} :=
  rfl

/-- Every generator $\alpha(a)w - \psi(\langle b, a\rangle)w$ belongs to `PadicGL.twistedSpan`. -/
theorem sub_mem_twistedSpan {F : Type*} [Semiring F] {W : Type*} [AddCommGroup W] [Module ℂ W]
    {d : ℕ} (α : (Fin d → F) → W →ₗ[ℂ] W) (ψ : AddChar F ℂ) (b a : Fin d → F) (w : W) :
    α a w - ψ (dotPair d b a) • w ∈ twistedSpan α ψ b :=
  Submodule.subset_span ⟨a, w, rfl⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma exists_int_le_finset {α : Type*} (s : Finset α) (init : ℤ) (f : α → ℤ) :
    ∃ m : ℤ, m ≤ init ∧ ∀ x ∈ s, m ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨init, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a t _ ih =>
    obtain ⟨m, hm_init, hm_t⟩ := ih
    refine ⟨min m (f a), (min_le_left _ _).trans hm_init, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hm_t x hxt)

private lemma exists_int_ge_finset {α : Type*} (s : Finset α) (init : ℤ) (f : α → ℤ) :
    ∃ M : ℤ, init ≤ M ∧ ∀ x ∈ s, f x ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨init, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a t _ ih =>
    obtain ⟨M, hM_init, hM_t⟩ := ih
    refine ⟨max M (f a), hM_init.trans (le_max_left _ _), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact le_max_right _ _
    · exact (hM_t x hxt).trans (le_max_left _ _)

private lemma psi_dotPair_eq_one {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1) {n : ℤ} {x y : Fin d → F}
    (hx : x ∈ TauCeti.localLatticeBox F d n) (hy : y ∈ TauCeti.localLatticeBox F d (c - n)) :
    ψ (dotPair d x y) = 1 := by
  rw [dotPair]
  refine hc_triv _ (show (∑ i : Fin d, x i * y i) ∈ TauCeti.valuationBallAddSubgroup F c from
    sum_mem fun i _ ↦ ?_)
  have hxy := TauCeti.mul_mem_valuationBall (TauCeti.mem_localLatticeBox_iff.mp hx i)
    (TauCeti.mem_localLatticeBox_iff.mp hy i)
  rwa [show n + (c - n) = c by ring] at hxy

private lemma psi_neg_dotPair_eq_of_diff {d : ℕ} {ψ : AddChar F ℂ} {c n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    {b x y : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    (hdiff : -x + y ∈ TauCeti.localLatticeBox F d n) :
    ψ (-dotPair d b y) = ψ (-dotPair d b x) := by
  have hψ : ψ (-dotPair d b x + dotPair d b y) = 1 := by
    have h := psi_dotPair_eq_one hc_triv hdiff hb
    rwa [dotPair_comm, dotPair_add_right, dotPair_neg_right] at h
  calc ψ (-dotPair d b y)
      = ψ (-dotPair d b x + dotPair d b y) * ψ (-dotPair d b y) := by rw [hψ, one_mul]
    _ = ψ ((-dotPair d b x + dotPair d b y) + -dotPair d b y) :=
          (AddChar.map_add_eq_mul _ _ _).symm
    _ = ψ (-dotPair d b x) := by congr 1; ring

private lemma mem_localLatticeBox_dual_iff {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ TauCeti.valuationBall F (c - 1), ψ x₀ ≠ 1)
    (n : ℤ) (y : Fin d → F) :
    (∀ x ∈ TauCeti.localLatticeBox F d n, ψ (dotPair d x y) = 1) ↔
      y ∈ TauCeti.localLatticeBox F d (c - n) := by
  refine ⟨fun hy ↦ TauCeti.mem_localLatticeBox_iff.mpr fun i ↦ ?_,
    fun hy x hx ↦ psi_dotPair_eq_one hc_triv hx hy⟩
  by_contra hyi
  have hyi_ne : y i ≠ 0 := fun h0 ↦ hyi (h0 ▸ TauCeti.zero_mem_valuationBall _)
  set k : ℤ := (TauCeti.normalizedValuation F (Units.mk0 (y i) hyi_ne)).toAdd
  have hk_lt : k < c - n := by
    by_contra hge; push Not at hge; refine hyi (Or.inr ?_)
    have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 (y i) hyi_ne)
    rw [Units.val_mk0] at hc
    rw [hc, ← ofAdd_toAdd (TauCeti.normalizedValuation F (Units.mk0 (y i) hyi_ne)),
      ← WithZero.exp_eq_coe_ofAdd]
    exact WithZero.exp_le_exp.mpr hge
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hc_nontriv
  set u : F := x₀ * ((Units.mk0 (y i) hyi_ne)⁻¹ : Fˣ)
  have hinv_mem : (((Units.mk0 (y i) hyi_ne)⁻¹ : Fˣ) : F) ∈ TauCeti.valuationBall F (-k) := by
    rw [TauCeti.mem_valuationBall_iff]; right
    rw [TauCeti.normalizedValuationWithZero_coe, map_inv,
      ← ofAdd_toAdd (TauCeti.normalizedValuation F _),
      ← ofAdd_neg, ← WithZero.exp_eq_coe_ofAdd]
  have hu_mem : u ∈ TauCeti.valuationBall F n :=
    (TauCeti.mul_mem_valuationBall hx₀_mem hinv_mem).imp id
      (WithZero.exp_le_exp.mpr (by omega : n ≤ (c - 1) + (-k))).trans
  have hsingle : Pi.single i u ∈ TauCeti.localLatticeBox F d n :=
    TauCeti.mem_localLatticeBox_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hu_mem
      · rw [Pi.single_eq_of_ne hji]; exact TauCeti.zero_mem_valuationBall n
  have heval := hy (Pi.single i u) hsingle
  rw [dotPair_single_left, show u * y i = x₀ by
    dsimp only [u]; rw [mul_assoc]
    change x₀ * (((Units.mk0 (y i) hyi_ne)⁻¹ : Fˣ) * (Units.mk0 (y i) hyi_ne : Fˣ) : F) = x₀
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]] at heval
  exact hx₀_ne heval

variable (F) in
private abbrev latticeCosetQuot (d : ℕ) (m n : ℤ) : Type u :=
  TauCeti.localLatticeBox F d m ⧸
    (TauCeti.localLatticeBox F d n).addSubgroupOf (TauCeti.localLatticeBox F d m)

private noncomputable instance instFintypeLatticeCosetQuot (d : ℕ) (m n : ℤ) :
    Fintype (latticeCosetQuot F d m n) := by
  have _ : Finite (latticeCosetQuot F d m n) := by
    let Nsub := (TauCeti.localLatticeBox F d n).addSubgroupOf (TauCeti.localLatticeBox F d m)
    by_cases hmn : m ≤ n
    · obtain ⟨s, -, -, hcov⟩ := TauCeti.exists_coset_representatives_localLatticeBox
        (TauCeti.isCompact_localLatticeBox (F := F) d m) n
      exact Finite.of_surjective
        (fun a : {x : s // x.1 ∈ TauCeti.localLatticeBox F d m} ↦
          QuotientAddGroup.mk (s := Nsub) ⟨a.1.1, a.2⟩) fun q ↦ by
        induction q using Quotient.inductionOn with | h x =>
        obtain ⟨a, ha_s, u, hu_n, hau⟩ := hcov x.1 x.2
        dsimp only at hau; rw [vadd_eq_add] at hau
        have ha_m : a ∈ TauCeti.localLatticeBox F d m := by
          have hsub := (TauCeti.localLatticeBox F d m).sub_mem x.2
            (TauCeti.localLatticeBox_antitone (F := F) d hmn hu_n)
          rwa [← hau, add_sub_cancel_right] at hsub
        refine ⟨⟨⟨a, ha_s⟩, ha_m⟩, QuotientAddGroup.eq.mpr ?_⟩
        change -a + x.1 ∈ TauCeti.localLatticeBox F d n
        rwa [← hau, neg_add_cancel_left]
    · push Not at hmn
      refine Finite.of_surjective (fun _ : Unit ↦ (0 : latticeCosetQuot F d m n)) fun q ↦ ?_
      induction q using Quotient.inductionOn with | h x =>
      refine ⟨(), QuotientAddGroup.eq.mpr ?_⟩
      change -0 + x.1 ∈ TauCeti.localLatticeBox F d n
      rw [neg_zero, zero_add]
      exact TauCeti.localLatticeBox_antitone (F := F) d hmn.le x.2
  exact Fintype.ofFinite _

private noncomputable def latticeCosetChar {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1) {b : Fin d → F}
    (hb : b ∈ TauCeti.localLatticeBox F d (c - n)) :
    latticeCosetQuot F d m n → ℂ :=
  Quotient.lift (fun x : TauCeti.localLatticeBox F d m ↦ ψ (dotPair d b x.1)) fun x y hxy ↦ by
    have hdiff : -x.1 + y.1 ∈ TauCeti.localLatticeBox F d n :=
      (QuotientAddGroup.leftRel_apply.mp hxy : -x + y ∈ _)
    have hinv := psi_neg_dotPair_eq_of_diff hc_triv hb hdiff
    rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, inv_inj] at hinv
    exact hinv.symm

private lemma latticeCosetChar_mk {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1) {b : Fin d → F}
    (hb : b ∈ TauCeti.localLatticeBox F d (c - n)) (x : TauCeti.localLatticeBox F d m) :
    latticeCosetChar m hc_triv hb (QuotientAddGroup.mk x) = ψ (dotPair d b x.1) := rfl

private lemma sum_latticeCosetChar_eq_of_mem {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    {b : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    (hbm : b ∈ TauCeti.localLatticeBox F d (c - m)) :
    ∑ q : latticeCosetQuot F d m n, latticeCosetChar m hc_triv hb q =
      (Fintype.card (latticeCosetQuot F d m n) : ℂ) := by
  have h1 : ∀ q : latticeCosetQuot F d m n, latticeCosetChar m hc_triv hb q = 1 := fun q ↦ by
    induction q using Quotient.inductionOn with | h x =>
    rw [latticeCosetChar_mk, dotPair_comm]
    exact psi_dotPair_eq_one hc_triv x.2 hbm
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_one]

private lemma sum_latticeCosetChar_eq_zero_of_notMem {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ)
    {n : ℤ} (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ TauCeti.valuationBall F (c - 1), ψ x₀ ≠ 1)
    {b : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    (hbm : b ∉ TauCeti.localLatticeBox F d (c - m)) :
    ∑ q : latticeCosetQuot F d m n, latticeCosetChar m hc_triv hb q = 0 := by
  have hnot := mt (mem_localLatticeBox_dual_iff hc_triv hc_nontriv m b).mp hbm
  push Not at hnot
  rcases hnot with ⟨x₀, hx₀_m, hx₀_ne⟩
  let q₀ : latticeCosetQuot F d m n := QuotientAddGroup.mk ⟨x₀, hx₀_m⟩
  set S : ℂ := ∑ q : latticeCosetQuot F d m n, latticeCosetChar m hc_triv hb q
  have hmul : ψ (dotPair d b x₀) * S = S := by
    dsimp only [S]; rw [Finset.mul_sum]
    have hterm : ∀ q : latticeCosetQuot F d m n,
        ψ (dotPair d b x₀) * latticeCosetChar m hc_triv hb q =
          latticeCosetChar m hc_triv hb (q + q₀) := fun q ↦ by
      induction q using Quotient.inductionOn with | h x =>
      change ψ (dotPair d b x₀) * ψ (dotPair d b x.1) = ψ (dotPair d b (x.1 + x₀))
      rw [dotPair_add_right, AddChar.map_add_eq_mul, mul_comm]
    simp_rw [hterm]
    exact Fintype.sum_bijective (fun q ↦ q + q₀) (AddGroup.addRight_bijective q₀) _ _ fun _ ↦ rfl
  rw [dotPair_comm] at hx₀_ne
  exact (mul_eq_zero.mp (show (ψ (dotPair d b x₀) - 1) * S = 0 by
    linear_combination hmul)).resolve_left (sub_ne_zero.mpr hx₀_ne)

private noncomputable def dualCosetChar {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ} (m n : ℤ)
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    (q : latticeCosetQuot F d m n) : latticeCosetQuot F d (c - n) (c - m) → ℂ :=
  Quotient.lift
    (fun b : TauCeti.localLatticeBox F d (c - n) ↦ latticeCosetChar m hc_triv (-b).2 q)
    (fun b₁ b₂ hb12 ↦ by
      induction q using Quotient.inductionOn with | h x =>
      change ψ (dotPair d (-b₁.1) x.1) = ψ (dotPair d (-b₂.1) x.1)
      have hdiff : -b₁.1 + b₂.1 ∈ TauCeti.localLatticeBox F d (c - m) :=
        (QuotientAddGroup.leftRel_apply.mp hb12 : -b₁ + b₂ ∈ _)
      have hx_cm : x.1 ∈ TauCeti.localLatticeBox F d (c - (c - m)) := by
        rw [show c - (c - m) = m by ring]; exact x.2
      have h := (psi_neg_dotPair_eq_of_diff hc_triv hx_cm hdiff).symm
      rwa [dotPair_comm d x.1 b₁.1, dotPair_comm d x.1 b₂.1, ← dotPair_neg_left,
        ← dotPair_neg_left] at h)

private lemma sum_dualCosetChar_eq_of_eq_zero {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ} (m n : ℤ)
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    {q : latticeCosetQuot F d m n} (hq : q = 0) :
    ∑ r : latticeCosetQuot F d (c - n) (c - m), dualCosetChar m n hc_triv q r =
      (Fintype.card (latticeCosetQuot F d (c - n) (c - m)) : ℂ) := by
  subst hq
  have h1 : ∀ r : latticeCosetQuot F d (c - n) (c - m), dualCosetChar m n hc_triv 0 r = 1 := by
    intro r; induction r using Quotient.inductionOn with | h b =>
    change ψ (dotPair d (-b.1) 0) = 1; rw [dotPair_zero_right, AddChar.map_zero_eq_one]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_one]

private lemma sum_dualCosetChar_eq_zero_of_ne_zero {d : ℕ} {ψ : AddChar F ℂ} {c : ℤ} (m n : ℤ)
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ TauCeti.valuationBall F (c - 1), ψ x₀ ≠ 1)
    {q : latticeCosetQuot F d m n} (hq : q ≠ 0) :
    ∑ r : latticeCosetQuot F d (c - n) (c - m), dualCosetChar m n hc_triv q r = 0 := by
  induction q using Quotient.inductionOn with | h x =>
  have hrewrite : ∀ r : latticeCosetQuot F d (c - n) (c - m),
      dualCosetChar m n hc_triv (QuotientAddGroup.mk x) r =
        latticeCosetChar (c - n) (n := c - m) hc_triv
          (b := -x.1) (by rw [show c - (c - m) = m by ring]; exact (-x).2) r := fun r ↦ by
    induction r using Quotient.inductionOn with | h b =>
    change ψ (dotPair d (-b.1) x.1) = ψ (dotPair d (-x.1) b.1)
    rw [dotPair_neg_left, dotPair_neg_left, dotPair_comm]
  simp_rw [hrewrite]
  have hnot_mem : -x.1 ∉ TauCeti.localLatticeBox F d (c - (c - n)) := fun hmem ↦ by
    rw [show c - (c - n) = n by ring] at hmem
    have hneg := (TauCeti.localLatticeBox F d n).neg_mem hmem
    rw [neg_neg] at hneg
    exact hq ((QuotientAddGroup.eq_zero_iff x).mpr hneg)
  exact sum_latticeCosetChar_eq_zero_of_notMem (c - n) hc_triv hc_nontriv _ hnot_mem

private noncomputable def latticeIsotypicTerm {W : Type v} [AddCommGroup W] [Module ℂ W] {d : ℕ}
    (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_add : ∀ a₁ a₂, α (a₁ + a₂) = (α a₁).comp (α a₂))
    {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    {b : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    {w : W} (hw : ∀ u ∈ TauCeti.localLatticeBox F d n, α u w = w) :
    latticeCosetQuot F d m n → W :=
  Quotient.lift (fun x : TauCeti.localLatticeBox F d m ↦ ψ (-dotPair d b x.1) • α x.1 w)
    fun x y hxy ↦ by
      have hdiff : -x.1 + y.1 ∈ TauCeti.localLatticeBox F d n :=
        (QuotientAddGroup.leftRel_apply.mp hxy : -x + y ∈ _)
      have hαy : α y.1 w = α x.1 w := by
        rw [show y.1 = x.1 + (-x.1 + y.1) by abel, hα_add, LinearMap.comp_apply, hw _ hdiff]
      rw [hαy, psi_neg_dotPair_eq_of_diff hc_triv hb hdiff]

private noncomputable def latticeIsotypicProj {W : Type v} [AddCommGroup W] [Module ℂ W] {d : ℕ}
    (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_add : ∀ a₁ a₂, α (a₁ + a₂) = (α a₁).comp (α a₂))
    {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    {b : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    {w : W} (hw : ∀ u ∈ TauCeti.localLatticeBox F d n, α u w = w) : W :=
  ((Fintype.card (latticeCosetQuot F d m n) : ℂ)⁻¹) •
    ∑ q : latticeCosetQuot F d m n, latticeIsotypicTerm α hα_add m hc_triv hb hw q

private lemma latticeIsotypicProj_act {W : Type v} [AddCommGroup W] [Module ℂ W] {d : ℕ}
    (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_add : ∀ a₁ a₂, α (a₁ + a₂) = (α a₁).comp (α a₂))
    {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    {b : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    {w : W} (hw : ∀ u ∈ TauCeti.localLatticeBox F d n, α u w = w)
    {a : Fin d → F} (ha : a ∈ TauCeti.localLatticeBox F d m) :
    α a (latticeIsotypicProj α hα_add m hc_triv hb hw) =
      ψ (dotPair d b a) • latticeIsotypicProj α hα_add m hc_triv hb hw := by
  dsimp only [latticeIsotypicProj]
  rw [map_smul, map_sum, smul_comm]
  congr 1
  let qa : latticeCosetQuot F d m n := QuotientAddGroup.mk ⟨a, ha⟩
  have hterm : ∀ q : latticeCosetQuot F d m n,
      α a (latticeIsotypicTerm α hα_add m hc_triv hb hw q) =
      ψ (dotPair d b a) • latticeIsotypicTerm α hα_add m hc_triv hb hw (qa + q) :=
    fun q ↦ by
      induction q using Quotient.inductionOn with | h x =>
      change α a (ψ (-dotPair d b x.1) • α x.1 w) =
        ψ (dotPair d b a) • (ψ (-dotPair d b (a + x.1)) • α (a + x.1) w)
      rw [map_smul, ← LinearMap.comp_apply, ← hα_add, smul_smul, ← AddChar.map_add_eq_mul,
        dotPair_add_right]
      congr 2; ring
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  exact Fintype.sum_bijective (fun q ↦ qa + q) (AddGroup.addLeft_bijective qa) _ _ fun _ ↦ rfl

private lemma latticeIsotypicProj_sub_mem_twistedSpan {W : Type v} [AddCommGroup W] [Module ℂ W]
    {d : ℕ} (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_add : ∀ a₁ a₂, α (a₁ + a₂) = (α a₁).comp (α a₂))
    {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    {b : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    {w : W} (hw : ∀ u ∈ TauCeti.localLatticeBox F d n, α u w = w) :
    latticeIsotypicProj α hα_add m hc_triv hb hw - w ∈ twistedSpan α ψ b := by
  have hcard_pos : 0 < Fintype.card (latticeCosetQuot F d m n) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_ne : (Fintype.card (latticeCosetQuot F d m n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hw_rewrite : w = ((Fintype.card (latticeCosetQuot F d m n) : ℂ)⁻¹) •
      ∑ _ : latticeCosetQuot F d m n, w := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  have hsub_eq : latticeIsotypicProj α hα_add m hc_triv hb hw - w =
      ((Fintype.card (latticeCosetQuot F d m n) : ℂ)⁻¹) •
        ∑ q : latticeCosetQuot F d m n,
          (latticeIsotypicTerm α hα_add m hc_triv hb hw q - w) := by
    rw [Finset.sum_sub_distrib, smul_sub, ← hw_rewrite]; rfl
  rw [hsub_eq]
  refine Submodule.smul_mem _ _ (sum_mem fun q _ ↦ ?_)
  induction q using Quotient.inductionOn with | h x =>
  change ψ (-dotPair d b x.1) • α x.1 w - w ∈ twistedSpan α ψ b
  have hpsi : ψ (-dotPair d b x.1) * ψ (dotPair d b x.1) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have heq : ψ (-dotPair d b x.1) • α x.1 w - w =
      ψ (-dotPair d b x.1) • (α x.1 w - ψ (dotPair d b x.1) • w) := by
    rw [smul_sub, smul_smul, hpsi, one_smul]
  rw [heq]
  exact Submodule.smul_mem _ _ (sub_mem_twistedSpan α ψ b x.1 w)

private lemma latticeIsotypicProj_mem_other_twistedSpan {W : Type v} [AddCommGroup W] [Module ℂ W]
    {d : ℕ} (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_add : ∀ a₁ a₂, α (a₁ + a₂) = (α a₁).comp (α a₂))
    {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ TauCeti.valuationBall F (c - 1), ψ x₀ ≠ 1)
    {b b' : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    (hdiff_not : b - b' ∉ TauCeti.localLatticeBox F d (c - m))
    {w : W} (hw : ∀ u ∈ TauCeti.localLatticeBox F d n, α u w = w) :
    latticeIsotypicProj α hα_add m hc_triv hb hw ∈ twistedSpan α ψ b' := by
  have hnot := mt (mem_localLatticeBox_dual_iff hc_triv hc_nontriv m (b - b')).mp hdiff_not
  push Not at hnot
  rcases hnot with ⟨a, ha_m, hab_ne⟩
  rw [dotPair_comm, dotPair_sub_left] at hab_ne
  have hne : ψ (dotPair d b a) ≠ ψ (dotPair d b' a) := fun heq ↦ hab_ne <| by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, heq, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  set p := latticeIsotypicProj α hα_add m hc_triv hb hw
  have hgen : α a p - ψ (dotPair d b' a) • p ∈ twistedSpan α ψ b' :=
    sub_mem_twistedSpan α ψ b' a p
  rw [latticeIsotypicProj_act α hα_add m hc_triv hb hw ha_m, ← sub_smul] at hgen
  have hp_eq : p = (ψ (dotPair d b a) - ψ (dotPair d b' a))⁻¹ •
      ((ψ (dotPair d b a) - ψ (dotPair d b' a)) • p) := by
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  rw [hp_eq]
  exact Submodule.smul_mem _ _ hgen

private lemma latticeIsotypicProj_eq_zero_of_mem_twistedSpan {W : Type v} [AddCommGroup W]
    [Module ℂ W] {d : ℕ} (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_add : ∀ a₁ a₂, α (a₁ + a₂) = (α a₁).comp (α a₂))
    {ψ : AddChar F ℂ} {c n : ℤ} (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    {b : Fin d → F} (hb : b ∈ TauCeti.localLatticeBox F d (c - n))
    {w : W} (hw : ∀ u ∈ TauCeti.localLatticeBox F d n, α u w = w)
    (hw_span : w ∈ twistedSpan α ψ b)
    (hα_smooth : ∀ y : W, ∃ k : ℤ, ∀ u ∈ TauCeti.localLatticeBox F d k, α u y = y) :
    ∃ m₀ : ℤ, ∀ m' ≤ m₀,
      latticeIsotypicProj α hα_add m' hc_triv hb hw = 0 := by
  rw [twistedSpan_def, Submodule.mem_span_iff_exists_finset_subset] at hw_span
  rcases hw_span with ⟨f_coef, t, htsub, _, hw_sum⟩
  have hex_gen : ∀ x : t, ∃ (a : Fin d → F) (y : W), x.1 = α a y - ψ (dotPair d b a) • y :=
    fun x ↦ htsub x.2
  choose a_gen y_gen hgen_eq using hex_gen
  choose k_y hk_y using fun x : t ↦ hα_smooth (y_gen x)
  choose k_a hk_a using fun x : t ↦ TauCeti.exists_mem_localLatticeBox (a_gen x)
  obtain ⟨n₁, hn_le_n₁, hky_le_n₁⟩ := exists_int_ge_finset t.attach n fun x ↦ k_y x
  obtain ⟨m₀, _, hm₀_le_ka⟩ := exists_int_le_finset t.attach n₁ fun x ↦ k_a x
  refine ⟨m₀, fun m' hm' ↦ ?_⟩
  have hb_n₁ : b ∈ TauCeti.localLatticeBox F d (c - n₁) :=
    TauCeti.localLatticeBox_antitone (F := F) d (by omega : c - n₁ ≤ c - n) hb
  have hproj_eq : ∀ {z : W} (hz_n : ∀ u ∈ TauCeti.localLatticeBox F d n, α u z = z)
      (hz_n1 : ∀ u ∈ TauCeti.localLatticeBox F d n₁, α u z = z),
      latticeIsotypicProj α hα_add m' (n := n) hc_triv hb hz_n =
        latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hz_n1 := by
    intro z hz_n hz_n1
    let G := latticeCosetQuot F d m' n₁
    let Q := latticeCosetQuot F d m' n
    let Hsub : AddSubgroup (TauCeti.localLatticeBox F d m') :=
      (TauCeti.localLatticeBox F d n).addSubgroupOf (TauCeti.localLatticeBox F d m')
    let Nsub : AddSubgroup (TauCeti.localLatticeBox F d m') :=
      (TauCeti.localLatticeBox F d n₁).addSubgroupOf (TauCeti.localLatticeBox F d m')
    have hN_le_H : Nsub ≤ Hsub := fun u hu ↦
      TauCeti.localLatticeBox_antitone (F := F) d hn_le_n₁ hu
    let πGH : G →+ Q := QuotientAddGroup.lift Nsub (QuotientAddGroup.mk' Hsub) fun u hu ↦
      (QuotientAddGroup.eq_zero_iff u).mpr (hN_le_H hu)
    have hπ_surj : Function.Surjective πGH := fun q ↦ by
      induction q using Quotient.inductionOn with | h x => exact ⟨QuotientAddGroup.mk x, rfl⟩
    let termQ : Q → W := latticeIsotypicTerm α hα_add m' hc_triv hb hz_n
    let termG : G → W := latticeIsotypicTerm α hα_add m' hc_triv hb_n₁ hz_n1
    have hcomp : ∀ g : G, termG g = termQ (πGH g) := fun g ↦ by
      induction g using Quotient.inductionOn with | h x => rfl
    classical
    have hcard_fiber : ∀ q : Q,
        (Finset.univ.filter fun g : G ↦ πGH g = q).card = Fintype.card πGH.ker := fun q ↦ by
      obtain ⟨g₀, rfl⟩ := hπ_surj q
      refine Finset.card_bij (fun g hg ↦ ⟨-g₀ + g, by
          rw [AddMonoidHom.mem_ker, map_add, map_neg, (Finset.mem_filter.mp hg).2, neg_add_cancel]⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun g₁ _ g₂ _ heq ↦ add_left_cancel (congrArg Subtype.val heq))
        fun k _ ↦ ⟨g₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, AddMonoidHom.mem_ker.mp k.2, add_zero]⟩,
          Subtype.ext (neg_add_cancel_left g₀ k.1)⟩
    have hcard_G : Fintype.card G = Fintype.card Q * Fintype.card πGH.ker := by
      have huniv : (Finset.univ : Finset G) =
          (Finset.univ : Finset Q).biUnion fun q ↦ Finset.univ.filter fun g : G ↦ πGH g = q := by
        ext g; simp
      rw [← Finset.card_univ, huniv, Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦
        Finset.disjoint_left.mpr fun g h₁ h₂ ↦ hne ((Finset.mem_filter.mp h₁).2.symm.trans
          (Finset.mem_filter.mp h₂).2))]
      simp_rw [hcard_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hsum_G : ∑ g : G, termG g = (Fintype.card πGH.ker : ℂ) • ∑ q : Q, termQ q := by
      simp_rw [hcomp]
      rw [← Finset.sum_fiberwise_of_maps_to (g := πGH) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib_sum : ∀ q : Q,
          ∑ x ∈ Finset.univ.filter (fun g : G ↦ πGH g = q), termQ (πGH x) =
            (Fintype.card πGH.ker : ℂ) • termQ q := fun q ↦ by
        rw [Finset.sum_congr rfl (fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]),
          Finset.sum_const, hcard_fiber q, ← Nat.cast_smul_eq_nsmul ℂ]
      simp_rw [hfib_sum, ← Finset.smul_sum]
    change ((Fintype.card Q : ℂ)⁻¹) • ∑ q : Q, termQ q =
      ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, termG g
    rw [hsum_G, hcard_G, Nat.cast_mul, mul_inv, smul_smul]
    have hker_ne : (Fintype.card πGH.ker : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
    congr 1; field_simp [hker_ne]
  have hw_n1 : ∀ u ∈ TauCeti.localLatticeBox F d n₁, α u w = w :=
    fun u hu ↦ hw u (TauCeti.localLatticeBox_antitone (F := F) d hn_le_n₁ hu)
  rw [hproj_eq hw hw_n1]
  have hgen_zero : ∀ x : t, ∀ (hx_n1 : ∀ u ∈ TauCeti.localLatticeBox F d n₁, α u x.1 = x.1),
      latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hx_n1 = 0 := by
    intro x hx_n1
    have hy_n1 : ∀ u ∈ TauCeti.localLatticeBox F d n₁, α u (y_gen x) = y_gen x :=
      fun u hu ↦ hk_y x u (TauCeti.localLatticeBox_antitone (F := F) d
        (hky_le_n₁ x (Finset.mem_attach _ _)) hu)
    have ha_m' : a_gen x ∈ TauCeti.localLatticeBox F d m' :=
      TauCeti.localLatticeBox_antitone (F := F) d
        (hm'.trans (hm₀_le_ka x (Finset.mem_attach _ _))) (hk_a x)
    have hlin : ∀ {z₁ z₂ : W} (c₁ c₂ : ℂ)
        (hz₁ : ∀ u ∈ TauCeti.localLatticeBox F d n₁, α u z₁ = z₁)
        (hz₂ : ∀ u ∈ TauCeti.localLatticeBox F d n₁, α u z₂ = z₂)
        (hz : ∀ u ∈ TauCeti.localLatticeBox F d n₁, α u (c₁ • z₁ + c₂ • z₂) = c₁ • z₁ + c₂ • z₂),
        latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hz =
          c₁ • latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hz₁ +
          c₂ • latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hz₂ := by
      intro z₁ z₂ c₁ c₂ hz₁ hz₂ hz
      dsimp only [latticeIsotypicProj]
      have hterm : ∀ q : latticeCosetQuot F d m' n₁,
          latticeIsotypicTerm α hα_add m' hc_triv hb_n₁ hz q =
          c₁ • latticeIsotypicTerm α hα_add m' hc_triv hb_n₁ hz₁ q +
          c₂ • latticeIsotypicTerm α hα_add m' hc_triv hb_n₁ hz₂ q := fun q ↦ by
        induction q using Quotient.inductionOn with | h u =>
        change ψ (-dotPair d b u.1) • α u.1 (c₁ • z₁ + c₂ • z₂) =
          c₁ • (ψ (-dotPair d b u.1) • α u.1 z₁) + c₂ • (ψ (-dotPair d b u.1) • α u.1 z₂)
        rw [map_add, map_smul, map_smul, smul_add, smul_comm (ψ (-dotPair d b u.1)) c₁,
          smul_comm (ψ (-dotPair d b u.1)) c₂]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, smul_add,
        smul_comm _ c₁, smul_comm _ c₂]
    have hay_n1 : ∀ u ∈ TauCeti.localLatticeBox F d n₁,
        α u (α (a_gen x) (y_gen x)) = α (a_gen x) (y_gen x) := fun u hu ↦ by
      rw [← LinearMap.comp_apply, ← hα_add, add_comm, hα_add, LinearMap.comp_apply, hy_n1 u hu]
    have hshift : latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hay_n1 =
        ψ (dotPair d b (a_gen x)) •
          latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hy_n1 := by
      have hcomm : latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hay_n1 =
          α (a_gen x) (latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hy_n1) := by
        dsimp only [latticeIsotypicProj]
        rw [map_smul, map_sum]
        congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
        induction q using Quotient.inductionOn with | h u =>
        change ψ (-dotPair d b u.1) • α u.1 (α (a_gen x) (y_gen x)) =
          α (a_gen x) (ψ (-dotPair d b u.1) • α u.1 (y_gen x))
        rw [map_smul, ← LinearMap.comp_apply, ← hα_add, add_comm, hα_add, LinearMap.comp_apply]
      rw [hcomm, latticeIsotypicProj_act α hα_add m' hc_triv hb_n₁ hy_n1 ha_m']
    have hx_decomp : x.1 =
        (1 : ℂ) • α (a_gen x) (y_gen x) + (-ψ (dotPair d b (a_gen x))) • y_gen x := by
      rw [hgen_eq x, one_smul, neg_smul, sub_eq_add_neg]
    have hx_n1' : ∀ u ∈ TauCeti.localLatticeBox F d n₁,
        α u ((1 : ℂ) • α (a_gen x) (y_gen x) + (-ψ (dotPair d b (a_gen x))) • y_gen x) =
          (1 : ℂ) • α (a_gen x) (y_gen x) + (-ψ (dotPair d b (a_gen x))) • y_gen x := by
      simpa only [← hx_decomp] using hx_n1
    have hcongr : latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hx_n1 =
        latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ hx_n1' := by
      dsimp only [latticeIsotypicProj]
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with | h u =>
      change ψ (-dotPair d b u.1) • α u.1 x.1 =
        ψ (-dotPair d b u.1) •
          α u.1 ((1 : ℂ) • α (a_gen x) (y_gen x) + (-ψ (dotPair d b (a_gen x))) • y_gen x)
      rw [hx_decomp]
    rw [hcongr, hlin (1 : ℂ) (-ψ (dotPair d b (a_gen x))) hay_n1 hy_n1 hx_n1', hshift,
      one_smul, neg_smul, add_neg_cancel]
  have hsum_eq : w = ∑ x : t, f_coef x.1 • x.1 := by
    rw [← hw_sum, ← Finset.sum_attach t (fun z ↦ f_coef z • z), Finset.attach_eq_univ]
  have hx_each_n1 : ∀ x : t, ∀ u ∈ TauCeti.localLatticeBox F d n₁, α u x.1 = x.1 := fun x u hu ↦ by
    rw [hgen_eq x, map_sub, map_smul]
    have hyu : α u (y_gen x) = y_gen x :=
      hk_y x u (TauCeti.localLatticeBox_antitone (F := F) d
        (hky_le_n₁ x (Finset.mem_attach _ _)) hu)
    have hau : α u (α (a_gen x) (y_gen x)) = α (a_gen x) (y_gen x) := by
      rw [← LinearMap.comp_apply, ← hα_add, add_comm, hα_add, LinearMap.comp_apply, hyu]
    rw [hau, hyu]
  dsimp only [latticeIsotypicProj]
  have hterm_sum : ∀ q : latticeCosetQuot F d m' n₁,
      latticeIsotypicTerm α hα_add m' hc_triv hb_n₁ hw_n1 q =
        ∑ x : t, f_coef x.1 • latticeIsotypicTerm α hα_add m' hc_triv hb_n₁ (hx_each_n1 x) q :=
    fun q ↦ by
      induction q using Quotient.inductionOn with | h u =>
      change ψ (-dotPair d b u.1) • α u.1 w =
        ∑ x : t, f_coef x.1 • (ψ (-dotPair d b u.1) • α u.1 x.1)
      conv_lhs => rw [hsum_eq]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, smul_comm]
  simp_rw [hterm_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [← Finset.smul_sum, smul_comm]
  change f_coef x.1 •
    latticeIsotypicProj α hα_add m' (n := n₁) hc_triv hb_n₁ (hx_each_n1 x) = 0
  rw [hgen_zero x (hx_each_n1 x), smul_zero]

private lemma sum_latticeIsotypicProj_eq_self {W : Type v} [AddCommGroup W] [Module ℂ W] {d : ℕ}
    (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_zero : α 0 = LinearMap.id) (hα_add : ∀ a₁ a₂, α (a₁ + a₂) = (α a₁).comp (α a₂))
    {ψ : AddChar F ℂ} {c : ℤ} (m : ℤ) {n : ℤ}
    (hc_triv : ∀ z ∈ TauCeti.valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ TauCeti.valuationBall F (c - 1), ψ x₀ ≠ 1)
    (rep : latticeCosetQuot F d (c - n) (c - m) → TauCeti.localLatticeBox F d (c - n))
    (hrep : ∀ r, QuotientAddGroup.mk (rep r) = r)
    {w : W} (hw : ∀ u ∈ TauCeti.localLatticeBox F d n, α u w = w) :
    ∑ r : latticeCosetQuot F d (c - n) (c - m),
      latticeIsotypicProj α hα_add m (n := n) hc_triv (rep r).2 hw = w := by
  let Q := latticeCosetQuot F d m n
  let R := latticeCosetQuot F d (c - n) (c - m)
  have hcard_eq : (Fintype.card R : ℂ) = (Fintype.card Q : ℂ) := by
    let pairFn : R → Q → ℂ := fun r q ↦ latticeCosetChar m hc_triv (-(rep r)).2 q
    have hsum_R : ∑ r : R, ∑ q : Q, pairFn r q = (Fintype.card Q : ℂ) := by
      rw [Finset.sum_eq_single (0 : R)]
      · refine sum_latticeCosetChar_eq_of_mem m hc_triv (-(rep 0)).2 ?_
        have h0 : (rep 0).1 ∈ TauCeti.localLatticeBox F d (c - m) :=
          (QuotientAddGroup.eq_zero_iff (rep 0)).mp (hrep 0)
        exact (TauCeti.localLatticeBox F d (c - m)).neg_mem h0
      · intro r _ hr
        refine sum_latticeCosetChar_eq_zero_of_notMem m hc_triv hc_nontriv (-(rep r)).2 fun hmem ↦
          hr ?_
        rw [← hrep r, QuotientAddGroup.eq_zero_iff]
        have hneg : -(-(rep r)).1 ∈ TauCeti.localLatticeBox F d (c - m) :=
          (TauCeti.localLatticeBox F d (c - m)).neg_mem hmem
        change (rep r).1 ∈ TauCeti.localLatticeBox F d (c - m)
        rwa [AddSubgroup.coe_neg, neg_neg] at hneg
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hsum_Q : ∑ q : Q, ∑ r : R, pairFn r q = (Fintype.card R : ℂ) := by
      have hpair_eq : ∀ (q : Q) (r : R), pairFn r q = dualCosetChar m n hc_triv q r := fun q r ↦ by
        conv_rhs => rw [← hrep r]
        induction q using Quotient.inductionOn with | h x => rfl
      simp_rw [hpair_eq]
      rw [Finset.sum_eq_single (0 : Q)]
      · exact sum_dualCosetChar_eq_of_eq_zero m n hc_triv rfl
      · intro q _ hq
        exact sum_dualCosetChar_eq_zero_of_ne_zero m n hc_triv hc_nontriv hq
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [← hsum_Q, ← hsum_R, Finset.sum_comm]
  dsimp only [latticeIsotypicProj]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_single (0 : Q)]
  · have hterm0 : ∀ r : R,
        latticeIsotypicTerm α hα_add m hc_triv (rep r).2 hw (0 : Q) = w := fun r ↦ by
      change ψ (-dotPair d (rep r).1 0) • α 0 w = w
      rw [dotPair_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, hα_zero,
        LinearMap.id_apply]
    simp_rw [hterm0, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hcard_eq, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨(0 : Q)⟩).ne'), one_smul]
  · intro q _ hq
    have hq_sum := sum_dualCosetChar_eq_zero_of_ne_zero m n hc_triv hc_nontriv hq
    induction q using Quotient.inductionOn with | h x =>
    change ∑ r : R, ψ (-dotPair d (rep r).1 x.1) • α x.1 w = 0
    rw [← Finset.sum_smul]
    have hcoef : ∑ r : R, ψ (-dotPair d (rep r).1 x.1) = 0 := by
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hq_sum
      conv_rhs => rw [← hrep r]
      change ψ (-dotPair d (rep r).1 x.1) = ψ (dotPair d (-(rep r).1) x.1)
      rw [dotPair_neg_left]
    rw [hcoef, zero_smul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

end TwistedSpanAndOrthogonality

/-! ### Section 3: Abstract smooth `p`-adic Clifford Mackey isomorphism -/

section AbstractClifford

/-- **Abstract smooth $p$-adic Clifford Mackey isomorphism**: let $S$ be a locally profinite group
acting smoothly on $W$ alongside a smooth additive $(F^d, +)$-action $\alpha$ satisfying
$\rho(s)(\alpha(a)w) = \alpha(\beta(s)a)(\rho(s)w)$, where the orbit map $s \mapsto s^{-1}\cdot e_0$
identifies $N \backslash S$ with $F^d \setminus \{0\}$ and admits open local continuous sections.
Then `twistedSpan α ψ 0` is canonically $S$-equivariantly isomorphic to
$\mathrm{c\text{-}Ind}_N^S(W / \mathrm{twistedSpan}\;\alpha\;\psi\;e_0)$. -/
theorem abstract_clifford_equiv
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {d : ℕ} {ψ : AddChar F ℂ} (hψ : TauCeti.IsSmoothUnitaryAddChar ψ)
    {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    {W : Type v} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ S W) (hρ_smooth : ρ.IsSmooth)
    (α : (Fin d → F) → W →ₗ[ℂ] W)
    (hα_zero : α 0 = LinearMap.id)
    (hα_add : ∀ a₁ a₂, α (a₁ + a₂) = (α a₁).comp (α a₂))
    (hα_smooth : ∀ w : W, ∃ n : ℤ, ∀ u ∈ TauCeti.localLatticeBox F d n, α u w = w)
    (β : S → (Fin d → F) →ₗ[F] (Fin d → F))
    (hβ_one : β 1 = LinearMap.id)
    (hβ_mul : ∀ s₁ s₂, β (s₁ * s₂) = (β s₁).comp (β s₂))
    (hβ_cont : ∀ a : Fin d → F, Continuous (fun s : S ↦ β s a))
    (h_intertwine : ∀ (s : S) (a : Fin d → F) (w : W), ρ s (α a w) = α (β s a) (ρ s w))
    (e₀ : Fin d → F) (he₀ : e₀ ≠ 0)
    (orb : S → (Fin d → F))
    (horb_pair : ∀ (s : S) (a : Fin d → F), dotPair d e₀ (β s a) = dotPair d (orb s) a)
    (N : Subgroup S) (hN_iff : ∀ s : S, s ∈ N ↔ orb s = e₀)
    (h_sec : ∀ b : Fin d → F, b ≠ 0 →
      ∃ (O : Set (Fin d → F)) (sec : (Fin d → F) → S),
        IsOpen O ∧ b ∈ O ∧ ContinuousOn sec O ∧ ∀ b' ∈ O, orb (sec b') = b')
    (hN_inv : ∀ n : N, twistedSpan α ψ e₀ ≤ (twistedSpan α ψ e₀).comap (ρ n.1))
    (hker_inv : ∀ s : S, twistedSpan α ψ 0 ≤ (twistedSpan α ψ 0).comap (ρ s)) :
    let stalkRep : Representation ℂ N (W ⧸ twistedSpan α ψ e₀) :=
      Representation.quotient (ρ.comp N.subtype) (twistedSpan α ψ e₀) hN_inv
    let kerRep : Representation ℂ S (twistedSpan α ψ 0) :=
      Representation.subrepresentation ρ (twistedSpan α ψ 0) hker_inv
    ∃ Ψ : kerRep.Equiv (Representation.compactSmoothInd N stalkRep),
      ∀ (w : twistedSpan α ψ 0) (s : S),
        (Ψ w : S → W ⧸ twistedSpan α ψ e₀) s = Submodule.Quotient.mk (ρ s w.1) := by
  classical
  intro stalkRep kerRep
  obtain ⟨c, hc_triv, hc_nontriv⟩ := hψ.exists_conductor
  have horb_eq : ∀ s₁ s₂ : Fin d → F, (∀ a : Fin d → F, dotPair d s₁ a = dotPair d s₂ a) →
      s₁ = s₂ := fun s₁ s₂ h ↦ by
    ext i; have hi := h (Pi.single i 1)
    rwa [dotPair_single_right, dotPair_single_right, mul_one, mul_one] at hi
  have horb_one : orb 1 = e₀ := horb_eq _ _ fun a ↦ by
    rw [← horb_pair, hβ_one, LinearMap.id_apply]
  have horb_mul : ∀ s₁ s₂ : S,
      dotPair d (orb (s₁ * s₂)) = fun a ↦ dotPair d (orb s₁) (β s₂ a) :=
    fun s₁ s₂ ↦ funext fun a ↦ by rw [← horb_pair, hβ_mul, LinearMap.comp_apply, horb_pair]
  have horb_left_N : ∀ (n : N) (s : S), orb ((n : S) * s) = orb s := fun n s ↦
    horb_eq _ _ fun a ↦ by
      have h := congrFun (horb_mul n.1 s) a
      rw [h, (hN_iff n.1).mp n.2, horb_pair]
  have horb_cont : Continuous orb := by
    have hcoord : ∀ i : Fin d,
        (fun s : S ↦ orb s i) = fun s : S ↦ dotPair d e₀ (β s (Pi.single i 1)) :=
      fun i ↦ funext fun s ↦ by rw [horb_pair, dotPair_single_right, mul_one]
    refine continuous_pi fun i ↦ ?_
    rw [hcoord i]; simp_rw [dotPair_def]
    have hsum : ∀ m : ℕ, ∀ f : Fin m → S → F, (∀ j, Continuous (f j)) →
        Continuous (fun s : S ↦ ∑ j : Fin m, f j s) := by
      intro m
      induction m with
      | zero => intro _ _; simp_rw [Fin.sum_univ_zero]; exact continuous_const
      | succ m ih =>
        intro f hf; simp_rw [Fin.sum_univ_castSucc]
        exact (ih _ fun j ↦ hf j.castSucc).add (hf (Fin.last m))
    exact hsum d _ fun j ↦ continuous_const.mul ((continuous_apply j).comp (hβ_cont _))
  have hρ_span_orb : ∀ (s : S) {y : W},
      ρ s y ∈ twistedSpan α ψ e₀ ↔ y ∈ twistedSpan α ψ (orb s) := by
    intro s y
    have himg : ∀ {b₁ b₂ : Fin d → F} (g : S),
        (∀ a : Fin d → F, dotPair d b₂ (β g a) = dotPair d b₁ a) →
        ∀ {z : W}, z ∈ twistedSpan α ψ b₁ → ρ g z ∈ twistedSpan α ψ b₂ := by
      intro b₁ b₂ g hpair z hz
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact (twistedSpan α ψ b₂).zero_mem)
        (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [map_add]; exact (twistedSpan α ψ b₂).add_mem hx₁ hx₂)
        (fun r x _ hx ↦ by rw [map_smul]; exact (twistedSpan α ψ b₂).smul_mem r hx) hz
      rintro _ ⟨a, v, rfl⟩
      rw [map_sub, map_smul, h_intertwine, ← hpair a]
      exact sub_mem_twistedSpan α ψ b₂ (β g a) (ρ g v)
    constructor
    · intro hsy
      have hpair_inv : ∀ a : Fin d → F, dotPair d (orb s) (β s⁻¹ a) = dotPair d e₀ a := fun a ↦ by
        have h := congrFun (horb_mul s s⁻¹) a
        rw [mul_inv_cancel, horb_one] at h; exact h.symm
      have h1 := himg s⁻¹ hpair_inv hsy
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h1
      exact h1
    · exact himg s (horb_pair s)
  have hN_of_orb_eq : ∀ {s₁ s₂ : S}, orb s₁ = orb s₂ → s₁ * s₂⁻¹ ∈ N := fun {s₁ s₂} heq ↦
    (hN_iff (s₁ * s₂⁻¹)).mpr <| horb_eq _ _ fun a ↦ by
      have hm1 := congrFun (horb_mul (s₁ * s₂⁻¹) s₂) (β s₂⁻¹ a)
      change dotPair d (orb ((s₁ * s₂⁻¹) * s₂)) (β s₂⁻¹ a) =
        dotPair d (orb (s₁ * s₂⁻¹)) (β s₂ (β s₂⁻¹ a)) at hm1
      have hβ_inv : β s₂ (β s₂⁻¹ a) = a := by
        rw [← LinearMap.comp_apply, ← hβ_mul, mul_inv_cancel, hβ_one, LinearMap.id_apply]
      rw [inv_mul_cancel_right, hβ_inv] at hm1
      have hm2 := congrFun (horb_mul s₂ s₂⁻¹) a
      change dotPair d (orb (s₂ * s₂⁻¹)) a = dotPair d (orb s₂) (β s₂⁻¹ a) at hm2
      rw [mul_inv_cancel, horb_one] at hm2
      rw [← hm1, heq, ← hm2]
  let φ_fun (w : twistedSpan α ψ 0) (s : S) : W ⧸ twistedSpan α ψ e₀ :=
    Submodule.Quotient.mk (ρ s w.1)
  have hφ_mem : ∀ w : twistedSpan α ψ 0,
      φ_fun w ∈ Representation.compactSmoothIndSubmodule N stalkRep := by
    intro w
    obtain ⟨U_w, hUw⟩ := (Representation.isSmooth_iff.mp hρ_smooth) w.1
    have hex_vanish_near_zero : ∃ m_small : ℤ,
        ∀ b ∈ TauCeti.localLatticeBox F d (c - m_small), w.1 ∈ twistedSpan α ψ b := by
      have hw0 : w.1 ∈ Submodule.span ℂ
          {u : W | ∃ (a : Fin d → F) (v : W), u = α a v - ψ (dotPair d 0 a) • v} := w.2
      rw [Submodule.mem_span_iff_exists_finset_subset] at hw0
      rcases hw0 with ⟨fc, t, htsub, _, hw_sum⟩
      have hex_g : ∀ x : t, ∃ (a : Fin d → F) (v : W), x.1 = α a v - ψ (dotPair d 0 a) • v :=
        fun x ↦ htsub x.2
      choose ag vg hg_eq using hex_g
      choose ka hka using fun x : t ↦ TauCeti.exists_mem_localLatticeBox (ag x)
      obtain ⟨m_small, _, hm_le⟩ := exists_int_le_finset t.attach 0 fun x ↦ ka x
      refine ⟨m_small, fun b hb ↦ ?_⟩
      rw [← hw_sum, ← Finset.sum_attach t (fun z ↦ fc z • z)]
      refine sum_mem fun x _ ↦ Submodule.smul_mem _ _ ?_
      rw [hg_eq x, dotPair_zero_left, AddChar.map_zero_eq_one]
      have ha_mem : ag x ∈ TauCeti.localLatticeBox F d m_small :=
        TauCeti.localLatticeBox_antitone (F := F) d (hm_le x (Finset.mem_attach _ _)) (hka x)
      have h1 : ψ (dotPair d b (ag x)) = 1 := by
        rw [dotPair_comm]; exact psi_dotPair_eq_one hc_triv ha_mem hb
      rw [← h1]
      exact sub_mem_twistedSpan α ψ b (ag x) (vg x)
    obtain ⟨m_small, hm_small⟩ := hex_vanish_near_zero
    obtain ⟨n_big, hn_big⟩ := hα_smooth w.1
    have hvanish_outside : ∀ b : Fin d → F, b ∉ TauCeti.localLatticeBox F d (c - n_big) →
        w.1 ∈ twistedSpan α ψ b := fun b hb_not ↦ by
      have hnot := mt (mem_localLatticeBox_dual_iff hc_triv hc_nontriv n_big b).mp hb_not
      push Not at hnot
      rcases hnot with ⟨u, hu_mem, hub_ne⟩
      rw [dotPair_comm] at hub_ne
      have hgen : α u w.1 - ψ (dotPair d b u) • w.1 ∈ twistedSpan α ψ b :=
        sub_mem_twistedSpan α ψ b u w.1
      rw [hn_big u hu_mem, show w.1 - ψ (dotPair d b u) • w.1 =
        (1 - ψ (dotPair d b u)) • w.1 by rw [sub_smul, one_smul]] at hgen
      have hne : (1 : ℂ) - ψ (dotPair d b u) ≠ 0 := sub_ne_zero.mpr hub_ne.symm
      have hw_eq : w.1 = (1 - ψ (dotPair d b u))⁻¹ • ((1 - ψ (dotPair d b u)) • w.1) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [hw_eq]; exact Submodule.smul_mem _ _ hgen
    let Kshell : Set (Fin d → F) :=
      (TauCeti.localLatticeBox F d (c - n_big) : Set (Fin d → F)) \
        (TauCeti.localLatticeBox F d (c - m_small) : Set (Fin d → F))
    have hKshell_comp : IsCompact Kshell :=
      (TauCeti.isCompact_localLatticeBox (F := F) d (c - n_big)).diff
        (TauCeti.isOpen_localLatticeBox (F := F) d (c - m_small))
    have hKshell_ne_zero : ∀ b ∈ Kshell, b ≠ 0 := fun b hb h0 ↦
      hb.2 (h0 ▸ (TauCeti.localLatticeBox F d (c - m_small)).zero_mem)
    choose O_b sec_b hO_open hb_mem_O hsec_cont hsec_orb using
      fun b : Kshell ↦ h_sec b.1 (hKshell_ne_zero b.1 b.2)
    have hex_clopen : ∀ b : Kshell, ∃ V : Set (Fin d → F),
        IsCompact V ∧ IsOpen V ∧ b.1 ∈ V ∧ V ⊆ O_b b := fun b ↦ by
      have hnhds : (fun u ↦ b.1 + u) ⁻¹' O_b b ∈ 𝓝 (0 : Fin d → F) :=
        ((hO_open b).preimage (continuous_const.add continuous_id)).mem_nhds
          (by simpa using hb_mem_O b)
      obtain ⟨k_b, hk_b⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hnhds
      let V : Set (Fin d → F) := b.1 +ᵥ (TauCeti.localLatticeBox F d k_b : Set (Fin d → F))
      refine ⟨V,
        (TauCeti.isCompact_localLatticeBox (F := F) d k_b).image
          (continuous_const.add continuous_id),
        (Homeomorph.addLeft b.1).isOpenMap _ (TauCeti.isOpen_localLatticeBox (F := F) d k_b),
        ⟨0, (TauCeti.localLatticeBox F d k_b).zero_mem, by simp⟩,
        fun x ⟨u, hu, hxu⟩ ↦ hxu ▸ hk_b hu⟩
    choose V_b hV_comp hV_open hb_mem_V hV_sub_O using hex_clopen
    obtain ⟨t_cov, ht_cov⟩ := hKshell_comp.elim_finite_subcover V_b hV_open
      fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hb_mem_V ⟨x, hx⟩⟩
    let C : Set S := ⋃ b ∈ t_cov, sec_b b '' V_b b
    have hC_comp : IsCompact C := t_cov.isCompact_biUnion fun b _ ↦
      (hV_comp b).image_of_continuousOn ((hsec_cont b).mono (hV_sub_O b))
    refine ⟨⟨fun n s ↦ ?_, U_w, fun u hu s ↦ ?_⟩, C, hC_comp, fun s hs ↦ ?_⟩
    · change Submodule.Quotient.mk (ρ ((n : S) * s) w.1) =
        stalkRep n (Submodule.Quotient.mk (ρ s w.1))
      rw [map_mul, mul_apply_eq_comp]; rfl
    · change Submodule.Quotient.mk (ρ (s * u) w.1) = Submodule.Quotient.mk (ρ s w.1)
      rw [map_mul, mul_apply_eq_comp, hUw u hu]
    · have hnot_span : ρ s w.1 ∉ twistedSpan α ψ e₀ := fun hmem ↦
        hs ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
      rw [hρ_span_orb] at hnot_span
      have horb_mem : orb s ∈ Kshell :=
        ⟨by_contra fun h ↦ hnot_span (hvanish_outside (orb s) h),
          fun h ↦ hnot_span (hm_small (orb s) h)⟩
      rcases Set.mem_iUnion₂.mp (ht_cov horb_mem) with ⟨b, hb_t, hb_V⟩
      let s₀ : S := sec_b b (orb s)
      have hs₀_C : s₀ ∈ C := Set.mem_iUnion₂.mpr ⟨b, hb_t, orb s, hb_V, rfl⟩
      have hn_mem : s * s₀⁻¹ ∈ N := hN_of_orb_eq (hsec_orb b (orb s) (hV_sub_O b hb_V)).symm
      exact Set.mem_mul.mpr ⟨s * s₀⁻¹, hn_mem, s₀, hs₀_C, inv_mul_cancel_right s s₀⟩
  let Φ_map : Representation.IntertwiningMap kerRep (Representation.compactSmoothInd N stalkRep) :=
    { toLinearMap :=
        { toFun w := ⟨φ_fun w, hφ_mem w⟩
          map_add' w₁ w₂ := Subtype.ext <| funext fun s ↦ by
            simp only [Submodule.coe_add, Pi.add_apply, φ_fun, map_add, Submodule.Quotient.mk_add]
          map_smul' r w := Subtype.ext <| funext fun s ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, φ_fun, map_smul,
              Submodule.Quotient.mk_smul] }
      isIntertwining' g := LinearMap.ext fun w ↦ Subtype.ext <| funext fun s ↦ by
        change Submodule.Quotient.mk (ρ s (ρ g w.1)) = Submodule.Quotient.mk (ρ (s * g) w.1)
        rw [map_mul, mul_apply_eq_comp] }
  have hΦ_inj : Function.Injective Φ_map := by
    intro w₁ w₂ heq
    have hsub0 : Φ_map (w₁ - w₂) = 0 := by rw [map_sub, heq, sub_self]
    suffices hzero : ∀ w : twistedSpan α ψ 0, Φ_map w = 0 → w = 0 by
      exact sub_eq_zero.mp (hzero (w₁ - w₂) hsub0)
    intro w hw0
    apply Subtype.ext; change w.1 = 0
    have hb_all : ∀ b : Fin d → F, w.1 ∈ twistedSpan α ψ b := fun b ↦ by
      by_cases hb : b = 0
      · subst hb; exact w.2
      · obtain ⟨O, sec, -, hbO, -, hsec⟩ := h_sec b hb
        have h0 := congrFun (congrArg Subtype.val hw0) (sec b)
        change Submodule.Quotient.mk (ρ (sec b) w.1) = 0 at h0
        rwa [Submodule.Quotient.mk_eq_zero, hρ_span_orb, hsec b hbO] at h0
    obtain ⟨n, hn⟩ := hα_smooth w.1
    have hex_mb : ∀ b : TauCeti.localLatticeBox F d (c - n),
        ∃ m_b : ℤ, m_b ≤ n ∧
          latticeIsotypicProj α hα_add m_b (n := n) hc_triv b.2 hn = 0 := by
      intro b
      obtain ⟨m₀, hm₀⟩ := latticeIsotypicProj_eq_zero_of_mem_twistedSpan
        α hα_add hc_triv b.2 hn (hb_all b.1) hα_smooth
      exact ⟨min m₀ n, min_le_right _ _, hm₀ (min m₀ n) (min_le_left _ _)⟩
    choose m_b hm_b_le hm_b_zero using hex_mb
    let U_ball : TauCeti.localLatticeBox F d (c - n) → Set (Fin d → F) := fun b ↦
      b.1 +ᵥ (TauCeti.localLatticeBox F d (c - m_b b) : Set (Fin d → F))
    have hU_open : ∀ b, IsOpen (U_ball b) := fun b ↦
      (Homeomorph.addLeft b.1).isOpenMap _ (TauCeti.isOpen_localLatticeBox (F := F) d (c - m_b b))
    obtain ⟨t_b, ht_b⟩ :=
      (TauCeti.isCompact_localLatticeBox (F := F) d (c - n)).elim_finite_subcover U_ball hU_open
        fun x hx ↦ Set.mem_iUnion.mpr
          ⟨⟨x, hx⟩, 0, (TauCeti.localLatticeBox F d _).zero_mem, by simp⟩
    obtain ⟨M, _, hM_le_mb⟩ := exists_int_le_finset t_b n m_b
    have hP_M_zero : ∀ (b : Fin d → F) (hb : b ∈ TauCeti.localLatticeBox F d (c - n)),
        latticeIsotypicProj α hα_add M (n := n) hc_triv hb hn = 0 := by
      intro b hb
      rcases Set.mem_iUnion₂.mp (ht_b hb) with ⟨b₀, hb₀_t, u_diff, hu_diff, hb_eq⟩
      dsimp only at hb_eq; rw [vadd_eq_add] at hb_eq
      have hM_b₀ : M ≤ m_b b₀ := hM_le_mb b₀ hb₀_t
      have hmb_n : m_b b₀ ≤ n := hm_b_le b₀
      let G := latticeCosetQuot F d M n
      let H := latticeCosetQuot F d (m_b b₀) n
      let Q := latticeCosetQuot F d M (m_b b₀)
      let N_M := (TauCeti.localLatticeBox F d n).addSubgroupOf (TauCeti.localLatticeBox F d M)
      let H_M :=
        (TauCeti.localLatticeBox F d (m_b b₀)).addSubgroupOf (TauCeti.localLatticeBox F d M)
      have hN_le_H : N_M ≤ H_M := fun x hx ↦ TauCeti.localLatticeBox_antitone (F := F) d hmb_n hx
      let πGQ : G →+ Q := QuotientAddGroup.lift N_M (QuotientAddGroup.mk' H_M) fun x hx ↦
        (QuotientAddGroup.eq_zero_iff x).mpr (hN_le_H hx)
      let ιHG : H →+ G := QuotientAddGroup.lift
        ((TauCeti.localLatticeBox F d n).addSubgroupOf (TauCeti.localLatticeBox F d (m_b b₀)))
        ((QuotientAddGroup.mk' N_M).comp
          (AddSubgroup.inclusion (TauCeti.localLatticeBox_antitone (F := F) d hM_b₀)))
        fun x hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr hx
      have hι_inj : Function.Injective ιHG := fun h₁ h₂ heq ↦ by
        induction h₁ using Quotient.inductionOn with | h x₁ =>
        induction h₂ using Quotient.inductionOn with | h x₂ =>
        have hx12 : QuotientAddGroup.mk (s := N_M)
            ⟨x₁.1, TauCeti.localLatticeBox_antitone (F := F) d hM_b₀ x₁.2⟩ =
          QuotientAddGroup.mk (s := N_M)
            ⟨x₂.1, TauCeti.localLatticeBox_antitone (F := F) d hM_b₀ x₂.2⟩ := heq
        exact QuotientAddGroup.eq.mpr ((@QuotientAddGroup.eq _ _ N_M _ _).mp hx12)
      let termG : G → W := latticeIsotypicTerm α hα_add M hc_triv hb hn
      dsimp only [latticeIsotypicProj]
      suffices hsum0 : ∑ g : G, termG g = 0 by
        change ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, termG g = 0; rw [hsum0, smul_zero]
      rw [← Finset.sum_fiberwise_of_maps_to (g := πGQ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      induction q using Quotient.inductionOn with | h y =>
      let g₀ : G := QuotientAddGroup.mk y
      have hfib : Finset.univ.filter (fun g : G ↦ πGQ g = QuotientAddGroup.mk y) =
          Finset.univ.image (fun h : H ↦ g₀ + ιHG h) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hg
          induction g using Quotient.inductionOn with | h z =>
          have hzy : QuotientAddGroup.mk (s := H_M) y = QuotientAddGroup.mk (s := H_M) z :=
            hg.symm
          have hmem : -y.1 + z.1 ∈ TauCeti.localLatticeBox F d (m_b b₀) :=
            (@QuotientAddGroup.eq _ _ H_M _ _).mp hzy
          refine ⟨QuotientAddGroup.mk ⟨-y.1 + z.1, hmem⟩, ?_⟩
          change QuotientAddGroup.mk ⟨y.1 + (-y.1 + z.1), _⟩ = QuotientAddGroup.mk z
          congr 1; apply Subtype.ext; exact add_neg_cancel_left y.1 z.1
        · rintro ⟨h, rfl⟩
          induction h using Quotient.inductionOn with | h u =>
          change QuotientAddGroup.mk (y + ⟨u.1, _⟩) = QuotientAddGroup.mk y
          exact QuotientAddGroup.eq.mpr (by
            change -(y.1 + u.1) + y.1 ∈ TauCeti.localLatticeBox F d (m_b b₀)
            rw [show -(y.1 + u.1) + y.1 = -u.1 by abel]
            exact (TauCeti.localLatticeBox F d (m_b b₀)).neg_mem u.2)
      rw [hfib, Finset.sum_image (fun h₁ _ h₂ _ heq ↦ hι_inj (add_left_cancel heq))]
      have hterm_h : ∀ h : H, termG (g₀ + ιHG h) =
          ψ (-dotPair d b y.1) • α y.1
            (latticeIsotypicTerm α hα_add (m_b b₀) hc_triv b₀.2 hn h) := fun h ↦ by
        induction h using Quotient.inductionOn with | h u =>
        change ψ (-dotPair d b (y.1 + u.1)) • α (y.1 + u.1) w.1 =
          ψ (-dotPair d b y.1) • α y.1 (ψ (-dotPair d b₀.1 u.1) • α u.1 w.1)
        have hψ_diff : ψ (dotPair d u.1 u_diff) = 1 := psi_dotPair_eq_one hc_triv u.2 hu_diff
        have hψ_bu : ψ (-dotPair d b u.1) = ψ (-dotPair d b₀.1 u.1) := by
          rw [← hb_eq, dotPair_add_left, dotPair_comm d u_diff u.1, neg_add,
            AddChar.map_add_eq_mul, show ψ (-dotPair d u.1 u_diff) = 1 by
              rw [AddChar.map_neg_eq_inv, hψ_diff, inv_one], mul_one]
        rw [dotPair_add_right, neg_add, AddChar.map_add_eq_mul, hψ_bu, hα_add,
          LinearMap.comp_apply, map_smul, smul_smul]
      simp_rw [hterm_h]
      rw [← Finset.smul_sum, ← map_sum]
      have hP0 := hm_b_zero b₀
      dsimp only [latticeIsotypicProj] at hP0
      have hcard_ne : (Fintype.card H : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
      have hsumH0 : ∑ q : H, latticeIsotypicTerm α hα_add (m_b b₀) hc_triv b₀.2 hn q = 0 := by
        have h := congrArg ((Fintype.card H : ℂ) • ·) hP0
        rwa [smul_zero, smul_smul, mul_inv_cancel₀ hcard_ne, one_smul] at h
      rw [hsumH0, map_zero, smul_zero]
    have hrep_ex : ∀ r : latticeCosetQuot F d (c - n) (c - M),
        ∃ b : TauCeti.localLatticeBox F d (c - n), QuotientAddGroup.mk b = r := fun r ↦ by
      induction r using Quotient.inductionOn with | h b => exact ⟨b, rfl⟩
    choose repM hrepM using hrep_ex
    rw [← sum_latticeIsotypicProj_eq_self α hα_zero hα_add M hc_triv hc_nontriv repM hrepM hn]
    exact Finset.sum_eq_zero fun r _ ↦ hP_M_zero (repM r).1 (repM r).2
  have hΦ_surj : Function.Surjective Φ_map := by
    intro f
    obtain ⟨⟨hL_f, U_f, hR_f⟩, C, hC_comp, hsupp_f⟩ :=
      Representation.mem_compactSmoothIndSubmodule_iff.mp f.2
    have horb_ne_zero : ∀ s : S, orb s ≠ 0 := fun s h0 ↦ he₀ <| horb_eq _ _ fun a ↦ by
      have h := congrFun (horb_mul s s⁻¹) a
      change dotPair d (orb (s * s⁻¹)) a = dotPair d (orb s) (β s⁻¹ a) at h
      rw [mul_inv_cancel, horb_one, h0, dotPair_zero_left] at h
      rw [h, dotPair_zero_left]
    let K_orb : Set (Fin d → F) := orb '' C
    have hK_orb_comp : IsCompact K_orb := hC_comp.image horb_cont
    have hsupp_orb : ∀ s ∈ Function.support (f : S → W ⧸ twistedSpan α ψ e₀), orb s ∈ K_orb := by
      intro s hs
      rcases Set.mem_mul.mp (hsupp_f hs) with ⟨n, hnN, x, hxC, rfl⟩
      rw [horb_left_N ⟨n, hnN⟩ x]; exact ⟨x, hxC, rfl⟩
    have hex_local : ∀ b₀ : K_orb, ∃ (k : ℤ) (v₀ : W),
        0 ∉ b₀.1 +ᵥ (TauCeti.localLatticeBox F d k : Set (Fin d → F)) ∧
        ∀ s : S, orb s ∈ b₀.1 +ᵥ (TauCeti.localLatticeBox F d k : Set (Fin d → F)) →
          Submodule.Quotient.mk (ρ s v₀) = (f : S → W ⧸ twistedSpan α ψ e₀) s := by
      rintro ⟨b₀, x, hxC, rfl⟩
      obtain ⟨O, sec, hO_open, hbx_O, hsec_cont, hsec_orb⟩ := h_sec (orb x) (horb_ne_zero x)
      let n₀ : N := ⟨x * (sec (orb x))⁻¹, hN_of_orb_eq (hsec_orb (orb x) hbx_O).symm⟩
      let sec' : (Fin d → F) → S := fun b' ↦ (n₀ : S) * sec b'
      have hsec'_cont : ContinuousOn sec' O :=
        (continuous_const_mul (n₀ : S)).comp_continuousOn hsec_cont
      have hsec'_x : sec' (orb x) = x := by
        dsimp only [sec', n₀]; exact inv_mul_cancel_right x (sec (orb x))
      have hsec'_orb : ∀ b' ∈ O, orb (sec' b') = b' := fun b' hb' ↦ by
        dsimp only [sec']; rw [horb_left_N n₀ (sec b'), hsec_orb b' hb']
      obtain ⟨v_x, hv_x⟩ := Submodule.Quotient.mk_surjective _
        ((f : S → W ⧸ twistedSpan α ψ e₀) x)
      let v₀ : W := ρ x⁻¹ v_x
      obtain ⟨U₀, hU₀⟩ := (Representation.isSmooth_iff.mp hρ_smooth) v₀
      let W_open : Set (Fin d → F) :=
        {b' ∈ O | b' ≠ 0 ∧ x⁻¹ * sec' b' ∈ U_f ∧ (sec' b')⁻¹ * x ∈ U₀}
      have hW_nhds : W_open ∈ 𝓝 (orb x) := by
        have hO_nhds : O ∈ 𝓝 (orb x) := hO_open.mem_nhds hbx_O
        have hsec'_at : ContinuousAt sec' (orb x) := hsec'_cont.continuousAt hO_nhds
        have h1 : {b' : Fin d → F | b' ≠ 0} ∈ 𝓝 (orb x) :=
          isOpen_compl_singleton.mem_nhds (horb_ne_zero x)
        have h2_at : ContinuousAt (fun b' : Fin d → F ↦ x⁻¹ * sec' b') (orb x) :=
          continuousAt_const.mul hsec'_at
        have h2 : {b' : Fin d → F | x⁻¹ * sec' b' ∈ U_f} ∈ 𝓝 (orb x) :=
          h2_at.preimage_mem_nhds
            (by rw [hsec'_x, inv_mul_cancel]; exact U_f.isOpen.mem_nhds U_f.one_mem)
        have h3_at : ContinuousAt (fun b' : Fin d → F ↦ (sec' b')⁻¹ * x) (orb x) :=
          hsec'_at.inv.mul continuousAt_const
        have h3 : {b' : Fin d → F | (sec' b')⁻¹ * x ∈ U₀} ∈ 𝓝 (orb x) :=
          h3_at.preimage_mem_nhds
            (by rw [hsec'_x, inv_mul_cancel]; exact U₀.isOpen.mem_nhds U₀.one_mem)
        exact Filter.inter_mem hO_nhds (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
      have hshift_nhds : (fun u ↦ orb x + u) ⁻¹' W_open ∈ 𝓝 (0 : Fin d → F) :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using hW_nhds)
      obtain ⟨k, hk⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hshift_nhds
      refine ⟨k, v₀, ?_, fun s hs ↦ ?_⟩
      · rintro ⟨u, hu, h0⟩; exact (hk hu).2.1 h0
      · rcases hs with ⟨u, hu, hsu⟩
        dsimp only at hsu; rw [vadd_eq_add] at hsu
        have hmemW : orb s ∈ W_open := hsu ▸ hk hu
        rcases hmemW with ⟨hsO, -, hUf, hU0_mem⟩
        let n_s : N := ⟨s * (sec' (orb s))⁻¹, hN_of_orb_eq (hsec'_orb (orb s) hsO).symm⟩
        have hs_eq : s = (n_s : S) * sec' (orb s) := (inv_mul_cancel_right s _).symm
        have hmul_app : ∀ g₁ g₂ : S, ∀ y : W, ρ g₁ (ρ g₂ y) = ρ (g₁ * g₂) y := fun g₁ g₂ y ↦ by
          rw [map_mul, mul_apply_eq_comp]
        have hbase_v : ρ (sec' (orb s)) v₀ = v_x := by
          calc ρ (sec' (orb s)) v₀
              = ρ (sec' (orb s)) (ρ ((sec' (orb s))⁻¹ * x) v₀) := by
                  rw [hU₀ ((sec' (orb s))⁻¹ * x) hU0_mem]
            _ = ρ (sec' (orb s) * ((sec' (orb s))⁻¹ * x)) v₀ :=
                  hmul_app (sec' (orb s)) ((sec' (orb s))⁻¹ * x) v₀
            _ = ρ x (ρ x⁻¹ v_x) := by rw [mul_inv_cancel_left]
            _ = v_x := by rw [hmul_app, mul_inv_cancel, map_one]; rfl
        have hbase_f : (f : S → W ⧸ twistedSpan α ψ e₀) (sec' (orb s)) =
            (f : S → W ⧸ twistedSpan α ψ e₀) x := by
          have hsec_mul : sec' (orb s) = x * (x⁻¹ * sec' (orb s)) := (mul_inv_cancel_left x _).symm
          rw [hsec_mul, hR_f _ hUf x]
        rw [hs_eq, map_mul, mul_apply_eq_comp, hbase_v, hL_f n_s, hbase_f, ← hv_x]; rfl
    choose k_loc v_loc h0_not_loc heval_loc using hex_local
    obtain ⟨t_orb, ht_orb⟩ := hK_orb_comp.elim_finite_subcover
      (fun b ↦ b.1 +ᵥ (TauCeti.localLatticeBox F d (k_loc b) : Set (Fin d → F)))
      (fun b ↦ (Homeomorph.addLeft b.1).isOpenMap _
        (TauCeti.isOpen_localLatticeBox (F := F) d (k_loc b)))
      fun b hb ↦ Set.mem_iUnion.mpr ⟨⟨b, hb⟩, 0, (TauCeti.localLatticeBox F d _).zero_mem, by simp⟩
    obtain ⟨K, _, hk_le_K⟩ := exists_int_ge_finset t_orb 0 k_loc
    obtain ⟨s_rep, hs_inter, hs_disj, hs_cov⟩ :=
      TauCeti.exists_coset_representatives_localLatticeBox hK_orb_comp K
    have hex_coset_vec : ∀ a : s_rep, ∃ (b_rep : Fin d → F) (p : W),
        b_rep +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) =
          a.1 +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) ∧
        p ∈ twistedSpan α ψ 0 ∧
        (∀ s : S, orb s ∈ a.1 +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) →
          Submodule.Quotient.mk (ρ s p) = (f : S → W ⧸ twistedSpan α ψ e₀) s) ∧
        (∀ s : S, orb s ∉ a.1 +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) →
          (Submodule.Quotient.mk (ρ s p) : W ⧸ twistedSpan α ψ e₀) = 0) := by
      intro a
      obtain ⟨b_pt, hb_Korb, hb_aK⟩ := hs_inter a.1 a.2
      have hcoset_eq : b_pt +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) =
          a.1 +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) := by
        let u₀ := b_pt - a.1
        have hu₀ : u₀ ∈ TauCeti.localLatticeBox F d K := hb_aK
        have hb_eq : b_pt = a.1 + u₀ := by dsimp only [u₀]; abel
        ext z; simp only [Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
        exact ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨u₀ + u, (TauCeti.localLatticeBox F d K).add_mem hu₀ hu,
            by rw [← hzu, hb_eq, add_assoc]⟩,
          fun ⟨u, hu, hzu⟩ ↦ ⟨-u₀ + u,
            (TauCeti.localLatticeBox F d K).add_mem
              ((TauCeti.localLatticeBox F d K).neg_mem hu₀) hu,
            by rw [← hzu, hb_eq]; abel⟩⟩
      rcases Set.mem_iUnion₂.mp (ht_orb hb_Korb) with ⟨b_t, hb_t_mem, u₁, hu₁, hb_pt_eq⟩
      dsimp only at hb_pt_eq; rw [vadd_eq_add] at hb_pt_eq
      have hsub_loc : b_pt +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) ⊆
          b_t.1 +ᵥ (TauCeti.localLatticeBox F d (k_loc b_t) : Set (Fin d → F)) := by
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨u₁ + u, (TauCeti.localLatticeBox F d (k_loc b_t)).add_mem hu₁
          (TauCeti.localLatticeBox_antitone (F := F) d (hk_le_K b_t hb_t_mem) hu), ?_⟩
        dsimp only; rw [vadd_eq_add, vadd_eq_add, ← hb_pt_eq, add_assoc]
      let v₀ : W := v_loc b_t
      obtain ⟨n_v, hn_v⟩ := hα_smooth v₀
      obtain ⟨n_b, hn_b⟩ := TauCeti.exists_mem_localLatticeBox b_pt
      let n_lvl : ℤ := max n_v (max (c - n_b) (c - K))
      have hv_nlvl : ∀ u ∈ TauCeti.localLatticeBox F d n_lvl, α u v₀ = v₀ :=
        fun u hu ↦ hn_v u (TauCeti.localLatticeBox_antitone (F := F) d (le_max_left _ _) hu)
      have hb_nlvl : b_pt ∈ TauCeti.localLatticeBox F d (c - n_lvl) :=
        TauCeti.localLatticeBox_antitone (F := F) d
          (by have : c - n_b ≤ n_lvl := (le_max_left _ _).trans (le_max_right _ _); omega) hn_b
      let p : W := latticeIsotypicProj α hα_add (c - K) (n := n_lvl) hc_triv hb_nlvl hv_nlvl
      have hb_not_K : b_pt - 0 ∉ TauCeti.localLatticeBox F d (c - (c - K)) := by
        rw [sub_zero, show c - (c - K) = K by ring]; intro hmem
        have h0_in : (0 : Fin d → F) ∈ b_pt +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) :=
          ⟨-b_pt, (TauCeti.localLatticeBox F d K).neg_mem hmem, by simp⟩
        exact h0_not_loc b_t (hsub_loc h0_in)
      have hp_mem0 : p ∈ twistedSpan α ψ 0 :=
        latticeIsotypicProj_mem_other_twistedSpan α hα_add (c - K) hc_triv hc_nontriv
          hb_nlvl hb_not_K hv_nlvl
      refine ⟨b_pt, p, hcoset_eq, hp_mem0, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · rw [← hcoset_eq] at hs
        have heval_v₀ := heval_loc b_t s (hsub_loc hs)
        rcases hs with ⟨u_s, hu_s, horb_eq_u⟩
        dsimp only at horb_eq_u; rw [vadd_eq_add] at horb_eq_u
        have horb_nlvl : orb s ∈ TauCeti.localLatticeBox F d (c - n_lvl) := by
          rw [← horb_eq_u]
          exact (TauCeti.localLatticeBox F d (c - n_lvl)).add_mem hb_nlvl
            (TauCeti.localLatticeBox_antitone (F := F) d
              (by have : c - K ≤ n_lvl := (le_max_right _ _).trans (le_max_right _ _); omega) hu_s)
        have hp_eq_orbs : p = latticeIsotypicProj α hα_add (c - K) (n := n_lvl)
            hc_triv horb_nlvl hv_nlvl := by
          dsimp only [p, latticeIsotypicProj]
          congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
          induction q using Quotient.inductionOn with | h x =>
          change ψ (-dotPair d b_pt x.1) • α x.1 v₀ = ψ (-dotPair d (orb s) x.1) • α x.1 v₀
          have h1 : ψ (dotPair d x.1 u_s) = 1 :=
            psi_dotPair_eq_one hc_triv x.2 (by rwa [show c - (c - K) = K by ring])
          have hpsi_eq : ψ (-dotPair d (orb s) x.1) = ψ (-dotPair d b_pt x.1) := by
            rw [← horb_eq_u, dotPair_add_left, dotPair_comm d u_s x.1, neg_add,
              AddChar.map_add_eq_mul, show ψ (-dotPair d x.1 u_s) = 1 by
                rw [AddChar.map_neg_eq_inv, h1, inv_one], mul_one]
          rw [hpsi_eq]
        have hdiff_mem : p - v₀ ∈ twistedSpan α ψ (orb s) := by
          rw [hp_eq_orbs]
          exact latticeIsotypicProj_sub_mem_twistedSpan α hα_add (c - K) hc_triv horb_nlvl hv_nlvl
        rw [← hρ_span_orb s, map_sub] at hdiff_mem
        rw [← heval_v₀, Submodule.Quotient.eq]; exact hdiff_mem
      · rw [← hcoset_eq] at hs
        have hdiff_not : b_pt - orb s ∉ TauCeti.localLatticeBox F d (c - (c - K)) := by
          rw [show c - (c - K) = K by ring]; intro hmem
          refine hs ⟨orb s - b_pt, ?_, by dsimp only; rw [vadd_eq_add]; abel⟩
          simpa [sub_eq_add_neg, add_comm] using (TauCeti.localLatticeBox F d K).neg_mem hmem
        have hp_span : p ∈ twistedSpan α ψ (orb s) :=
          latticeIsotypicProj_mem_other_twistedSpan α hα_add (c - K) hc_triv hc_nontriv
            hb_nlvl hdiff_not hv_nlvl
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((hρ_span_orb s).mpr hp_span)
    choose _ p_coset _ hp_mem0 hp_in hp_out using hex_coset_vec
    let w_total : twistedSpan α ψ 0 :=
      ⟨∑ a : s_rep, p_coset a, sum_mem fun a _ ↦ hp_mem0 a⟩
    refine ⟨w_total, Subtype.ext <| funext fun s ↦ ?_⟩
    change Submodule.Quotient.mk (ρ s (∑ a : s_rep, p_coset a)) =
      (f : S → W ⧸ twistedSpan α ψ e₀) s
    rw [map_sum, show (Submodule.Quotient.mk (∑ a : s_rep, ρ s (p_coset a)) :
        W ⧸ twistedSpan α ψ e₀) = ∑ a : s_rep, Submodule.Quotient.mk (ρ s (p_coset a)) from
      map_sum (twistedSpan α ψ e₀).mkQ _ _]
    by_cases hsf : s ∈ Function.support (f : S → W ⧸ twistedSpan α ψ e₀)
    · obtain ⟨a₀, ha₀_mem, u₀, hu₀, ha₀_eq⟩ := hs_cov (orb s) (hsupp_orb s hsf)
      have hin : orb s ∈ a₀ +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F)) :=
        ⟨u₀, hu₀, ha₀_eq⟩
      rw [Finset.sum_eq_single ⟨a₀, ha₀_mem⟩]
      · exact hp_in ⟨a₀, ha₀_mem⟩ s hin
      · intro a _ hne
        refine hp_out a s fun hin' ↦ ?_
        exact Set.disjoint_left.mp
          (hs_disj a.1 a.2 a₀ ha₀_mem (fun heq ↦ hne (Subtype.ext heq))) hin' hin
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [Function.notMem_support.mp hsf]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hin : orb s ∈ a.1 +ᵥ (TauCeti.localLatticeBox F d K : Set (Fin d → F))
      · rw [hp_in a s hin, Function.notMem_support.mp hsf]
      · exact hp_out a s hin
  let e_lin : twistedSpan α ψ 0 ≃ₗ[ℂ] Representation.compactSmoothIndSubmodule N stalkRep :=
    LinearEquiv.ofBijective Φ_map.toLinearMap ⟨hΦ_inj, hΦ_surj⟩
  exact ⟨{ toLinearEquiv := e_lin, isIntertwining' := Φ_map.isIntertwining' }, fun _ _ ↦ rfl⟩

end AbstractClifford

end PadicGL
