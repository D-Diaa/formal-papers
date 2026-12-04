module

public import PaperLib.LinearAlgebra.CliffordAlgebra.ArfDickson
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.LinearAlgebra.CliffordAlgebra.EvenCentralizer
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Characteristic-2 Arf Invariant Gauss Sum and Lagrangian Vanishing

This module develops the canonical `ZMod 2`-valued Arf invariant of nondegenerate quadratic forms
over `ZMod 2`, its Arf--Brown Gauss-sum evaluation over `ℤ` and `ℂ`, and its vanishing in the
presence of a totally singular Lagrangian subspace.

## Main results

* `QuadraticForm.hasSymplecticPolarBasis_of_nondegenerate`: over any characteristic-`2` field,
  every finite-dimensional quadratic form with nondegenerate polar bilinear form admits a
  symplectic polar basis.
* `QuadraticForm.finrank_eq_two_mul_of_isSymplecticPolarFrame`: a vector space admitting a
  basis indexed by `Fin m ⊕ Fin m` has dimension `2 * m`.
* `QuadraticForm.zmod2EquivArfQuotient` and `QuadraticForm.arfInvariantZMod2`: canonical
  identification `ZMod 2 ≃+ ZMod 2 ⧸ ℘(ZMod 2)` and the resulting `ZMod 2`-valued Arf invariant,
  together with coordinate evaluation, isometry invariance, and orthogonal-sum additivity.
* `QuadraticForm.sum_neg_one_pow_eq_arfInvariantZMod2` and
  `QuadraticForm.sum_complex_neg_one_pow_eq_arfInvariantZMod2`: the Arf--Brown Gauss-sum identity
  `∑ x : V, (-1) ^ (Q x).val = (-1) ^ (Q.arfInvariantZMod2 h).val * 2 ^ (finrank / 2)` over `ℤ`
  and `ℂ`.
* `QuadraticForm.sum_neg_one_pow_eq_two_pow_of_totallySingularLagrangian` and
  `QuadraticForm.arfInvariantZMod2_eq_zero_of_exists_totallySingularLagrangian`: if a nondegenerate
  quadratic form over `ZMod 2` admits a totally singular subspace of half the ambient dimension,
  its Gauss sum equals `2 ^ (finrank / 2)` and its Arf invariant vanishes.
* Concrete evaluations on `zmod2HyperbolicForm` (Arf invariant `0`) and `zmod2AnisotropicForm`
  (Arf invariant `1`, hence admitting no totally singular Lagrangian subspace).
-/

public section

namespace QuadraticForm

section SymplecticPolarBasis

/-- Over a field `K` of characteristic `2`, every quadratic form `Q` on a finite-dimensional
vector space whose polar bilinear form `Q.polarBilin` is nondegenerate admits a symplectic polar
basis. -/
theorem hasSymplecticPolarBasis_of_nondegenerate {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) : Q.HasSymplecticPolarBasis :=
  hasSymplecticPolarBasis_of_polarBilin_nondegenerate hQ

/-- A vector space over a field `K` equipped with a basis indexed by `Fin m ⊕ Fin m` has
dimension `2 * m`. -/
theorem finrank_eq_two_mul_of_isSymplecticPolarFrame {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {m : ℕ} (b : Module.Basis (Fin m ⊕ Fin m) K V) :
    Module.finrank K V = 2 * m := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, two_mul]

end SymplecticPolarBasis

section ArfInvariantZMod2

/-- The Artin--Schreier homomorphism `x ↦ x ^ 2 - x` on `ZMod 2` has trivial range. -/
@[simp]
theorem range_artinSchreierHom_zmod2 : (ExpChar.artinSchreierHom (ZMod 2) 2).range = ⊥ := by
  ext y
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨x, rfl⟩
    rw [ExpChar.artinSchreierHom_apply]
    fin_cases x <;> decide
  · rintro rfl
    exact ⟨0, map_zero _⟩

/-- Canonical additive equivalence `ZMod 2 ≃+ ZMod 2 ⧸ (ExpChar.artinSchreierHom (ZMod 2) 2).range`
induced by the vanishing of the Artin--Schreier map on `ZMod 2`. -/
@[expose] def zmod2EquivArfQuotient :
    ZMod 2 ≃+ ZMod 2 ⧸ (ExpChar.artinSchreierHom (ZMod 2) 2).range where
  toFun := QuotientAddGroup.mk' (ExpChar.artinSchreierHom (ZMod 2) 2).range
  invFun := QuotientAddGroup.lift (ExpChar.artinSchreierHom (ZMod 2) 2).range
    (AddMonoidHom.id (ZMod 2)) (fun x hx ↦ by rw [range_artinSchreierHom_zmod2] at hx; exact hx)
  left_inv _ := rfl
  right_inv q := QuotientAddGroup.induction_on q fun _ ↦ rfl
  map_add' := map_add _

/-- Forward evaluation of `zmod2EquivArfQuotient`. -/
@[simp]
theorem zmod2EquivArfQuotient_apply (x : ZMod 2) :
    zmod2EquivArfQuotient x =
      QuotientAddGroup.mk' (ExpChar.artinSchreierHom (ZMod 2) 2).range x := rfl

/-- Inverse evaluation of `zmod2EquivArfQuotient` on `QuotientAddGroup.mk'`. -/
theorem zmod2EquivArfQuotient_symm_mk' (x : ZMod 2) :
    zmod2EquivArfQuotient.symm
      (QuotientAddGroup.mk' (ExpChar.artinSchreierHom (ZMod 2) 2).range x) = x := rfl

/-- Inverse evaluation of `zmod2EquivArfQuotient` on `QuotientAddGroup.mk`. -/
@[simp]
theorem zmod2EquivArfQuotient_symm_mk (x : ZMod 2) :
    zmod2EquivArfQuotient.symm (QuotientAddGroup.mk x) = x := rfl

/-- Canonical `ZMod 2`-valued Arf invariant of a quadratic form over `ZMod 2` admitting a
symplectic polar basis. -/
@[expose] noncomputable def arfInvariantZMod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (h : Q.HasSymplecticPolarBasis) : ZMod 2 :=
  zmod2EquivArfQuotient.symm (Q.arfInvariant h)

/-- Defining formula for `QuadraticForm.arfInvariantZMod2`. -/
theorem arfInvariantZMod2_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (h : Q.HasSymplecticPolarBasis) :
    Q.arfInvariantZMod2 h = zmod2EquivArfQuotient.symm (Q.arfInvariant h) := rfl

/-- In any symplectic polar basis `b`, `Q.arfInvariantZMod2 h` equals `CliffordAlgebra.arfScalar`
in that basis. -/
theorem arfInvariantZMod2_eq_arfScalar {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (h : Q.HasSymplecticPolarBasis) {m : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin m) (ZMod 2) V)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Q.arfInvariantZMod2 h =
      CliffordAlgebra.arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) := by
  rw [arfInvariantZMod2_def, arfInvariant_eq_mk h b hb, zmod2EquivArfQuotient_symm_mk']

/-- In any symplectic polar basis `b`, `Q.arfInvariantZMod2 h` equals
`∑ i, Q (b (.inl i)) * Q (b (.inr i))`. -/
theorem arfInvariantZMod2_eq_sum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (h : Q.HasSymplecticPolarBasis) {m : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin m) (ZMod 2) V)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Q.arfInvariantZMod2 h = ∑ i : Fin m, Q (b (.inl i)) * Q (b (.inr i)) := by
  rw [arfInvariantZMod2_eq_arfScalar h b hb, CliffordAlgebra.arfScalar_eq_sum_charTwo]

/-- Isometry invariance of `arfInvariantZMod2`. -/
theorem arfInvariantZMod2_eq_of_isometryEquiv {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {Q : QuadraticForm (ZMod 2) V} {Q' : QuadraticForm (ZMod 2) W}
    (h : Q.HasSymplecticPolarBasis) (h' : Q'.HasSymplecticPolarBasis)
    (φ : Q.IsometryEquiv Q') : Q.arfInvariantZMod2 h = Q'.arfInvariantZMod2 h' := by
  rw [arfInvariantZMod2_def, arfInvariantZMod2_def, arfInvariant_eq_of_isometryEquiv h h' φ]

/-- Additivity of `arfInvariantZMod2` under orthogonal direct sums `Q₁.prod Q₂`. -/
theorem arfInvariantZMod2_prod {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    {Q₁ : QuadraticForm (ZMod 2) V} {Q₂ : QuadraticForm (ZMod 2) W}
    (h₁ : Q₁.HasSymplecticPolarBasis) (h₂ : Q₂.HasSymplecticPolarBasis) :
    QuadraticForm.arfInvariantZMod2 (Q₁.prod Q₂) (h₁.prod h₂) =
      Q₁.arfInvariantZMod2 h₁ + Q₂.arfInvariantZMod2 h₂ := by
  rw [arfInvariantZMod2_def, arfInvariantZMod2_def, arfInvariantZMod2_def, arfInvariant_prod,
    map_add]

end ArfInvariantZMod2

section ArfBrownGaussSum

private lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

private lemma neg_one_pow_val_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℤ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_val_add, ih]

private lemma sum_plane_neg_one_pow (c d : ZMod 2) :
    (∑ p : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (p.1 * p.2 + p.1 ^ 2 * c + p.2 ^ 2 * d).val) =
      (-1 : ℤ) ^ (c * d).val * 2 := by
  fin_cases c <;> fin_cases d <;> decide

private def sumFunEquivProdFun (m : ℕ) :
    (Fin m ⊕ Fin m → ZMod 2) ≃ (Fin m → ZMod 2 × ZMod 2) where
  toFun f i := (f (.inl i), f (.inr i))
  invFun g := Sum.elim (fun i ↦ (g i).1) (fun i ↦ (g i).2)
  left_inv f := by ext s; cases s <;> rfl
  right_inv g := by ext i <;> rfl

private lemma sum_neg_one_pow_symplectic_basis {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {Q : QuadraticForm (ZMod 2) V} {m : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin m) (ZMod 2) V)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    (∑ x : V, (-1 : ℤ) ^ (Q x).val) =
      (-1 : ℤ) ^ (∑ i : Fin m, Q (b (.inl i)) * Q (b (.inr i))).val * (2 : ℤ) ^ m := by
  let e : V ≃ (Fin m → ZMod 2 × ZMod 2) :=
    b.equivFun.toEquiv.trans (sumFunEquivProdFun m)
  have hQ_eq : ∀ x : V, Q x =
      ∑ i : Fin m, ((e x i).1 * (e x i).2 + (e x i).1 ^ 2 * Q (b (.inl i)) +
        (e x i).2 ^ 2 * Q (b (.inr i))) := fun x ↦ by
    rw [hb.eq_sum_charTwo x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change b.repr x (.inl i) * b.repr x (.inr i) +
      (b.repr x (.inl i) ^ 2 * Q (b (.inl i)) + b.repr x (.inr i) ^ 2 * Q (b (.inr i))) =
      b.repr x (.inl i) * b.repr x (.inr i) + b.repr x (.inl i) ^ 2 * Q (b (.inl i)) +
        b.repr x (.inr i) ^ 2 * Q (b (.inr i))
    ring
  let Φ : (Fin m → ZMod 2 × ZMod 2) → ℤ := fun g ↦
    ∏ i : Fin m, (-1 : ℤ) ^ ((g i).1 * (g i).2 + (g i).1 ^ 2 * Q (b (.inl i)) +
      (g i).2 ^ 2 * Q (b (.inr i))).val
  calc
    (∑ x : V, (-1 : ℤ) ^ (Q x).val)
        = ∑ x : V, Φ (e x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [Φ]
          rw [hQ_eq x, neg_one_pow_val_sum]
    _ = ∑ g : Fin m → ZMod 2 × ZMod 2, Φ g :=
          Fintype.sum_equiv e (fun x ↦ Φ (e x)) Φ (fun _ ↦ rfl)
    _ = ∏ i : Fin m, ∑ p : ZMod 2 × ZMod 2,
          (-1 : ℤ) ^ (p.1 * p.2 + p.1 ^ 2 * Q (b (.inl i)) +
            p.2 ^ 2 * Q (b (.inr i))).val :=
          (Fintype.prod_sum fun i (p : ZMod 2 × ZMod 2) ↦
            (-1 : ℤ) ^ (p.1 * p.2 + p.1 ^ 2 * Q (b (.inl i)) +
              p.2 ^ 2 * Q (b (.inr i))).val).symm
    _ = ∏ i : Fin m, ((-1 : ℤ) ^ (Q (b (.inl i)) * Q (b (.inr i))).val * 2) := by
          refine Finset.prod_congr rfl fun i _ ↦ sum_plane_neg_one_pow _ _
    _ = (∏ i : Fin m, (-1 : ℤ) ^ (Q (b (.inl i)) * Q (b (.inr i))).val) *
          (∏ _i : Fin m, (2 : ℤ)) := Finset.prod_mul_distrib
    _ = (-1 : ℤ) ^ (∑ i : Fin m, Q (b (.inl i)) * Q (b (.inr i))).val * (2 : ℤ) ^ m := by
          rw [← neg_one_pow_val_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The Arf--Brown Gauss-sum formula over `ℤ`: for a quadratic form `Q` over `ZMod 2` admitting a
symplectic polar basis `h`, the character sum `∑ x, (-1) ^ (Q x).val` equals
`(-1) ^ (Q.arfInvariantZMod2 h).val * 2 ^ (Module.finrank (ZMod 2) V / 2)`. -/
theorem sum_neg_one_pow_eq_arfInvariantZMod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {Q : QuadraticForm (ZMod 2) V} (h : Q.HasSymplecticPolarBasis) :
    (∑ x : V, (-1 : ℤ) ^ (Q x).val) =
      (-1 : ℤ) ^ (Q.arfInvariantZMod2 h).val * (2 : ℤ) ^ (Module.finrank (ZMod 2) V / 2) := by
  have h' := h
  obtain ⟨m, b, hb⟩ := h'
  have hdim : Module.finrank (ZMod 2) V / 2 = m := by
    rw [finrank_eq_two_mul_of_isSymplecticPolarFrame b]
    omega
  rw [hdim, arfInvariantZMod2_eq_sum h b hb]
  exact sum_neg_one_pow_symplectic_basis b hb

/-- The Arf--Brown Gauss-sum formula over `ℂ`. -/
theorem sum_complex_neg_one_pow_eq_arfInvariantZMod2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] {Q : QuadraticForm (ZMod 2) V}
    (h : Q.HasSymplecticPolarBasis) :
    (∑ x : V, (-1 : ℂ) ^ (Q x).val) =
      (-1 : ℂ) ^ (Q.arfInvariantZMod2 h).val * (2 : ℂ) ^ (Module.finrank (ZMod 2) V / 2) := by
  have hz := congrArg (Int.cast (R := ℂ)) (sum_neg_one_pow_eq_arfInvariantZMod2 h)
  simpa using hz

end ArfBrownGaussSum

section TotallySingularLagrangian

private lemma sum_neg_one_pow_addHom_eq_zero {L : Type*} [AddCommGroup L] [Fintype L]
    (φ : L →+ ZMod 2) (hφ : φ ≠ 0) :
    (∑ l : L, (-1 : ℤ) ^ (φ l).val) = 0 := by
  have hex : ∃ l₀ : L, φ l₀ = 1 := by
    by_contra hall
    push Not at hall
    apply hφ
    ext l
    have hne := hall l
    have hval : φ l = 0 ∨ φ l = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (φ l)
    rcases hval with h0 | h1
    · exact h0
    · exact absurd h1 hne
  obtain ⟨l₀, hl₀⟩ := hex
  have hshift : (∑ l : L, (-1 : ℤ) ^ (φ l).val) = -(∑ l : L, (-1 : ℤ) ^ (φ l).val) := by
    calc
      (∑ l : L, (-1 : ℤ) ^ (φ l).val)
          = ∑ l : L, (-1 : ℤ) ^ (φ (l₀ + l)).val :=
            (Fintype.sum_equiv (Equiv.addLeft l₀) _ _ (fun _ ↦ rfl)).symm
      _ = ∑ l : L, -((-1 : ℤ) ^ (φ l).val) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [map_add, hl₀, neg_one_pow_val_add]
            change (-1 : ℤ) ^ (1 : ℕ) * (-1 : ℤ) ^ (φ l).val = -((-1 : ℤ) ^ (φ l).val)
            ring
      _ = -(∑ l : L, (-1 : ℤ) ^ (φ l).val) := by rw [Finset.sum_neg_distrib]
  omega

private lemma polarBilin_ker_eq_self_of_totallySingularLagrangian {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {L : Submodule (ZMod 2) V}
    (hL_sing : ∀ x ∈ L, Q x = 0)
    (hL_dim : 2 * Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) V) :
    LinearMap.ker (L.subtype.dualMap.comp Q.polarBilin) = L := by
  let Ψ : V →ₗ[ZMod 2] Module.Dual (ZMod 2) L := L.subtype.dualMap.comp Q.polarBilin
  have hle : L ≤ LinearMap.ker Ψ := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    ext ⟨y, hy⟩
    change Q.polarBilin x y = 0
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      hL_sing (x + y) (L.add_mem hx hy), hL_sing x hx, hL_sing y hy]
    simp
  have hQ_inj : Function.Injective Q.polarBilin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hQ.1 v fun w ↦ by simpa using LinearMap.congr_fun hv w
  have hQ_surj : Function.Surjective Q.polarBilin := by
    have hfin : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (Module.Dual (ZMod 2) V) :=
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := V)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hQ_inj
  have hdual_surj : Function.Surjective L.subtype.dualMap :=
    LinearMap.dualMap_surjective_iff.mpr (Submodule.injective_subtype L)
  have hΨ_surj : Function.Surjective Ψ := hdual_surj.comp hQ_surj
  have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hΨ_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, ← hL_dim] at hrn
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Ψ) = Module.finrank (ZMod 2) L := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hker_dim.symm).symm

/-- If a nondegenerate quadratic form `Q` over `ZMod 2` admits a totally singular Lagrangian
subspace `L`, then its integer Gauss sum equals `2 ^ (Module.finrank (ZMod 2) V / 2)`. -/
theorem sum_neg_one_pow_eq_two_pow_of_totallySingularLagrangian {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {L : Submodule (ZMod 2) V}
    (hL_sing : ∀ x ∈ L, Q x = 0)
    (hL_dim : 2 * Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) V) :
    (∑ x : V, (-1 : ℤ) ^ (Q x).val) = (2 : ℤ) ^ (Module.finrank (ZMod 2) V / 2) := by
  classical
  have : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
  let e : L × W ≃ V := (Submodule.prodEquivOfIsCompl L W hLW).toEquiv
  have hker := polarBilin_ker_eq_self_of_totallySingularLagrangian hQ hL_sing hL_dim
  have hsum : (∑ x : V, (-1 : ℤ) ^ (Q x).val) =
      ∑ w : W, (-1 : ℤ) ^ (Q w.1).val * ∑ l : L, (-1 : ℤ) ^ (Q.polarBilin w.1 l.1).val := by
    calc
      (∑ x : V, (-1 : ℤ) ^ (Q x).val)
          = ∑ p : L × W, (-1 : ℤ) ^ (Q (p.1.1 + p.2.1)).val :=
            (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
      _ = ∑ w : W, ∑ l : L, (-1 : ℤ) ^ (Q (l.1 + w.1)).val := by
            rw [Fintype.sum_prod_type_right]
      _ = ∑ w : W, ∑ l : L, (-1 : ℤ) ^ (Q w.1).val * (-1 : ℤ) ^ (Q.polarBilin w.1 l.1).val := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            have hQlw : Q (l.1 + w.1) = Q w.1 + Q.polarBilin w.1 l.1 := by
              rw [QuadraticMap.map_add ⇑Q, hL_sing l.1 l.2, zero_add,
                QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
            rw [hQlw, neg_one_pow_val_add]
      _ = ∑ w : W, (-1 : ℤ) ^ (Q w.1).val * ∑ l : L, (-1 : ℤ) ^ (Q.polarBilin w.1 l.1).val := by
            refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum, Finset.sum_eq_single (0 : W)]
  · have hcard : (Fintype.card L : ℤ) = (2 : ℤ) ^ Module.finrank (ZMod 2) L := by
      have hnat : Fintype.card L = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) L :=
        Module.card_eq_pow_finrank (K := ZMod 2) (V := L)
      rw [ZMod.card] at hnat
      exact_mod_cast hnat
    have hdiv : Module.finrank (ZMod 2) V / 2 = Module.finrank (ZMod 2) L := by omega
    simp [hcard, hdiv]
  · intro w _ hw
    let φ : L →+ ZMod 2 := (L.subtype.dualMap (Q.polarBilin w.1)).toAddMonoidHom
    have hφ : φ ≠ 0 := by
      intro hzero
      have hmem : w.1 ∈ LinearMap.ker (L.subtype.dualMap.comp Q.polarBilin) := by
        rw [LinearMap.mem_ker]
        ext l
        exact DFunLike.congr_fun hzero l
      rw [hker] at hmem
      have hw0 : w.1 = 0 := by
        have hinf : w.1 ∈ L ⊓ W := ⟨hmem, w.2⟩
        rw [hLW.inf_eq_bot, Submodule.mem_bot] at hinf
        exact hinf
      exact hw (Subtype.ext hw0)
    have hzero := sum_neg_one_pow_addHom_eq_zero φ hφ
    change (-1 : ℤ) ^ (Q w.1).val * (∑ l : L, (-1 : ℤ) ^ (φ l).val) = 0
    rw [hzero, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ (0 : W)) h0

/-- If a nondegenerate quadratic form `Q` over `ZMod 2` on a finite-dimensional vector space admits
a totally singular Lagrangian subspace `L`, then its `ZMod 2`-valued Arf invariant is `0`. -/
theorem arfInvariantZMod2_eq_zero_of_exists_totallySingularLagrangian {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) (h : Q.HasSymplecticPolarBasis)
    {L : Submodule (ZMod 2) V} (hL_sing : ∀ x ∈ L, Q x = 0)
    (hL_dim : 2 * Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) V) :
    Q.arfInvariantZMod2 h = 0 := by
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let : Fintype V := Fintype.ofFinite V
  have h1 := sum_neg_one_pow_eq_arfInvariantZMod2 h
  have h2 := sum_neg_one_pow_eq_two_pow_of_totallySingularLagrangian hQ hL_sing hL_dim
  have heq : (-1 : ℤ) ^ (Q.arfInvariantZMod2 h).val *
      (2 : ℤ) ^ (Module.finrank (ZMod 2) V / 2) =
      1 * (2 : ℤ) ^ (Module.finrank (ZMod 2) V / 2) := by
    rw [one_mul, ← h1, h2]
  have hpow : (-1 : ℤ) ^ (Q.arfInvariantZMod2 h).val = 1 :=
    mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) heq
  generalize Q.arfInvariantZMod2 h = c at hpow ⊢
  fin_cases c
  · rfl
  · exact absurd hpow (by decide)

end TotallySingularLagrangian

section ConcreteWitnesses

/-- The hyperbolic form `zmod2HyperbolicForm` on `Fin 2 → ZMod 2` has `ZMod 2`-valued Arf
invariant `0`. -/
@[simp]
theorem arfInvariantZMod2_zmod2HyperbolicForm :
    zmod2HyperbolicForm.arfInvariantZMod2 hasSymplecticPolarBasis_zmod2HyperbolicForm = 0 := by
  rw [arfInvariantZMod2_def, arfInvariant_zmod2HyperbolicForm, map_zero]

/-- The anisotropic norm form `zmod2AnisotropicForm` on `Fin 2 → ZMod 2` has `ZMod 2`-valued Arf
invariant `1`. -/
@[simp]
theorem arfInvariantZMod2_zmod2AnisotropicForm :
    zmod2AnisotropicForm.arfInvariantZMod2 hasSymplecticPolarBasis_zmod2AnisotropicForm = 1 := by
  rw [arfInvariantZMod2_eq_arfScalar _ zmod2Fin2Basis isSymplecticPolarFrame_zmod2AnisotropicForm,
    CliffordAlgebra.arfScalar_one, zmod2Fin2Basis_inl_zero, zmod2Fin2Basis_inr_zero]
  decide

/-- The anisotropic quadratic form `zmod2AnisotropicForm` on `Fin 2 → ZMod 2` admits no totally
singular subspace of dimension `1`. -/
theorem not_exists_totallySingularLagrangian_zmod2AnisotropicForm :
    ¬ ∃ L : Submodule (ZMod 2) (Fin 2 → ZMod 2),
      (∀ x ∈ L, zmod2AnisotropicForm x = 0) ∧
      2 * Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) (Fin 2 → ZMod 2) := by
  rintro ⟨L, hL_sing, hL_dim⟩
  have hsep : ∀ v : Fin 2 → ZMod 2,
      (∀ w : Fin 2 → ZMod 2, zmod2HyperbolicForm.polarBilin v w = 0) → v = 0 := by
    intro v hv
    have h0 := hv ![0, 1]
    have h1 := hv ![1, 0]
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      zmod2HyperbolicForm_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero, mul_zero, mul_one, sub_zero] at h0 h1
    ext i
    fin_cases i
    · change v 0 = 0
      rw [← h0]
      ring
    · change v 1 = 0
      rw [← h1]
      ring
  have hnd : zmod2AnisotropicForm.polarBilin.Nondegenerate := by
    rw [polarBilin_zmod2AnisotropicForm_eq]
    refine ⟨hsep, fun w hw ↦ hsep w fun v ↦ ?_⟩
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply]
    exact hw v
  have hzero := arfInvariantZMod2_eq_zero_of_exists_totallySingularLagrangian hnd
    hasSymplecticPolarBasis_zmod2AnisotropicForm hL_sing hL_dim
  rw [arfInvariantZMod2_zmod2AnisotropicForm] at hzero
  exact one_ne_zero hzero

end ConcreteWitnesses

end QuadraticForm
