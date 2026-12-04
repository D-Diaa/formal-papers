module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ribet's Lattice Refinement and Unramified Congruence Cocycles

Purely algebraic formalization of Ribet's lattice refinement theorem (Ribet 1976, Proposition 2.1,
and Wiles 1990, Proposition 1.2) on $2 \times 2$ general linear group representations over the
fraction field of a discrete valuation ring:

1. **Involution eigenbases and generic irreducibility**: `mat2`, `trace_fin2`, `mul_apply_fin2`,
   `mulVec_apply_fin2`, `diag_mul_fin2`, `mul_diag_fin2`, `det_isUnit_gl2`, `IsIrreducibleGL2`,
   `conjGL2Rep`, `exists_conj_diag_of_involution`, and
   `isIrreducibleGL2_iff_offDiag_of_diag_involution`.
2. **Ribet lattices, upper-triangular cocycles, and unramified cyclic quotients**:
   `resChar`, `coe_resChar`, `charKer`, `mem_charKer_iff`, `RibetLattice`,
   `RibetLattice.submodule`, `RibetLattice.submodule_stable`,
   `RibetLattice.submoduleLinearEquiv`, `RibetLattice.map_mod_eq_upperTriangular`,
   `RibetLattice.kappa_mul`, `RibetLattice.normCocycle_mul`,
   `RibetLattice.not_exists_coboundary`,
   `RibetLattice.not_exists_conj_diagonal`, `RibetLattice.kappa_commutator_c`,
   `RibetLattice.exists_isUnit_restrictedHom`,
   `RibetLattice.inertia_le_ker_restrictedHom`,
   `RibetLattice.restrictedHom_eq_one_of_coprime_order`,
   `RibetLattice.surjective_restrictedHom_of_zmod`, `diag_entries_congr_of_trace_congr`, and
   `exists_ribetLattice`.
-/

@[expose] public section

namespace Iwasawa.CuspidalCongruenceLattice

section RibetRefinement

/-- Explicit $2 \times 2$ matrix with first row `(a, b)` and second row `(c, d)`. -/
def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of ![![a, b], ![c, d]]

@[scoped simp]
theorem mat2_zero_zero {α : Type*} (a b c d : α) : mat2 a b c d 0 0 = a := rfl

@[scoped simp]
theorem mat2_zero_one {α : Type*} (a b c d : α) : mat2 a b c d 0 1 = b := rfl

@[scoped simp]
theorem mat2_one_zero {α : Type*} (a b c d : α) : mat2 a b c d 1 0 = c := rfl

@[scoped simp]
theorem mat2_one_one {α : Type*} (a b c d : α) : mat2 a b c d 1 1 = d := rfl

/-- Coordinatewise equality principle for $2 \times 2$ matrices. -/
theorem mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Trace expansion for $2 \times 2$ matrices. -/
theorem trace_fin2 {R : Type*} [AddCommMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace A = A 0 0 + A 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Entrywise product expansion for $2 \times 2$ matrices. -/
theorem mul_apply_fin2 {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix-vector product expansion on `Fin 2`. -/
theorem mulVec_apply_fin2 {R : Type*} [Semiring R] (A : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → R) (i : Fin 2) : A.mulVec v i = A i 0 * v 0 + A i 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Left multiplication of a $2 \times 2$ matrix by `Matrix.diagonal ![u, v]`. -/
theorem diag_mul_fin2 {R : Type*} [Semiring R] (u v : R) (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.diagonal ![u, v] * A = mat2 (u * A 0 0) (u * A 0 1) (v * A 1 0) (v * A 1 1) := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- Right multiplication of a $2 \times 2$ matrix by `Matrix.diagonal ![u, v]`. -/
theorem mul_diag_fin2 {R : Type*} [Semiring R] (A : Matrix (Fin 2) (Fin 2) R) (u v : R) :
    A * Matrix.diagonal ![u, v] = mat2 (A 0 0 * u) (A 0 1 * v) (A 1 0 * u) (A 1 1 * v) := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- Every element of `GL₂(R)` has unit determinant in `R`. -/
theorem det_isUnit_gl2 {R : Type*} [CommRing R] (U : Matrix.GeneralLinearGroup (Fin 2) R) :
    IsUnit U.1.det := by
  refine isUnit_iff_exists_inv.mpr ⟨U⁻¹.1.det, ?_⟩
  rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]

/-- A $2$-dimensional representation `ρ : G →* GL₂(K)` is irreducible over `K` if every
`G`-invariant `K`-subspace of `Fin 2 → K` is `⊥` or `⊤`. -/
def IsIrreducibleGL2 {K G : Type*} [Field K] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) : Prop :=
  ∀ W : Submodule K (Fin 2 → K),
    (∀ g : G, ∀ w ∈ W, (ρ g).1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Conjugating a representation `ρ` by `P : GL₂(R)` via `g ↦ P⁻¹ * ρ g * P`. -/
def conjGL2Rep {R G : Type*} [CommRing R] [Group G]
    (P : Matrix.GeneralLinearGroup (Fin 2) R)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    G →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun g := P⁻¹ * ρ g * P
  map_one' := by simp
  map_mul' g h := by simp [mul_assoc]

/-- Any non-scalar involution `ρ(c)` over a field `K` of characteristic `≠ 2` can be conjugated in
`GL₂(K)` to `diag(1, -1)` while preserving `IsIrreducibleGL2` and traces. -/
theorem exists_conj_diag_of_involution {K G : Type*} [Field K] [Group G] (h2 : (2 : K) ≠ 0)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) {c : G}
    (hc_sq : (ρ c).1 * (ρ c).1 = 1) (hc_ne_one : (ρ c).1 ≠ 1) (hc_ne_neg : (ρ c).1 ≠ -1) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) K,
      (conjGL2Rep P ρ c).1 = Matrix.diagonal ![1, -1] ∧
      (IsIrreducibleGL2 (conjGL2Rep P ρ) ↔ IsIrreducibleGL2 ρ) ∧
      (∀ g : G, Matrix.trace (conjGL2Rep P ρ g).1 = Matrix.trace (ρ g).1) := by
  let A : Matrix (Fin 2) (Fin 2) K := (ρ c).1
  have h_ex_pos : ∃ j : Fin 2, (A + 1).mulVec (Pi.single j 1) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hc_ne_neg
    apply eq_neg_iff_add_eq_zero.mpr
    ext i j
    have hj := congrFun (h_all j) i
    simpa [Matrix.mulVec_single_one] using hj
  have h_ex_neg : ∃ j : Fin 2, (A - 1).mulVec (Pi.single j 1) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hc_ne_one
    apply sub_eq_zero.mp
    ext i j
    have hj := congrFun (h_all j) i
    simpa [Matrix.mulVec_single_one] using hj
  obtain ⟨j₁, hv_pos⟩ := h_ex_pos
  obtain ⟨j₂, hv_neg⟩ := h_ex_neg
  let v₁ : Fin 2 → K := (A + 1).mulVec (Pi.single j₁ 1)
  let v₂ : Fin 2 → K := (A - 1).mulVec (Pi.single j₂ 1)
  have hA_v₁ : A.mulVec v₁ = v₁ := by
    change A.mulVec ((A + 1).mulVec (Pi.single j₁ 1)) = _
    rw [Matrix.mulVec_mulVec, mul_add, hc_sq, mul_one, add_comm]
  have hA_v₂ : A.mulVec v₂ = -v₂ := by
    change A.mulVec ((A - 1).mulVec (Pi.single j₂ 1)) = _
    rw [Matrix.mulVec_mulVec, mul_sub, hc_sq, mul_one, ← neg_sub, Matrix.neg_mulVec]
  let M : Matrix (Fin 2) (Fin 2) K := mat2 (v₁ 0) (v₂ 0) (v₁ 1) (v₂ 1)
  have hdet_ne : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0
    intro h_det
    have h_prop : ∃ t : K, v₁ = t • v₂ := by
      by_cases hz : v₂ 0 ≠ 0
      · refine ⟨v₁ 0 / v₂ 0, ?_⟩
        ext i
        fin_cases i
        · exact (div_mul_cancel₀ (v₁ 0) hz).symm
        · change v₁ 1 = (v₁ 0 / v₂ 0) * v₂ 1
          apply mul_right_cancel₀ hz
          calc
            v₁ 1 * v₂ 0 = v₁ 0 * v₂ 1 := by linear_combination -h_det
            _ = (v₁ 0 / v₂ 0 * v₂ 0) * v₂ 1 := by rw [div_mul_cancel₀ (v₁ 0) hz]
            _ = (v₁ 0 / v₂ 0 * v₂ 1) * v₂ 0 := by ring
      · push Not at hz
        have hz1 : v₂ 1 ≠ 0 := by
          intro h1
          apply hv_neg
          ext i
          fin_cases i
          · exact hz
          · exact h1
        refine ⟨v₁ 1 / v₂ 1, ?_⟩
        ext i
        fin_cases i
        · change v₁ 0 = (v₁ 1 / v₂ 1) * v₂ 0
          rw [hz, mul_zero]
          have h0 : v₁ 0 * v₂ 1 = 0 := by linear_combination h_det + v₁ 1 * hz
          exact (mul_eq_zero.mp h0).resolve_right hz1
        · exact (div_mul_cancel₀ (v₁ 1) hz1).symm
    obtain ⟨t, ht⟩ := h_prop
    have h_eq : v₁ = -v₁ := by
      calc
        v₁ = A.mulVec v₁ := hA_v₁.symm
        _ = t • A.mulVec v₂ := by rw [ht, Matrix.mulVec_smul]
        _ = t • (-v₂) := by rw [hA_v₂]
        _ = -v₁ := by rw [smul_neg, ← ht]
    have h_two_v₁ : (2 : K) • v₁ = 0 := by
      ext i
      have hi := congrFun h_eq i
      change 2 * v₁ i = 0
      change v₁ i = -v₁ i at hi
      linear_combination hi
    exact hv_pos ((smul_eq_zero.mp h_two_v₁).resolve_left h2)
  let P : Matrix.GeneralLinearGroup (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet_ne
  have hPM : P.1 = M := rfl
  have hAM : A * M = M * Matrix.diagonal ![1, -1] := by
    rw [mul_diag_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · have h0 := congrFun hA_v₁ 0
      rw [mulVec_apply_fin2] at h0
      simpa [M, mul_apply_fin2] using h0
    · have h0 := congrFun hA_v₂ 0
      rw [mulVec_apply_fin2] at h0
      simpa [M, mul_apply_fin2] using h0
    · have h1 := congrFun hA_v₁ 1
      rw [mulVec_apply_fin2] at h1
      simpa [M, mul_apply_fin2] using h1
    · have h1 := congrFun hA_v₂ 1
      rw [mulVec_apply_fin2] at h1
      simpa [M, mul_apply_fin2] using h1
  refine ⟨P, ?_, ?_, fun g ↦ ?_⟩
  · change P⁻¹.1 * A * M = Matrix.diagonal ![1, -1]
    have hPinv : P⁻¹.1 * M = 1 := Units.inv_mul P
    rw [mul_assoc, hAM, ← mul_assoc, hPinv, one_mul]
  · let e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
      { toFun := fun v ↦ P.1.mulVec v
        map_add' := fun u v ↦ Matrix.mulVec_add P.1 u v
        map_smul' := fun s v ↦ Matrix.mulVec_smul P.1 s v
        invFun := fun v ↦ P⁻¹.1.mulVec v
        left_inv := fun v ↦ by
          change P⁻¹.1.mulVec (P.1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          change P.1.mulVec (P⁻¹.1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }
    refine ⟨fun h_irr W hW ↦ ?_, fun h_irr W hW ↦ ?_⟩
    · have h_pre : ∀ g : G, ∀ u ∈ W.comap e.toLinearMap,
          (conjGL2Rep P ρ g).1.mulVec u ∈ W.comap e.toLinearMap := by
        intro g u hu
        rw [Submodule.mem_comap] at hu ⊢
        change P.1.mulVec u ∈ W at hu
        change P.1.mulVec ((P⁻¹.1 * (ρ g).1 * P.1).mulVec u) ∈ W
        rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul,
          ← Matrix.mulVec_mulVec]
        exact hW g (P.1.mulVec u) hu
      rcases h_irr (W.comap e.toLinearMap) h_pre with h_bot | h_top
      · left
        rw [eq_bot_iff]
        intro w hw
        have hm : e.symm w ∈ W.comap e.toLinearMap := by
          rw [Submodule.mem_comap]
          change e (e.symm w) ∈ W
          rw [e.apply_symm_apply]
          exact hw
        rw [h_bot, Submodule.mem_bot] at hm
        simpa using congrArg e hm
      · right
        rw [eq_top_iff]
        intro w _
        have hm : e.symm w ∈ W.comap e.toLinearMap := by
          rw [h_top]
          exact Submodule.mem_top
        rw [Submodule.mem_comap] at hm
        change e (e.symm w) ∈ W at hm
        rwa [e.apply_symm_apply] at hm
    · have h_im : ∀ g : G, ∀ u ∈ W.map e.toLinearMap, (ρ g).1.mulVec u ∈ W.map e.toLinearMap := by
        rintro g _ ⟨w, hw, rfl⟩
        refine ⟨(conjGL2Rep P ρ g).1.mulVec w, hW g w hw, ?_⟩
        change P.1.mulVec ((P⁻¹.1 * (ρ g).1 * P.1).mulVec w) = (ρ g).1.mulVec (P.1.mulVec w)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc,
          Units.mul_inv, one_mul]
      rcases h_irr (W.map e.toLinearMap) h_im with h_bot | h_top
      · left
        rw [eq_bot_iff]
        intro w hw
        have hm : e w ∈ W.map e.toLinearMap := Submodule.mem_map_of_mem hw
        rw [h_bot, Submodule.mem_bot] at hm
        exact e.injective (hm.trans (map_zero e).symm)
      · right
        rw [eq_top_iff]
        intro w _
        have hm : e w ∈ W.map e.toLinearMap := by
          rw [h_top]
          exact Submodule.mem_top
        obtain ⟨w', hw', heq⟩ := hm
        exact e.injective heq ▸ hw'
  · change Matrix.trace (P⁻¹.1 * (ρ g).1 * P.1) = Matrix.trace (ρ g).1
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

/-- When `ρ(c) = diag(1, -1)` and `2 ≠ 0` in `K`, `ρ` is irreducible over `K` iff neither the
upper-right nor the lower-left off-diagonal coordinate vanishes identically on `G`. -/
theorem isIrreducibleGL2_iff_offDiag_of_diag_involution {K G : Type*} [Field K] [Group G]
    (h2 : (2 : K) ≠ 0) {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K} {c : G}
    (hc : (ρ c).1 = Matrix.diagonal ![1, -1]) :
    IsIrreducibleGL2 ρ ↔ (∃ g₀ : G, (ρ g₀).1 0 1 ≠ 0) ∧ (∃ h₀ : G, (ρ h₀).1 1 0 ≠ 0) := by
  let e₀ : Fin 2 → K := ![1, 0]
  let e₁ : Fin 2 → K := ![0, 1]
  refine ⟨fun h_irr ↦ ⟨?_, ?_⟩, fun ⟨⟨g₀, hg₀⟩, ⟨h₀, hh₀⟩⟩ W hW ↦ ?_⟩
  · by_contra h_zero
    push Not at h_zero
    let W₁ : Submodule K (Fin 2 → K) := Submodule.span K {e₁}
    have h_inv : ∀ g : G, ∀ w ∈ W₁, (ρ g).1.mulVec w ∈ W₁ := by
      intro g w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [Matrix.mulVec_smul]
      refine Submodule.smul_mem W₁ a ?_
      have h_vec : (ρ g).1.mulVec e₁ = (ρ g).1 1 1 • e₁ := by
        ext i
        fin_cases i
        · simp [e₁, mulVec_apply_fin2, h_zero g]
        · simp [e₁, mulVec_apply_fin2]
      rw [h_vec]
      exact Submodule.smul_mem W₁ _ (Submodule.subset_span rfl)
    rcases h_irr W₁ h_inv with h_bot | h_top
    · have he₁ : e₁ ∈ W₁ := Submodule.subset_span rfl
      rw [h_bot, Submodule.mem_bot] at he₁
      exact one_ne_zero (congrFun he₁ 1)
    · have he₀ : e₀ ∈ W₁ := by
        rw [h_top]
        exact Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he₀
      have ha0 := congrFun ha 0
      simp [e₀, e₁] at ha0
  · by_contra h_zero
    push Not at h_zero
    let W₀ : Submodule K (Fin 2 → K) := Submodule.span K {e₀}
    have h_inv : ∀ g : G, ∀ w ∈ W₀, (ρ g).1.mulVec w ∈ W₀ := by
      intro g w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [Matrix.mulVec_smul]
      refine Submodule.smul_mem W₀ a ?_
      have h_vec : (ρ g).1.mulVec e₀ = (ρ g).1 0 0 • e₀ := by
        ext i
        fin_cases i
        · simp [e₀, mulVec_apply_fin2]
        · simp [e₀, mulVec_apply_fin2, h_zero g]
      rw [h_vec]
      exact Submodule.smul_mem W₀ _ (Submodule.subset_span rfl)
    rcases h_irr W₀ h_inv with h_bot | h_top
    · have he₀ : e₀ ∈ W₀ := Submodule.subset_span rfl
      rw [h_bot, Submodule.mem_bot] at he₀
      exact one_ne_zero (congrFun he₀ 0)
    · have he₁ : e₁ ∈ W₀ := by
        rw [h_top]
        exact Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he₁
      have ha1 := congrFun ha 1
      simp [e₀, e₁] at ha1
  · by_cases h_bot : W = ⊥
    · exact Or.inl h_bot
    · refine Or.inr ?_
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_bot
      have hcw : (ρ c).1.mulVec w = ![w 0, -w 1] := by
        rw [hc]
        ext i
        fin_cases i
        · simp [mulVec_apply_fin2]
        · simp [mulVec_apply_fin2]
      have h_plus : (2 * w 0) • e₀ ∈ W := by
        have h_eq : w + (ρ c).1.mulVec w = (2 * w 0) • e₀ := by
          rw [hcw]
          ext i
          fin_cases i
          · simp [e₀, two_mul]
          · simp [e₀]
        rw [← h_eq]
        exact W.add_mem hwW (hW c w hwW)
      have h_minus : (2 * w 1) • e₁ ∈ W := by
        have h_eq : w - (ρ c).1.mulVec w = (2 * w 1) • e₁ := by
          rw [hcw]
          ext i
          fin_cases i
          · simp [e₁]
          · simp [e₁, two_mul]
        rw [← h_eq]
        exact W.sub_mem hwW (hW c w hwW)
      have h_span_top : ∀ (he₀ : e₀ ∈ W) (he₁ : e₁ ∈ W), W = ⊤ := by
        intro he₀ he₁
        rw [eq_top_iff]
        intro v _
        have hv : v = v 0 • e₀ + v 1 • e₁ := by
          ext i
          fin_cases i
          · simp [e₀, e₁]
          · simp [e₀, e₁]
        rw [hv]
        exact W.add_mem (W.smul_mem (v 0) he₀) (W.smul_mem (v 1) he₁)
      by_cases hw0_0 : w 0 ≠ 0
      · have he₀_mem : e₀ ∈ W := by
          have h_nz : 2 * w 0 ≠ 0 := mul_ne_zero h2 hw0_0
          have hm := W.smul_mem (2 * w 0)⁻¹ h_plus
          rwa [smul_smul, inv_mul_cancel₀ h_nz, one_smul] at hm
        have h_act : (ρ h₀).1 1 0 • e₁ ∈ W := by
          have h_eq : (ρ h₀).1.mulVec e₀ - (ρ h₀).1 0 0 • e₀ = (ρ h₀).1 1 0 • e₁ := by
            ext i
            fin_cases i
            · simp [e₀, e₁, mulVec_apply_fin2]
            · simp [e₀, e₁, mulVec_apply_fin2]
          rw [← h_eq]
          exact W.sub_mem (hW h₀ e₀ he₀_mem) (W.smul_mem _ he₀_mem)
        have he₁_mem : e₁ ∈ W := by
          have hm := W.smul_mem ((ρ h₀).1 1 0)⁻¹ h_act
          rwa [smul_smul, inv_mul_cancel₀ hh₀, one_smul] at hm
        exact h_span_top he₀_mem he₁_mem
      · push Not at hw0_0
        have hw1_0 : w 1 ≠ 0 := by
          intro hw1
          apply hw0
          ext i
          fin_cases i
          · exact hw0_0
          · exact hw1
        have he₁_mem : e₁ ∈ W := by
          have h_nz : 2 * w 1 ≠ 0 := mul_ne_zero h2 hw1_0
          have hm := W.smul_mem (2 * w 1)⁻¹ h_minus
          rwa [smul_smul, inv_mul_cancel₀ h_nz, one_smul] at hm
        have h_act : (ρ g₀).1 0 1 • e₀ ∈ W := by
          have h_eq : (ρ g₀).1.mulVec e₁ - (ρ g₀).1 1 1 • e₁ = (ρ g₀).1 0 1 • e₀ := by
            ext i
            fin_cases i
            · simp [e₀, e₁, mulVec_apply_fin2]
            · simp [e₀, e₁, mulVec_apply_fin2]
          rw [← h_eq]
          exact W.sub_mem (hW g₀ e₁ he₁_mem) (W.smul_mem _ he₁_mem)
        have he₀_mem : e₀ ∈ W := by
          have hm := W.smul_mem ((ρ g₀).1 0 1)⁻¹ h_act
          rwa [smul_smul, inv_mul_cancel₀ hg₀, one_smul] at hm
        exact h_span_top he₀_mem he₁_mem

/-- Residual unit character `χ̄_r : G →* (R ⧸ (ϖ^r))ˣ` reduced modulo `ϖ^r`. -/
def resChar {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (ϖ : R) (r : ℕ) :
    G →* (R ⧸ Ideal.span {ϖ ^ r})ˣ :=
  (Units.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ r})).toMonoidHom).comp χ

@[scoped simp]
theorem coe_resChar {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (ϖ : R) (r : ℕ)
    (g : G) :
    ((resChar χ ϖ r g : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ r}) (χ g : R) :=
  rfl

/-- Kernel subgroup `H_r = ker χ̄_r ≤ G` on which the Ribet cocycle restricts to a homomorphism. -/
def charKer {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (ϖ : R) (r : ℕ) : Subgroup G :=
  (resChar χ ϖ r).ker

@[scoped simp]
theorem mem_charKer_iff {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (ϖ : R) (r : ℕ)
    (g : G) :
    g ∈ charKer χ ϖ r ↔ resChar χ ϖ r g = 1 :=
  MonoidHom.mem_ker

/-- A Ribet-adapted integral lattice for `ρ : G →* GL₂(K)` along an Eisenstein congruence of depth
`r` modulo `ϖ^r` consists of a rescaling unit `θ ∈ Kˣ` and an integral representation
`intRep : G →* GL₂(R)` conjugate to `ρ` via `diag(θ, 1)` whose reduction modulo `ϖ^r` is
upper-triangular with a unit upper-right witness. -/
structure RibetLattice (R : Type*) {K G : Type*} [CommRing R] [Field K] [Algebra R K] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) (χ : G →* Rˣ) (c : G) (ϖ : R) (r : ℕ) where
  /-- Rescaling unit `θ ∈ Kˣ` defining the adapted lattice basis `((θ, 0), (0, 1))`. -/
  θ : Kˣ
  /-- Integral matrix representation `ρ_R : G →* GL₂(R)` on the rescaled lattice basis. -/
  intRep : G →* Matrix.GeneralLinearGroup (Fin 2) R
  /-- Exact conjugation identity `ι_K(ρ_R(g)) = diag(θ⁻¹, 1) ρ(g) diag(θ, 1)`. -/
  conj_eq : ∀ g : G, (intRep g).1.map (algebraMap R K) =
    Matrix.diagonal ![((θ⁻¹ : Kˣ) : K), 1] * (ρ g).1 * Matrix.diagonal ![(θ : K), 1]
  /-- Involution `c` acts as `diag(1, -1)` on `intRep`. -/
  intRep_c : (intRep c).1 = Matrix.diagonal ![1, -1]
  /-- Congruence `ρ_R(g)_{0,0} ≡ 1 (mod ϖ^r)`. -/
  diag_zero_congr : ∀ g : G, (intRep g).1 0 0 - 1 ∈ Ideal.span {ϖ ^ r}
  /-- Congruence `ρ_R(g)_{1,1} ≡ χ(g) (mod ϖ^r)`. -/
  diag_one_congr : ∀ g : G, (intRep g).1 1 1 - (χ g : R) ∈ Ideal.span {ϖ ^ r}
  /-- Lower-left vanishing `ρ_R(g)_{1,0} ∈ (ϖ^r)` modulo `ϖ^r`. -/
  lower_left_mem : ∀ g : G, (intRep g).1 1 0 ∈ Ideal.span {ϖ ^ r}
  /-- Non-splitting witness: some `g₁ ∈ G` has unit upper-right entry in `R`. -/
  exists_upper_right_unit : ∃ g₁ : G, IsUnit ((intRep g₁).1 0 1)

namespace RibetLattice

variable {R K G : Type*} [CommRing R] [Field K] [Algebra R K] [Group G]
  {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K} {χ : G →* Rˣ} {c : G} {ϖ : R} {r : ℕ}
  (L : RibetLattice R ρ χ c ϖ r)

/-- The concrete `R`-submodule `R • (θ, 0) + R • (0, 1) ≤ (Fin 2 → K)` of a Ribet lattice. -/
def submodule : Submodule R (Fin 2 → K) :=
  Submodule.span R {![(L.θ : K), 0], ![0, 1]}

/-- Upper-right reduction `κ_r(g) ∈ R ⧸ (ϖ^r)` of `intRep g`. -/
def kappa (g : G) : R ⧸ Ideal.span {ϖ ^ r} :=
  Ideal.Quotient.mk (Ideal.span {ϖ ^ r}) ((L.intRep g).1 0 1)

/-- Left-normalized 1-cocycle `κ̃_r(g) = χ̄_r(g)⁻¹ * κ_r(g) ∈ R ⧸ (ϖ^r)`. -/
def normCocycle (g : G) : R ⧸ Ideal.span {ϖ ^ r} :=
  (((resChar χ ϖ r g)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) * L.kappa g

/-- `L.submodule` is `ρ(G)`-invariant inside `Fin 2 → K`. -/
theorem submodule_stable (g : G) {v : Fin 2 → K} (hv : v ∈ L.submodule) :
    (ρ g).1.mulVec v ∈ L.submodule := by
  rw [submodule, Submodule.mem_span_pair] at hv ⊢
  obtain ⟨r₀, r₁, rfl⟩ := hv
  have h_conj := L.conj_eq g
  rw [diag_mul_fin2, mul_diag_fin2] at h_conj
  have h00 : (ρ g).1 0 0 = algebraMap R K ((L.intRep g).1 0 0) := by
    have h := congrArg (fun M ↦ M 0 0) h_conj
    simp only [Matrix.map_apply, mat2_zero_zero] at h
    rw [h, mul_assoc, mul_comm _ (L.θ : K), ← mul_assoc, Units.inv_mul, one_mul]
  have h01 : (ρ g).1 0 1 = (L.θ : K) * algebraMap R K ((L.intRep g).1 0 1) := by
    have h := congrArg (fun M ↦ M 0 1) h_conj
    simp only [Matrix.map_apply, mat2_zero_one, mul_one] at h
    rw [h, ← mul_assoc, Units.mul_inv, one_mul]
  have h10 : (ρ g).1 1 0 * (L.θ : K) = algebraMap R K ((L.intRep g).1 1 0) := by
    have h := congrArg (fun M ↦ M 1 0) h_conj
    simp only [Matrix.map_apply, mat2_one_zero, one_mul] at h
    exact h.symm
  have h11 : (ρ g).1 1 1 = algebraMap R K ((L.intRep g).1 1 1) := by
    have h := congrArg (fun M ↦ M 1 1) h_conj
    simp only [Matrix.map_apply, mat2_one_one, one_mul, mul_one] at h
    exact h.symm
  let e₀ : Fin 2 → K := ![(L.θ : K), 0]
  let e₁ : Fin 2 → K := ![0, 1]
  have h_lin0 : ∀ s₀ s₁ : R,
      (s₀ • e₀ + s₁ • e₁) 0 = algebraMap R K s₀ * (L.θ : K) := by
    intro s₀ s₁
    simp [e₀, e₁, Algebra.smul_def]
  have h_lin1 : ∀ s₀ s₁ : R,
      (s₀ • e₀ + s₁ • e₁) 1 = algebraMap R K s₁ := by
    intro s₀ s₁
    simp [e₀, e₁, Algebra.smul_def]
  refine ⟨r₀ * (L.intRep g).1 0 0 + r₁ * (L.intRep g).1 0 1,
    r₀ * (L.intRep g).1 1 0 + r₁ * (L.intRep g).1 1 1, ?_⟩
  ext i
  fin_cases i
  · change ((r₀ * (L.intRep g).1 0 0 + r₁ * (L.intRep g).1 0 1) • e₀ +
        (r₀ * (L.intRep g).1 1 0 + r₁ * (L.intRep g).1 1 1) • e₁) 0 =
      (ρ g).1.mulVec (r₀ • e₀ + r₁ • e₁) 0
    rw [h_lin0, mulVec_apply_fin2, h_lin0, h_lin1, map_add, map_mul, map_mul, h00, h01]
    ring
  · change ((r₀ * (L.intRep g).1 0 0 + r₁ * (L.intRep g).1 0 1) • e₀ +
        (r₀ * (L.intRep g).1 1 0 + r₁ * (L.intRep g).1 1 1) • e₁) 1 =
      (ρ g).1.mulVec (r₀ • e₀ + r₁ • e₁) 1
    rw [h_lin1, mulVec_apply_fin2, h_lin0, h_lin1, map_add, map_mul, map_mul, ← h10, h11]
    ring

/-- When `algebraMap R K` is injective, `L.submodule` is `R`-linearly isomorphic to `Fin 2 → R`. -/
noncomputable def submoduleLinearEquiv [IsFractionRing R K] :
    (Fin 2 → R) ≃ₗ[R] L.submodule := by
  let f : (Fin 2 → R) →ₗ[R] L.submodule :=
    { toFun := fun x ↦ ⟨x 0 • ![(L.θ : K), 0] + x 1 • ![0, 1],
        Submodule.mem_span_pair.mpr ⟨x 0, x 1, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        rw [Submodule.coe_add]
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun s x ↦ Subtype.ext <| by
        rw [Submodule.coe_smul_of_tower]
        simp [mul_smul] }
  refine LinearEquiv.ofBijective f ⟨fun x y hxy ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have h_val := congrArg Subtype.val hxy
    have h0 : algebraMap R K (x 0) * (L.θ : K) = algebraMap R K (y 0) * (L.θ : K) := by
      simpa [f, Algebra.smul_def] using congrFun h_val 0
    have h1 : algebraMap R K (x 1) = algebraMap R K (y 1) := by
      simpa [f, Algebra.smul_def] using congrFun h_val 1
    ext i
    fin_cases i
    · exact IsFractionRing.injective R K (mul_right_cancel₀ L.θ.ne_zero h0)
    · exact IsFractionRing.injective R K h1
  · obtain ⟨r₀, r₁, rfl⟩ := Submodule.mem_span_pair.mp hv
    refine ⟨![r₀, r₁], Subtype.ext ?_⟩
    simp [f]

/-- Modulo `ϖ^r`, `L.intRep g` reduces to the upper-triangular matrix `mat2 1 (κ g) 0 (χ̄_r g)`. -/
theorem map_mod_eq_upperTriangular (g : G) :
    (L.intRep g).1.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ r})) =
      mat2 1 (L.kappa g) 0 (resChar χ ϖ r g : R ⧸ Ideal.span {ϖ ^ r}) := by
  refine mat2_ext ?_ rfl ?_ ?_
  · simp only [Matrix.map_apply, mat2_zero_zero]
    exact Ideal.Quotient.eq.mpr (by simpa using L.diag_zero_congr g)
  · simp only [Matrix.map_apply, mat2_one_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact L.lower_left_mem g
  · simp only [Matrix.map_apply, mat2_one_one, coe_resChar]
    exact Ideal.Quotient.eq.mpr (by simpa using L.diag_one_congr g)

/-- Right-twisted cocycle law `κ_r(gh) = κ_r(h) + χ̄_r(h) * κ_r(g)`. -/
theorem kappa_mul (g h : G) :
    L.kappa (g * h) = L.kappa h + (resChar χ ϖ r h : R ⧸ Ideal.span {ϖ ^ r}) * L.kappa g := by
  let π := Ideal.Quotient.mk (Ideal.span {ϖ ^ r})
  have h_mul : ((L.intRep (g * h)).1).map π = ((L.intRep g).1).map π * ((L.intRep h).1).map π := by
    rw [map_mul, Units.val_mul]
    exact Matrix.map_mul
  have h01 := congrArg (fun M ↦ M 0 1) h_mul
  rw [L.map_mod_eq_upperTriangular (g * h), L.map_mod_eq_upperTriangular g,
    L.map_mod_eq_upperTriangular h, mul_apply_fin2] at h01
  simp only [mat2_zero_one, mat2_zero_zero, mat2_one_one, one_mul] at h01
  rw [h01, mul_comm]

@[scoped simp]
theorem kappa_one : L.kappa 1 = 0 := by
  change Ideal.Quotient.mk _ ((L.intRep 1).1 0 1) = 0
  rw [map_one]
  simp

@[scoped simp]
theorem kappa_c : L.kappa c = 0 := by
  change Ideal.Quotient.mk _ ((L.intRep c).1 0 1) = 0
  rw [L.intRep_c]
  simp

/-- Standard left 1-cocycle law `κ̃_r(gh) = κ̃_r(g) + χ̄_r(g)⁻¹ * κ̃_r(h)`. -/
theorem normCocycle_mul (g h : G) :
    L.normCocycle (g * h) =
      L.normCocycle g +
        (((resChar χ ϖ r g)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
          L.normCocycle h := by
  simp only [normCocycle, map_mul, mul_inv_rev, Units.val_mul, L.kappa_mul]
  have h_inv :
      (((resChar χ ϖ r h)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
        (resChar χ ϖ r h : R ⧸ Ideal.span {ϖ ^ r}) = 1 :=
    Units.inv_mul (resChar χ ϖ r h)
  calc
    (((resChar χ ϖ r h)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
        (((resChar χ ϖ r g)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
        (L.kappa h + (resChar χ ϖ r h : R ⧸ Ideal.span {ϖ ^ r}) * L.kappa g) =
      (((resChar χ ϖ r g)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
          ((((resChar χ ϖ r h)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
            L.kappa h) +
        ((((resChar χ ϖ r h)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
          (resChar χ ϖ r h : R ⧸ Ideal.span {ϖ ^ r})) *
          ((((resChar χ ϖ r g)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
            L.kappa g) := by ring
    _ = _ := by
      rw [h_inv, one_mul, add_comm]

/-- Restriction of `κ_r` to `charKer χ ϖ r = ker χ̄_r` as a group homomorphism into
`Multiplicative (R ⧸ (ϖ^r))`. -/
def restrictedHom : charKer χ ϖ r →* Multiplicative (R ⧸ Ideal.span {ϖ ^ r}) where
  toFun h := Multiplicative.ofAdd (L.kappa h.1)
  map_one' := by simp [ofAdd_zero]
  map_mul' h₁ h₂ := by
    change Multiplicative.ofAdd (L.kappa (h₁.1 * h₂.1)) =
      Multiplicative.ofAdd (L.kappa h₁.1) * Multiplicative.ofAdd (L.kappa h₂.1)
    rw [← ofAdd_add, L.kappa_mul]
    have hh₂ : resChar χ ϖ r h₂.1 = 1 := h₂.2
    rw [hh₂, Units.val_one, one_mul, add_comm]

@[scoped simp]
theorem toAdd_restrictedHom (h : charKer χ ϖ r) :
    Multiplicative.toAdd (L.restrictedHom h) = L.kappa h.1 :=
  rfl

private lemma nontrivial_quotient_pow_of_irreducible (hϖ : Irreducible ϖ)
    (hr : 1 ≤ r) : Nontrivial (R ⧸ Ideal.span {ϖ ^ r}) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro h_top
  have h_unit : IsUnit (ϖ ^ r) := Ideal.span_singleton_eq_top.mp h_top
  have h_pow : ϖ * ϖ ^ (r - 1) = ϖ ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [← h_pow] at h_unit
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left h_unit)

/-- Cohomological non-splitting: `κ_r` is not of the coboundary form `u * (χ̄_r(g) - 1)`. -/
theorem not_exists_coboundary (hϖ : Irreducible ϖ) (hr : 1 ≤ r)
    (h2 : IsUnit (2 : R)) (hc_odd : (χ c : R) = -1) :
    ¬ ∃ u : R ⧸ Ideal.span {ϖ ^ r},
        ∀ g : G, L.kappa g = u * ((resChar χ ϖ r g : R ⧸ Ideal.span {ϖ ^ r}) - 1) := by
  have h_nt : Nontrivial (R ⧸ Ideal.span {ϖ ^ r}) := nontrivial_quotient_pow_of_irreducible hϖ hr
  let π := Ideal.Quotient.mk (Ideal.span {ϖ ^ r})
  rintro ⟨u, hu⟩
  have hc_eq := hu c
  rw [L.kappa_c, coe_resChar, hc_odd, map_neg, map_one] at hc_eq
  have h_neg_two : (-1 - 1 : R ⧸ Ideal.span {ϖ ^ r}) = -π 2 := by
    rw [map_ofNat]
    ring
  rw [h_neg_two, mul_neg] at hc_eq
  have h2_unit : IsUnit (π 2) := h2.map π
  have hu0 : u = 0 := by
    have h_prod : u * π 2 = 0 := neg_eq_zero.mp hc_eq.symm
    exact (h2_unit.mul_left_eq_zero).mp h_prod
  obtain ⟨g₁, hg₁_unit⟩ := L.exists_upper_right_unit
  have hg₁_eq := hu g₁
  rw [hu0, zero_mul] at hg₁_eq
  have hκ_unit : IsUnit (L.kappa g₁) := hg₁_unit.map π
  rw [hg₁_eq] at hκ_unit
  exact not_isUnit_zero hκ_unit

/-- Matrix non-splitting: the mod-`ϖ^r` reduction of `L.intRep` is not `GL₂(R ⧸ (ϖ^r))`-conjugate
to the diagonal representation `diag(1, χ̄_r)`. -/
theorem not_exists_conj_diagonal (hϖ : Irreducible ϖ) (hr : 1 ≤ r)
    (h2 : IsUnit (2 : R)) (hc_odd : (χ c : R) = -1) :
    ¬ ∃ U : Matrix.GeneralLinearGroup (Fin 2) (R ⧸ Ideal.span {ϖ ^ r}),
        ∀ g : G, (L.intRep g).1.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ r})) * U.1 =
          U.1 * Matrix.diagonal ![1, (resChar χ ϖ r g : R ⧸ Ideal.span {ϖ ^ r})] := by
  have h_nt : Nontrivial (R ⧸ Ideal.span {ϖ ^ r}) := nontrivial_quotient_pow_of_irreducible hϖ hr
  let π := Ideal.Quotient.mk (Ideal.span {ϖ ^ r})
  have h2_unit : IsUnit (π 2) := h2.map π
  rintro ⟨U, hU⟩
  have hc_mat := hU c
  have h_map_diag : (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) R).map π =
      Matrix.diagonal ![1, -1] := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  rw [L.intRep_c, h_map_diag, coe_resChar, hc_odd, map_neg, map_one,
    diag_mul_fin2, mul_diag_fin2] at hc_mat
  have hc01 := congrArg (fun M ↦ M 0 1) hc_mat
  have hc10 := congrArg (fun M ↦ M 1 0) hc_mat
  simp only [mat2_zero_one, mat2_one_zero] at hc01 hc10
  have hU01 : U.1 0 1 = 0 := by
    have h_two : U.1 0 1 * π 2 = 0 := by
      rw [map_ofNat]
      linear_combination hc01
    exact (h2_unit.mul_left_eq_zero).mp h_two
  have hU10 : U.1 1 0 = 0 := by
    have h_two : U.1 1 0 * π 2 = 0 := by
      rw [map_ofNat]
      linear_combination -hc10
    exact (h2_unit.mul_left_eq_zero).mp h_two
  have hdet_unit : IsUnit U.1.det := det_isUnit_gl2 U
  rw [Matrix.det_fin_two, hU01, hU10, zero_mul, sub_zero] at hdet_unit
  have hU11_unit : IsUnit (U.1 1 1) := isUnit_of_mul_isUnit_right hdet_unit
  obtain ⟨g₁, hg₁_unit⟩ := L.exists_upper_right_unit
  have hg₁_mat := hU g₁
  rw [L.map_mod_eq_upperTriangular g₁, mul_diag_fin2] at hg₁_mat
  have hg₁01 := congrArg (fun M ↦ M 0 1) hg₁_mat
  rw [mul_apply_fin2, mat2_zero_one, mat2_zero_zero, mat2_zero_one, one_mul, hU01, zero_add,
    zero_mul] at hg₁01
  have hκ0 : L.kappa g₁ = 0 := (hU11_unit.mul_left_eq_zero).mp hg₁01
  have hκ_unit : IsUnit (L.kappa g₁) := hg₁_unit.map π
  rw [hκ0] at hκ_unit
  exact not_isUnit_zero hκ_unit

/-- Explicit commutator cocycle formula: for any `g ∈ G`, the commutator `c * g * c⁻¹ * g⁻¹` lies
in `charKer χ ϖ r` and its `kappa` class equals `-2 * χ̄_r(g)⁻¹ * κ_r(g)` in `R ⧸ (ϖ^r)`. -/
theorem kappa_commutator_c (hc_odd : (χ c : R) = -1) (g : G) :
    c * g * c⁻¹ * g⁻¹ ∈ charKer χ ϖ r ∧
      L.kappa (c * g * c⁻¹ * g⁻¹) =
        -Ideal.Quotient.mk (Ideal.span {ϖ ^ r}) 2 *
          (((resChar χ ϖ r g)⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : R ⧸ Ideal.span {ϖ ^ r}) *
          L.kappa g := by
  have hh_ker : c * g * c⁻¹ * g⁻¹ ∈ charKer χ ϖ r := by
    rw [charKer, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (resChar χ ϖ r c) (resChar χ ϖ r g),
      mul_assoc (resChar χ ϖ r g) (resChar χ ϖ r c) (resChar χ ϖ r c)⁻¹,
      mul_inv_cancel, mul_one, mul_inv_cancel]
  have h_cinv : L.kappa c⁻¹ = 0 ∧ (resChar χ ϖ r c⁻¹ : R ⧸ Ideal.span {ϖ ^ r}) = -1 := by
    have hc_val : (resChar χ ϖ r c : R ⧸ Ideal.span {ϖ ^ r}) = -1 := by
      rw [coe_resChar, hc_odd, map_neg, map_one]
    have hc_inv_val : (resChar χ ϖ r c⁻¹ : R ⧸ Ideal.span {ϖ ^ r}) = -1 := by
      have h_mul_one : (resChar χ ϖ r c : R ⧸ Ideal.span {ϖ ^ r}) *
          (resChar χ ϖ r c⁻¹ : R ⧸ Ideal.span {ϖ ^ r}) = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [hc_val] at h_mul_one
      linear_combination -h_mul_one
    refine ⟨?_, hc_inv_val⟩
    have h_one := L.kappa_mul c c⁻¹
    rw [mul_inv_cancel, L.kappa_one, L.kappa_c, mul_zero, add_zero] at h_one
    exact h_one.symm
  let u := resChar χ ϖ r g
  have h_ginv : L.kappa g⁻¹ = -((u⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : _) * L.kappa g := by
    have h_one := L.kappa_mul g⁻¹ g
    rw [inv_mul_cancel, L.kappa_one] at h_one
    have h_eq : (u : R ⧸ Ideal.span {ϖ ^ r}) * L.kappa g⁻¹ = -L.kappa g := by
      linear_combination -h_one
    calc
      L.kappa g⁻¹ = ((u⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : _) *
          ((u : R ⧸ Ideal.span {ϖ ^ r}) * L.kappa g⁻¹) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = -((u⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : _) * L.kappa g := by
        rw [h_eq]
        ring
  refine ⟨hh_ker, ?_⟩
  rw [L.kappa_mul (c * g * c⁻¹) g⁻¹, L.kappa_mul (c * g) c⁻¹, L.kappa_mul c g,
    L.kappa_c, mul_zero, add_zero, h_cinv.1, h_cinv.2, h_ginv, map_inv, map_ofNat]
  ring

/-- Commutator unit-image theorem: for `g₁` with `intRep(g₁)_{0,1} ∈ Rˣ`, the commutator
`c * g₁ * c⁻¹ * g₁⁻¹` lies in `charKer χ ϖ r` and maps under `restrictedHom` to a unit of
`R ⧸ (ϖ^r)`. -/
theorem exists_isUnit_restrictedHom (hϖ : Irreducible ϖ) (hr : 1 ≤ r)
    (h2 : IsUnit (2 : R)) (hc_odd : (χ c : R) = -1) :
    (∃ h : charKer χ ϖ r, IsUnit (Multiplicative.toAdd (L.restrictedHom h))) ∧
      (∃ h : charKer χ ϖ r, L.restrictedHom h ≠ 1) := by
  have h_nt : Nontrivial (R ⧸ Ideal.span {ϖ ^ r}) := nontrivial_quotient_pow_of_irreducible hϖ hr
  let π := Ideal.Quotient.mk (Ideal.span {ϖ ^ r})
  obtain ⟨g₁, hg₁_unit⟩ := L.exists_upper_right_unit
  let h_elem : G := c * g₁ * c⁻¹ * g₁⁻¹
  obtain ⟨hh_ker, h_comm_val⟩ := L.kappa_commutator_c hc_odd g₁
  have h_isUnit : IsUnit (L.kappa h_elem) := by
    rw [h_comm_val]
    exact (((h2.map π).neg).mul (resChar χ ϖ r g₁)⁻¹.isUnit).mul (hg₁_unit.map π)
  refine ⟨⟨⟨h_elem, hh_ker⟩, h_isUnit⟩, ⟨⟨h_elem, hh_ker⟩, ?_⟩⟩
  intro h_triv
  have h_zero : L.kappa h_elem = 0 := by
    change Multiplicative.toAdd (L.restrictedHom ⟨h_elem, hh_ker⟩) = 0
    rw [h_triv, toAdd_one]
  rw [h_zero] at h_isUnit
  exact not_isUnit_zero h_isUnit

/-- Local unramifiedness criterion: if `algebraMap R K` is injective and `ρ(i)_{0,1} = 0` for every
`i` in an inertia subgroup `Iv ≤ G`, then `Iv ∩ charKer χ ϖ r ≤ ker restrictedHom`. -/
theorem inertia_le_ker_restrictedHom [IsFractionRing R K] (Iv : Subgroup G)
    (hIv : ∀ i ∈ Iv, (ρ i).1 0 1 = 0) :
    Iv.comap (charKer χ ϖ r).subtype ≤ L.restrictedHom.ker := by
  intro h hh_mem
  rw [MonoidHom.mem_ker]
  have hi_zero : (ρ h.1).1 0 1 = 0 := hIv h.1 hh_mem
  have h_conj := L.conj_eq h.1
  rw [diag_mul_fin2, mul_diag_fin2] at h_conj
  have h01 := congrArg (fun M ↦ M 0 1) h_conj
  simp only [Matrix.map_apply, mat2_zero_one, hi_zero, mul_zero, zero_mul] at h01
  have h_int_zero : (L.intRep h.1).1 0 1 = 0 :=
    IsFractionRing.injective R K (h01.trans (map_zero (algebraMap R K)).symm)
  change Multiplicative.ofAdd (Ideal.Quotient.mk _ ((L.intRep h.1).1 0 1)) = 1
  rw [h_int_zero, map_zero, ofAdd_zero]

/-- Coprime-order inertia vanishing: if `(p^r : R) ∈ (ϖ^r)`, every element of `charKer χ ϖ r` of
finite order coprime to `p` lies in `ker restrictedHom`. -/
theorem restrictedHom_eq_one_of_coprime_order {p : ℕ}
    (hp_mem : ((p ^ r : ℕ) : R) ∈ Ideal.span {ϖ ^ r}) (h : charKer χ ϖ r)
    (hcop : Nat.Coprime (orderOf h.1) p) :
    L.restrictedHom h = 1 := by
  let m := orderOf h.1
  have hcop_pow : Nat.Coprime m (p ^ r) := hcop.pow_right r
  have hm_pow : L.restrictedHom (h ^ m) = 1 := by
    have hh_m : h ^ m = 1 := Subtype.ext (pow_orderOf_eq_one h.1)
    rw [hh_m, map_one]
  rw [map_pow] at hm_pow
  have hp_pow : (L.restrictedHom h) ^ (p ^ r) = 1 := by
    change Multiplicative.ofAdd ((p ^ r) • L.kappa h.1) = 1
    have h_zero : (p ^ r) • L.kappa h.1 = 0 := by
      rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk (Ideal.span {ϖ ^ r})) (p ^ r),
        Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem, zero_mul]
    rw [h_zero, ofAdd_zero]
  have h_gcd : (L.restrictedHom h) ^ Nat.gcd m (p ^ r) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hm_pow)
        (orderOf_dvd_iff_pow_eq_one.mpr hp_pow))
  rwa [hcop_pow.gcd_eq_one, pow_one] at h_gcd

/-- When `ℤ → R ⧸ (ϖ^r)` is surjective, `restrictedHom` is surjective onto
`Multiplicative (R ⧸ (ϖ^r))`. -/
theorem surjective_restrictedHom_of_zmod (hϖ : Irreducible ϖ) (hr : 1 ≤ r)
    (h2 : IsUnit (2 : R)) (hc_odd : (χ c : R) = -1)
    (h_surj_int : Function.Surjective (Int.castRingHom (R ⧸ Ideal.span {ϖ ^ r}))) :
    Function.Surjective L.restrictedHom := by
  obtain ⟨⟨h, u_unit⟩, _⟩ := L.exists_isUnit_restrictedHom hϖ hr h2 hc_odd
  intro y
  let target : R ⧸ Ideal.span {ϖ ^ r} :=
    Multiplicative.toAdd y * ((u_unit.unit⁻¹ : (R ⧸ Ideal.span {ϖ ^ r})ˣ) : _)
  obtain ⟨n, hn⟩ := h_surj_int target
  change (n : R ⧸ Ideal.span {ϖ ^ r}) = target at hn
  refine ⟨h ^ n, ?_⟩
  rw [map_zpow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, zsmul_eq_mul]
  change (n : R ⧸ Ideal.span {ϖ ^ r}) * Multiplicative.toAdd (L.restrictedHom h) =
    Multiplicative.toAdd y
  rw [hn, mul_assoc, IsUnit.val_inv_mul, mul_one]

end RibetLattice

/-- Diagonal congruence extraction in the `c`-eigenbasis: if `ρ(c) = diag(1, -1)` and `2 ∈ Rˣ`,
integrality and congruence of traces `tr ρ(g) ≡ 1 + χ(g) (mod ϖ^r)` force integrality and
congruence of both diagonal entries and `b(g) c₀(h) ∈ ι_K(ϖ^r R)`. -/
theorem diag_entries_congr_of_trace_congr {R K G : Type*} [CommRing R] [Field K]
    [Algebra R K] [Group G] (h2 : IsUnit (2 : R)) {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K}
    {χ : G →* Rˣ} {c : G} (hc : (ρ c).1 = Matrix.diagonal ![1, -1]) (hc_odd : (χ c : R) = -1)
    {trR : G → R} (htr : ∀ g : G, Matrix.trace (ρ g).1 = algebraMap R K (trR g))
    {ϖ : R} {r : ℕ} (hcongr : ∀ g : G, trR g - (1 + (χ g : R)) ∈ Ideal.span {ϖ ^ r}) :
    ∃ aR dR : G → R,
      (∀ g : G, (ρ g).1 0 0 = algebraMap R K (aR g)) ∧
      (∀ g : G, (ρ g).1 1 1 = algebraMap R K (dR g)) ∧
      (∀ g : G, aR g - 1 ∈ Ideal.span {ϖ ^ r}) ∧
      (∀ g : G, dR g - (χ g : R) ∈ Ideal.span {ϖ ^ r}) ∧
      (∀ g h : G, (ρ g).1 0 1 * (ρ h).1 1 0 = algebraMap R K (aR (g * h) - aR g * aR h) ∧
        aR (g * h) - aR g * aR h ∈ Ideal.span {ϖ ^ r}) := by
  let inv2 : R := (h2.unit⁻¹ : Rˣ)
  have h_inv2_2 : inv2 * (2 : R) = 1 := h2.val_inv_mul
  let aR : G → R := fun g ↦ inv2 * (trR g + trR (c * g))
  let dR : G → R := fun g ↦ inv2 * (trR g - trR (c * g))
  have h_tr_cg : ∀ g : G, Matrix.trace (ρ (c * g)).1 = (ρ g).1 0 0 - (ρ g).1 1 1 := by
    intro g
    rw [map_mul, Units.val_mul, hc, diag_mul_fin2, trace_fin2]
    simp [sub_eq_add_neg]
  have ha_eq : ∀ g : G, (ρ g).1 0 0 = algebraMap R K (aR g) := by
    intro g
    have h_sum : algebraMap R K (trR g + trR (c * g)) = 2 * (ρ g).1 0 0 := by
      rw [map_add, ← htr g, ← htr (c * g), trace_fin2, h_tr_cg]
      ring
    calc
      (ρ g).1 0 0 = algebraMap R K inv2 * (2 * (ρ g).1 0 0) := by
        rw [← mul_assoc, ← map_ofNat (algebraMap R K) 2, ← map_mul, h_inv2_2, map_one, one_mul]
      _ = algebraMap R K (aR g) := by
        rw [← h_sum, ← map_mul]
  have hd_eq : ∀ g : G, (ρ g).1 1 1 = algebraMap R K (dR g) := by
    intro g
    have h_diff : algebraMap R K (trR g - trR (c * g)) = 2 * (ρ g).1 1 1 := by
      rw [map_sub, ← htr g, ← htr (c * g), trace_fin2, h_tr_cg]
      ring
    calc
      (ρ g).1 1 1 = algebraMap R K inv2 * (2 * (ρ g).1 1 1) := by
        rw [← mul_assoc, ← map_ofNat (algebraMap R K) 2, ← map_mul, h_inv2_2, map_one, one_mul]
      _ = algebraMap R K (dR g) := by
        rw [← h_diff, ← map_mul]
  have ha_congr : ∀ g : G, aR g - 1 ∈ Ideal.span {ϖ ^ r} := by
    intro g
    have h_cg_char : (χ (c * g) : R) = -(χ g : R) := by
      rw [map_mul, Units.val_mul, hc_odd, neg_one_mul]
    have h_id : aR g - 1 =
        inv2 * ((trR g - (1 + (χ g : R))) + (trR (c * g) - (1 + (χ (c * g) : R)))) := by
      calc
        aR g - 1 = inv2 * (trR g + trR (c * g)) - inv2 * (2 : R) := by
          rw [h_inv2_2]
        _ = inv2 * ((trR g - (1 + (χ g : R))) + (trR (c * g) - (1 + -(χ g : R)))) := by
          ring
        _ = inv2 * ((trR g - (1 + (χ g : R))) + (trR (c * g) - (1 + (χ (c * g) : R)))) := by
          rw [h_cg_char]
    rw [h_id]
    exact Ideal.mul_mem_left _ inv2 (Ideal.add_mem _ (hcongr g) (hcongr (c * g)))
  have hd_congr : ∀ g : G, dR g - (χ g : R) ∈ Ideal.span {ϖ ^ r} := by
    intro g
    have h_cg_char : (χ (c * g) : R) = -(χ g : R) := by
      rw [map_mul, Units.val_mul, hc_odd, neg_one_mul]
    have h_id : dR g - (χ g : R) =
        inv2 * ((trR g - (1 + (χ g : R))) - (trR (c * g) - (1 + (χ (c * g) : R)))) := by
      calc
        dR g - (χ g : R) = inv2 * (trR g - trR (c * g)) - (inv2 * (2 : R)) * (χ g : R) := by
          rw [h_inv2_2, one_mul]
        _ = inv2 * ((trR g - (1 + (χ g : R))) - (trR (c * g) - (1 + -(χ g : R)))) := by
          ring
        _ = inv2 * ((trR g - (1 + (χ g : R))) - (trR (c * g) - (1 + (χ (c * g) : R)))) := by
          rw [h_cg_char]
    rw [h_id]
    exact Ideal.mul_mem_left _ inv2 (Ideal.sub_mem _ (hcongr g) (hcongr (c * g)))
  refine ⟨aR, dR, ha_eq, hd_eq, ha_congr, hd_congr, fun g h ↦ ⟨?_, ?_⟩⟩
  · have h_mul := congrArg (fun M ↦ M 0 0)
      (show (ρ (g * h)).1 = (ρ g).1 * (ρ h).1 by rw [map_mul, Units.val_mul])
    rw [mul_apply_fin2, ha_eq (g * h), ha_eq g, ha_eq h] at h_mul
    rw [map_sub (algebraMap R K) (aR (g * h)) (aR g * aR h), h_mul,
      map_mul (algebraMap R K) (aR g) (aR h)]
    ring
  · have h_alg : aR (g * h) - aR g * aR h =
        (aR (g * h) - 1) - aR g * (aR h - 1) - (aR g - 1) := by ring
    rw [h_alg]
    exact Ideal.sub_mem _
      (Ideal.sub_mem _ (ha_congr (g * h)) (Ideal.mul_mem_left _ (aR g) (ha_congr h)))
      (ha_congr g)

/-- **Ribet's Lattice Refinement Theorem** (Ribet 1976, Proposition 2.1, and Wiles 1990,
Proposition 1.2): every generically irreducible odd representation `ρ : G →* GL₂(K)` over the
fraction field of a discrete valuation ring `R` (`2 ∈ Rˣ`) with Eisenstein trace congruence of
depth `r` admits a `RibetLattice`. -/
theorem exists_ribetLattice {R K G : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    (h2 : IsUnit (2 : R)) {ϖ : R} (hϖ : Irreducible ϖ) (r : ℕ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) (h_irr : IsIrreducibleGL2 ρ)
    (χ : G →* Rˣ) {c : G} (hc : (ρ c).1 = Matrix.diagonal ![1, -1]) (hc_odd : (χ c : R) = -1)
    {trR : G → R} (htr : ∀ g : G, Matrix.trace (ρ g).1 = algebraMap R K (trR g))
    (hcongr : ∀ g : G, trR g - (1 + (χ g : R)) ∈ Ideal.span {ϖ ^ r}) :
    Nonempty (RibetLattice R ρ χ c ϖ r) := by
  have h2K : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap R K) 2]
    exact (h2.map (algebraMap R K)).ne_zero
  obtain ⟨⟨g₀, hg₀⟩, ⟨h₀, hh₀⟩⟩ :=
    (isIrreducibleGL2_iff_offDiag_of_diag_involution h2K hc).mp h_irr
  obtain ⟨aR, dR, ha_eq, hd_eq, ha_congr, hd_congr, h_off⟩ :=
    diag_entries_congr_of_trace_congr h2 hc hc_odd htr hcongr
  let β : G → R := fun g ↦ aR (g * h₀) - aR g * aR h₀
  let Ib : Ideal R := Ideal.span (Set.range β)
  let δ : R := Submodule.IsPrincipal.generator Ib
  have h_span_δ : Ideal.span {δ} = Ib := Submodule.IsPrincipal.span_singleton_generator Ib
  have hβ_g₀_ne : β g₀ ≠ 0 := by
    intro h0
    have h_prod := (h_off g₀ h₀).1
    change (ρ g₀).1 0 1 * (ρ h₀).1 1 0 = algebraMap R K (β g₀) at h_prod
    rw [h0, map_zero] at h_prod
    exact mul_ne_zero hg₀ hh₀ h_prod
  have hδ_ne : δ ≠ 0 := by
    intro hδ0
    have h_mem : β g₀ ∈ Ideal.span {δ} := by
      rw [h_span_δ]
      exact Ideal.subset_span ⟨g₀, rfl⟩
    rw [hδ0, Ideal.span_singleton_zero, Ideal.mem_bot] at h_mem
    exact hβ_g₀_ne h_mem
  have h_div_β : ∀ g : G, ∃ b : R, β g = δ * b := by
    intro g
    have h_mem : β g ∈ Ideal.span {δ} := by
      rw [h_span_δ]
      exact Ideal.subset_span ⟨g, rfl⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h_mem
    exact ⟨b, hb⟩
  choose bR hbR using h_div_β
  have h_ex_unit : ∃ g₁ : G, IsUnit (bR g₁) := by
    by_contra h_none
    push Not at h_none
    have h_max_eq : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    have h_le : Ib ≤ Ideal.span {δ * ϖ} := by
      rw [Ideal.span_le]
      rintro _ ⟨g, rfl⟩
      have h_mem_max : bR g ∈ IsLocalRing.maximalIdeal R := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact h_none g
      rw [h_max_eq, Ideal.mem_span_singleton] at h_mem_max
      obtain ⟨q, hq⟩ := h_mem_max
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, hbR g, hq]
      exact ⟨q, (mul_assoc δ ϖ q).symm⟩
    have hδ_mem : δ ∈ Ideal.span {δ * ϖ} := by
      apply h_le
      rw [← h_span_δ]
      exact Ideal.mem_span_singleton_self δ
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hδ_mem
    have h_cancel : δ * 1 = δ * (ϖ * y) := by linear_combination hy
    have h_one : (1 : R) = ϖ * y := mul_left_cancel₀ hδ_ne h_cancel
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨y, h_one.symm⟩)
  obtain ⟨g₁, hg₁_unit⟩ := h_ex_unit
  let θ_val : K := algebraMap R K δ / (ρ h₀).1 1 0
  have hδK_ne : algebraMap R K δ ≠ 0 :=
    fun h ↦ hδ_ne (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let θ : Kˣ := Units.mk0 θ_val (div_ne_zero hδK_ne hh₀)
  have hb_eq : ∀ g : G, ((θ⁻¹ : Kˣ) : K) * (ρ g).1 0 1 = algebraMap R K (bR g) := by
    intro g
    have h_inv_val : ((θ⁻¹ : Kˣ) : K) = (ρ h₀).1 1 0 / algebraMap R K δ := by
      change (algebraMap R K δ / (ρ h₀).1 1 0)⁻¹ = _
      rw [inv_div]
    rw [h_inv_val, div_mul_eq_mul_div, mul_comm ((ρ h₀).1 1 0), (h_off g h₀).1]
    change algebraMap R K (β g) / algebraMap R K δ = algebraMap R K (bR g)
    rw [hbR g, map_mul, mul_div_cancel_left₀ _ hδK_ne]
  let u_g₁ : R := (hg₁_unit.unit⁻¹ : Rˣ)
  let cR : G → R := fun h ↦ u_g₁ * (aR (g₁ * h) - aR g₁ * aR h)
  have hc_mem : ∀ h : G, cR h ∈ Ideal.span {ϖ ^ r} :=
    fun h ↦ Ideal.mul_mem_left _ u_g₁ (h_off g₁ h).2
  have hc_eq : ∀ h : G, (θ : K) * (ρ h).1 1 0 = algebraMap R K (cR h) := by
    intro h
    have hb₁K_ne : algebraMap R K (bR g₁) ≠ 0 := (hg₁_unit.map (algebraMap R K)).ne_zero
    apply mul_left_cancel₀ hb₁K_ne
    have h_lhs : algebraMap R K (bR g₁) * ((θ : K) * (ρ h).1 1 0) =
        (ρ g₁).1 0 1 * (ρ h).1 1 0 := by
      rw [← hb_eq g₁]
      calc
        (((θ⁻¹ : Kˣ) : K) * (ρ g₁).1 0 1) * ((θ : K) * (ρ h).1 1 0) =
            (((θ⁻¹ : Kˣ) : K) * (θ : K)) * ((ρ g₁).1 0 1 * (ρ h).1 1 0) := by ring
        _ = (ρ g₁).1 0 1 * (ρ h).1 1 0 := by rw [Units.inv_mul, one_mul]
    rw [h_lhs, (h_off g₁ h).1, ← map_mul]
    congr 1
    dsimp only [cR]
    rw [← mul_assoc, hg₁_unit.mul_val_inv, one_mul]
  let MR : G → Matrix (Fin 2) (Fin 2) R := fun g ↦ mat2 (aR g) (bR g) (cR g) (dR g)
  have hMR_map : ∀ g : G, (MR g).map (algebraMap R K) =
      Matrix.diagonal ![((θ⁻¹ : Kˣ) : K), 1] * (ρ g).1 * Matrix.diagonal ![(θ : K), 1] := by
    intro g
    rw [diag_mul_fin2, mul_diag_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [MR, Matrix.map_apply, mat2_zero_zero, ← ha_eq g]
      rw [mul_assoc, mul_comm _ (θ : K), ← mul_assoc, Units.inv_mul, one_mul]
    · simp only [MR, Matrix.map_apply, mat2_zero_one, mul_one]
      exact (hb_eq g).symm
    · simp only [MR, Matrix.map_apply, mat2_one_zero, one_mul]
      rw [mul_comm ((ρ g).1 1 0) (θ : K)]
      exact (hc_eq g).symm
    · simp only [MR, Matrix.map_apply, mat2_one_one, one_mul, mul_one]
      exact (hd_eq g).symm
  have h_diag_mul : Matrix.diagonal ![(θ : K), 1] * Matrix.diagonal ![((θ⁻¹ : Kˣ) : K), 1] = 1 := by
    rw [diag_mul_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  have h_diag_inv : Matrix.diagonal ![((θ⁻¹ : Kˣ) : K), 1] * Matrix.diagonal ![(θ : K), 1] = 1 := by
    rw [diag_mul_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  have hMR_one : MR 1 = 1 := by
    apply Matrix.map_injective (IsFractionRing.injective R K)
    dsimp only
    rw [hMR_map 1, map_one, Units.val_one, mul_one, h_diag_inv,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hMR_mul : ∀ g h : G, MR (g * h) = MR g * MR h := by
    intro g h
    apply Matrix.map_injective (IsFractionRing.injective R K)
    dsimp only
    rw [hMR_map (g * h), Matrix.map_mul, hMR_map g, hMR_map h, map_mul, Units.val_mul]
    calc
      Matrix.diagonal ![((θ⁻¹ : Kˣ) : K), 1] * ((ρ g).1 * (ρ h).1) *
          Matrix.diagonal ![(θ : K), 1] =
        Matrix.diagonal ![((θ⁻¹ : Kˣ) : K), 1] * (ρ g).1 *
          (Matrix.diagonal ![(θ : K), 1] * Matrix.diagonal ![((θ⁻¹ : Kˣ) : K), 1]) *
          (ρ h).1 * Matrix.diagonal ![(θ : K), 1] := by
        rw [h_diag_mul, mul_one]
        simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  let intRep : G →* Matrix.GeneralLinearGroup (Fin 2) R :=
    { toFun := fun g ↦
        { val := MR g
          inv := MR g⁻¹
          val_inv := by rw [← hMR_mul, mul_inv_cancel, hMR_one]
          inv_val := by rw [← hMR_mul, inv_mul_cancel, hMR_one] }
      map_one' := Units.ext hMR_one
      map_mul' := fun g h ↦ Units.ext (hMR_mul g h) }
  have hMR_c : MR c = Matrix.diagonal ![1, -1] := by
    apply Matrix.map_injective (IsFractionRing.injective R K)
    dsimp only
    rw [hMR_map c, hc, diag_mul_fin2, mul_diag_fin2]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  exact ⟨{
    θ := θ
    intRep := intRep
    conj_eq := hMR_map
    intRep_c := hMR_c
    diag_zero_congr := ha_congr
    diag_one_congr := hd_congr
    lower_left_mem := hc_mem
    exists_upper_right_unit := ⟨g₁, hg₁_unit⟩
  }⟩

end RibetRefinement

end Iwasawa.CuspidalCongruenceLattice
