module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import PaperLib.Algebra.Superalgebra.Hom
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration

import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Monomials
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Characteristic-Free Berezin–Clifford Integration and Supertrace/Trace Dichotomy

Over an arbitrary commutative ring `R`, this module constructs the characteristic-free
Berezin–Clifford top-degree integral `CliffordAlgebra.berezinIntegral` via Bourbaki's
change-of-form isomorphism along the explicit upper-triangular bilinear lift
`CliffordAlgebra.upperTriangularBilin`, establishes its invariance under arbitrary bilinear lifts,
filtration and parity vanishing, grade-involution, reversal, and basis-change scaling laws, and
`Q`-independent determinant formula, and proves the even/odd supertrace vs. cyclic-trace dichotomy:

1. **Upper-triangular bilinear lifts and finite-card filtration stabilization**:
   - `CliffordAlgebra.upperTriangularBilin`, `CliffordAlgebra.upperTriangularBilin_basis_apply`,
     `CliffordAlgebra.upperTriangularBilin_toQuadraticMap`, and
     `CliffordAlgebra.filtration_eq_top_of_card_basis`.
2. **Characteristic-free Berezin–Clifford integral, lift invariance, and determinant law**:
   - `CliffordAlgebra.berezinIntegral`, `CliffordAlgebra.topIntegral_comp_changeForm`,
     `CliffordAlgebra.topIntegral_changeForm_apply`, `CliffordAlgebra.topIntegral_equivExterior`,
     `CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration`,
     `CliffordAlgebra.berezinIntegral_eq_zero_of_mem_evenOdd_ne`,
     `CliffordAlgebra.berezinIntegral_ofFn_ι`, `CliffordAlgebra.berezinIntegral_involute`,
     `CliffordAlgebra.berezinIntegral_reverse`, and `CliffordAlgebra.berezinIntegral_basis_change`.
3. **Even/odd supertrace vs. cyclic-trace dichotomy and `[Nontrivial]` separation witnesses**:
   - `CliffordAlgebra.berezinIntegral_eq_zero_of_mem_evenOdd_one_of_even`,
     `CliffordAlgebra.berezinIntegral_mul_comm_koszul_of_even`,
     `CliffordAlgebra.berezinIntegral_supercommutator_eq_zero_of_even`,
     `CliffordAlgebra.berezinIntegral_eq_zero_of_mem_evenOdd_zero_of_odd`,
     `CliffordAlgebra.berezinIntegral_mul_comm_of_odd`,
     `CliffordAlgebra.exists_berezinIntegral_fin_two_not_cyclic`, and
     `CliffordAlgebra.berezinIntegral_fin_one_witness`.

## Main declarations

- `CliffordAlgebra.upperTriangularBilin`, `CliffordAlgebra.upperTriangularBilin_basis_apply`,
  `CliffordAlgebra.upperTriangularBilin_toQuadraticMap`,
  `CliffordAlgebra.filtration_eq_top_of_card_basis`
- `CliffordAlgebra.berezinIntegral`, `CliffordAlgebra.topIntegral_comp_changeForm`,
  `CliffordAlgebra.topIntegral_changeForm_apply`, `CliffordAlgebra.topIntegral_equivExterior`
- `CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration`,
  `CliffordAlgebra.berezinIntegral_eq_zero_of_mem_evenOdd_ne`,
  `CliffordAlgebra.berezinIntegral_ofFn_ι`, `CliffordAlgebra.berezinIntegral_ofFn_basis`,
  `CliffordAlgebra.berezinIntegral_involute`, `CliffordAlgebra.berezinIntegral_reverse`,
  `CliffordAlgebra.berezinIntegral_basis_change`
- `CliffordAlgebra.berezinIntegral_mul_comm_koszul_of_even`,
  `CliffordAlgebra.berezinIntegral_supercommutator_eq_zero_of_even`,
  `CliffordAlgebra.berezinIntegral_mul_comm_of_odd`
- `CliffordAlgebra.berezinIntegral_fin_two_swap`,
  `CliffordAlgebra.exists_berezinIntegral_fin_two_not_cyclic`,
  `CliffordAlgebra.berezinIntegral_fin_one_witness`
-/

public section

namespace CliffordAlgebra

section UpperTriangularAndFiltration

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The explicit **upper-triangular bilinear lift** `B_b : LinearMap.BilinForm R M` attached to a
quadratic form `Q : QuadraticForm R M` and a linearly ordered basis `b : Module.Basis ι R M`,
taking diagonal values `B_b (b i) (b i) = -Q (b i)`, strict upper-triangular values
`B_b (b i) (b j) = -QuadraticMap.polar Q (b i) (b j)` for `i < j`, and `0` for `i > j`. -/
noncomputable def upperTriangularBilin {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) : LinearMap.BilinForm R M :=
  (-Q).toBilin b

/-- Defining formula for `upperTriangularBilin`. -/
theorem upperTriangularBilin_def {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) :
    upperTriangularBilin Q b = (-Q).toBilin b :=
  (rfl)

/-- Evaluation of `upperTriangularBilin Q b` on general vectors `x, y : M`. -/
theorem upperTriangularBilin_apply {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) (x y : M) :
    upperTriangularBilin Q b x y = (-Q).toBilin b x y :=
  (rfl)

/-- Evaluation of `upperTriangularBilin Q b` on basis vectors `b i` and `b j`. -/
theorem upperTriangularBilin_basis_apply {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) (i j : ι) :
    upperTriangularBilin Q b (b i) (b j) =
      if i = j then -Q (b i) else if i < j then -QuadraticMap.polar Q (b i) (b j) else 0 := by
  rw [upperTriangularBilin_def, QuadraticMap.toBilin_apply]
  split_ifs
  · simp
  · simp [QuadraticMap.polar]; ring
  · rfl

/-- Diagonal evaluation `upperTriangularBilin Q b (b i) (b i) = -Q (b i)`. -/
@[simp, grind =]
theorem upperTriangularBilin_basis_self {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) (i : ι) :
    upperTriangularBilin Q b (b i) (b i) = -Q (b i) := by
  simp [upperTriangularBilin_basis_apply]

/-- Above-diagonal polar evaluation formula for `upperTriangularBilin Q b`. -/
theorem upperTriangularBilin_basis_of_lt {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) {i j : ι} (hij : i < j) :
    upperTriangularBilin Q b (b i) (b j) = -QuadraticMap.polar Q (b i) (b j) := by
  rw [upperTriangularBilin_basis_apply, ite_eq_right hij.ne, ite_eq_left hij]

/-- Strict lower-triangular vanishing of `upperTriangularBilin Q b`. -/
theorem upperTriangularBilin_basis_of_gt {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) {i j : ι} (hij : j < i) :
    upperTriangularBilin Q b (b i) (b j) = 0 := by
  rw [upperTriangularBilin_basis_apply, ite_eq_right hij.ne', ite_eq_right (not_lt_of_gt hij)]

/-- Over any commutative ring `R`, `(upperTriangularBilin Q b).toQuadraticMap` equals `0 - Q`. -/
@[simp, grind =]
theorem upperTriangularBilin_toQuadraticMap {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm R M) (b : Module.Basis ι R M) :
    (upperTriangularBilin Q b).toQuadraticMap = (0 : QuadraticForm R M) - Q := by
  rw [upperTriangularBilin_def, QuadraticMap.toQuadraticMap_toBilin, zero_sub]

/-- Over any commutative ring `R`, the Clifford filtration of a module equipped with a finite
basis `b : Module.Basis κ R M` stabilizes at `Fintype.card κ`. -/
theorem filtration_eq_top_of_card_basis {κ : Type*} [Fintype κ]
    (Q : QuadraticForm R M) (b : Module.Basis κ R M) :
    filtration Q (Fintype.card κ) = ⊤ :=
  filtration_eq_top_of_basis Q (b.reindex (Fintype.equivFin κ))

end UpperTriangularAndFiltration

section BerezinIntegral

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The **characteristic-free Berezin–Clifford integral** `∫^Ber_{Q, b} : CliffordAlgebra Q →ₗ[R] R`
associated with `Q : QuadraticForm R M` and a finite linearly ordered basis `b`, defined by
transporting to `ExteriorAlgebra R M` via `changeForm (upperTriangularBilin_toQuadraticMap Q b)`
and extracting the top exterior coordinate `b.topIntegral`. -/
noncomputable def berezinIntegral {κ : Type*} [Fintype κ] [LinearOrder κ]
    (Q : QuadraticForm R M) (b : Module.Basis κ R M) : CliffordAlgebra Q →ₗ[R] R :=
  b.topIntegral ∘ₗ changeForm (upperTriangularBilin_toQuadraticMap Q b)

/-- Defining formula for `berezinIntegral`. -/
theorem berezinIntegral_def {κ : Type*} [Fintype κ] [LinearOrder κ]
    (Q : QuadraticForm R M) (b : Module.Basis κ R M) :
    berezinIntegral Q b = b.topIntegral ∘ₗ changeForm (upperTriangularBilin_toQuadraticMap Q b) :=
  (rfl)

/-- Pointwise evaluation formula for `berezinIntegral Q b`. -/
theorem berezinIntegral_apply {κ : Type*} [Fintype κ] [LinearOrder κ]
    (Q : QuadraticForm R M) (b : Module.Basis κ R M) (x : CliffordAlgebra Q) :
    berezinIntegral Q b x =
      b.topIntegral (changeForm (upperTriangularBilin_toQuadraticMap Q b) x) :=
  (rfl)

private lemma list_eq_ofFn_of_length_eq {α : Type*} (l : List α) (n : ℕ) (hl : l.length = n) :
    ∃ v : Fin n → α, l = List.ofFn v := by
  subst hl; exact ⟨l.get, (List.ofFn_get l).symm⟩

private lemma topIntegral_eq_zero_of_mem_zero_filtration {n k : ℕ} (b : Module.Basis (Fin n) R M)
    (hk : k < n) {ω : ExteriorAlgebra R M} (hω : ω ∈ filtration (0 : QuadraticForm R M) k) :
    b.topIntegral ω = 0 := by
  have hle : filtration (0 : QuadraticForm R M) k ≤ LinearMap.ker b.topIntegral :=
    (filtration_le_iff (0 : QuadraticForm R M)).mpr fun l hl ↦ by
      rw [LinearMap.mem_ker]
      have hpow : (l.map (ι (0 : QuadraticForm R M))).prod ∈ ⋀[R]^l.length M :=
        prod_map_ι_mem_pow (0 : QuadraticForm R M) l
      exact b.topIntegral_eq_zero_of_mem_exteriorPower_lt hpow
        (lt_of_le_of_lt hl (by simpa only [Fintype.card_fin] using hk))
  exact LinearMap.mem_ker.mp (hle hω)

private lemma topIntegral_ofFn_exterior_ι {n : ℕ} (b : Module.Basis (Fin n) R M)
    (v : Fin n → M) :
    b.topIntegral (List.ofFn (ExteriorAlgebra.ι R ∘ v)).prod = b.det v := by
  have hmulti : (List.ofFn (ExteriorAlgebra.ι R ∘ v)).prod =
      (exteriorPower.ιMulti R n v : ExteriorAlgebra R M) := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    rfl
  have hbmulti : (exteriorPower.ιMulti R n ⇑b : ExteriorAlgebra R M) =
      b.ExteriorAlgebra Finset.univ := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
      b.exteriorAlgebra_eq_prod_map_sort, Fin.sort_univ, ← List.ofFn_eq_map, List.map_ofFn]
    rfl
  rw [hmulti, b.exteriorPower_ιMulti_eq_det_smul v, Submodule.coe_smul_of_tower, hbmulti,
    map_smul, b.topIntegral_basis_univ, smul_eq_mul, mul_one]

private lemma topIntegral_changeForm_ofFn_ι {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) {B : LinearMap.BilinForm R M}
    (hB : B.toQuadraticMap = (0 : QuadraticForm R M) - Q) (v : Fin n → M) :
    b.topIntegral (changeForm hB (List.ofFn (ι Q ∘ v)).prod) = b.det v := by
  rw [← topIntegral_ofFn_exterior_ι b v]
  rcases n with _ | _ | m
  · simp
  · simp [List.ofFn_succ]
  · rw [← List.map_ofFn, ← List.map_ofFn]
    have hdiff := changeForm_prod_map_ι_sub_prod_map_ι_mem_filtration Q hB (List.ofFn v)
      (k := m) (by simp)
    have hzero := topIntegral_eq_zero_of_mem_zero_filtration b (by omega : m < m + 2) hdiff
    rwa [map_sub, sub_eq_zero] at hzero

private lemma topIntegral_changeForm_prod_map_ι_of_lt {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) {B : LinearMap.BilinForm R M}
    (hB : B.toQuadraticMap = (0 : QuadraticForm R M) - Q) {l : List M} (hl : l.length < n) :
    b.topIntegral (changeForm hB (l.map (ι Q)).prod) = 0 :=
  topIntegral_eq_zero_of_mem_zero_filtration b hl
    (changeForm_mem_filtration Q hB (prod_map_ι_mem_filtration Q le_rfl))

/-- **Invariance of the Berezin integral under arbitrary bilinear lifts**: for every bilinear form
`B : LinearMap.BilinForm R M` satisfying `B.toQuadraticMap = 0 - Q`,
`b.topIntegral ∘ₗ changeForm hB` coincides with `berezinIntegral Q b`. -/
theorem topIntegral_comp_changeForm {n : ℕ} (Q : QuadraticForm R M) (b : Module.Basis (Fin n) R M)
    {B : LinearMap.BilinForm R M} (hB : B.toQuadraticMap = (0 : QuadraticForm R M) - Q) :
    b.topIntegral ∘ₗ changeForm hB = berezinIntegral Q b := by
  have hker : filtration Q n ≤
      LinearMap.ker ((b.topIntegral ∘ₗ changeForm hB) - berezinIntegral Q b) :=
    (filtration_le_iff Q).mpr fun l hl ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, berezinIntegral_apply,
        sub_eq_zero]
      rcases lt_or_eq_of_le hl with hlt | heq
      · rw [topIntegral_changeForm_prod_map_ι_of_lt Q b hB hlt,
          topIntegral_changeForm_prod_map_ι_of_lt Q b (upperTriangularBilin_toQuadraticMap Q b) hlt]
      · obtain ⟨v, rfl⟩ := list_eq_ofFn_of_length_eq l n heq
        rw [List.map_ofFn, topIntegral_changeForm_ofFn_ι Q b hB v,
          topIntegral_changeForm_ofFn_ι Q b (upperTriangularBilin_toQuadraticMap Q b) v]
  rw [filtration_eq_top_of_basis Q b, top_le_iff, LinearMap.ker_eq_top] at hker
  exact sub_eq_zero.mp hker

/-- Pointwise invariance of `berezinIntegral` under any bilinear lift `changeForm hB`. -/
@[simp, grind =]
theorem topIntegral_changeForm_apply {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) {B : LinearMap.BilinForm R M}
    (hB : B.toQuadraticMap = (0 : QuadraticForm R M) - Q) (x : CliffordAlgebra Q) :
    b.topIntegral (changeForm hB x) = berezinIntegral Q b x :=
  LinearMap.congr_fun (topIntegral_comp_changeForm Q b hB) x

/-- When `2` is invertible in `R`, `berezinIntegral Q b` agrees with `b.topIntegral` composed with
Chevalley's symmetrized isomorphism `CliffordAlgebra.equivExterior Q`. -/
theorem topIntegral_comp_equivExterior [Invertible (2 : R)] {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) :
    b.topIntegral ∘ₗ (equivExterior Q).toLinearMap = berezinIntegral Q b :=
  topIntegral_comp_changeForm Q b changeForm.associated_neg_proof

/-- Pointwise agreement of `b.topIntegral (equivExterior Q x)` with `berezinIntegral Q b x` when
`2` is invertible in `R`. -/
@[grind =]
theorem topIntegral_equivExterior [Invertible (2 : R)] {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) (x : CliffordAlgebra Q) :
    b.topIntegral (equivExterior Q x) = berezinIntegral Q b x :=
  LinearMap.congr_fun (topIntegral_comp_equivExterior Q b) x

/-- **Sub-top filtration vanishing**: `berezinIntegral Q b x = 0` for every `x ∈ filtration Q k`
with `k < n`. -/
theorem berezinIntegral_eq_zero_of_mem_filtration {n k : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) (hk : k < n) {x : CliffordAlgebra Q}
    (hx : x ∈ filtration Q k) : berezinIntegral Q b x = 0 :=
  topIntegral_eq_zero_of_mem_zero_filtration b hk
    (changeForm_mem_filtration Q (upperTriangularBilin_toQuadraticMap Q b) hx)

/-- **Parity vanishing**: `berezinIntegral Q b x = 0` for every `x ∈ evenOdd Q p` with
`p ≠ (n : ZMod 2)`. -/
theorem berezinIntegral_eq_zero_of_mem_evenOdd_ne {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) {p : ZMod 2} (hp : p ≠ (n : ZMod 2))
    {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q p) : berezinIntegral Q b x = 0 := by
  have hy : changeForm (upperTriangularBilin_toQuadraticMap Q b) x ∈
      evenOdd (0 : QuadraticForm R M) p :=
    changeForm_mem_evenOdd (upperTriangularBilin_toQuadraticMap Q b) hx
  rw [berezinIntegral_apply, b.topIntegral_apply]
  exact (b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero.mp hy) Finset.univ
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hp.symm)

/-- **`Q`-independent top-degree Berezin determinant formula**: for any `n`-tuple `v : Fin n → M`,
`berezinIntegral Q b (List.ofFn (ι Q ∘ v)).prod = b.det v`, independently of `Q`. -/
@[simp, grind =]
theorem berezinIntegral_ofFn_ι {n : ℕ} (Q : QuadraticForm R M) (b : Module.Basis (Fin n) R M)
    (v : Fin n → M) :
    berezinIntegral Q b (List.ofFn (ι Q ∘ v)).prod = b.det v :=
  topIntegral_changeForm_ofFn_ι Q b (upperTriangularBilin_toQuadraticMap Q b) v

/-- Normalization of `berezinIntegral Q b` on the ordered basis product
`(List.ofFn (ι Q ∘ b)).prod`, yielding `1`. -/
@[grind =]
theorem berezinIntegral_ofFn_basis {n : ℕ} (Q : QuadraticForm R M) (b : Module.Basis (Fin n) R M) :
    berezinIntegral Q b (List.ofFn (ι Q ∘ b)).prod = 1 := by
  rw [berezinIntegral_ofFn_ι, b.det_self]

/-- **Grade involution scaling of the Berezin integral**:
`berezinIntegral Q b (involute x) = (-1 : R) ^ n * berezinIntegral Q b x`. -/
@[simp, grind =]
theorem berezinIntegral_involute {n : ℕ} (Q : QuadraticForm R M) (b : Module.Basis (Fin n) R M)
    (x : CliffordAlgebra Q) :
    berezinIntegral Q b (involute x) = (-1 : R) ^ n * berezinIntegral Q b x := by
  rw [berezinIntegral_apply, changeForm_involute]
  have hinv : b.topIntegral ∘ₗ (involute (Q := (0 : QuadraticForm R M))).toLinearMap =
      (-1 : R) ^ n • b.topIntegral :=
    b.ExteriorAlgebra.ext fun s ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        TauCeti.ExteriorAlgebra.involute_basis, map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hs : s = Finset.univ
      · subst hs; simp
      · rw [b.topIntegral_basis_of_ne hs, mul_zero, mul_zero]
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
    smul_eq_mul, berezinIntegral_apply] using
      LinearMap.congr_fun hinv (changeForm (upperTriangularBilin_toQuadraticMap Q b) x)

/-- **Reversal scaling of the Berezin integral**:
`berezinIntegral Q b (reverse x) = (-1 : R) ^ n.choose 2 * berezinIntegral Q b x`. -/
@[simp, grind =]
theorem berezinIntegral_reverse {n : ℕ} (Q : QuadraticForm R M) (b : Module.Basis (Fin n) R M)
    (x : CliffordAlgebra Q) :
    berezinIntegral Q b (reverse x) = (-1 : R) ^ n.choose 2 * berezinIntegral Q b x := by
  have hker : filtration Q n ≤
      LinearMap.ker (berezinIntegral Q b ∘ₗ reverse (Q := Q) -
        (-1 : R) ^ n.choose 2 • berezinIntegral Q b) :=
    (filtration_le_iff Q).mpr fun l hl ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        smul_eq_mul, sub_eq_zero]
      rcases lt_or_eq_of_le hl with hlt | heq
      · rw [berezinIntegral_eq_zero_of_mem_filtration Q b hlt
            (reverse_mem_filtration Q (prod_map_ι_mem_filtration Q le_rfl)),
          berezinIntegral_eq_zero_of_mem_filtration Q b hlt (prod_map_ι_mem_filtration Q le_rfl),
          mul_zero]
      · obtain ⟨v, rfl⟩ := list_eq_ofFn_of_length_eq l n heq
        obtain ⟨vr, hvr⟩ := list_eq_ofFn_of_length_eq (List.ofFn v).reverse n (by simp)
        rw [reverse_prod_map_ι, ← List.map_reverse, hvr, List.map_ofFn, berezinIntegral_ofFn_ι,
          ← topIntegral_ofFn_exterior_ι b vr, ← List.map_ofFn, ← hvr, List.map_reverse,
          ← reverse_prod_map_ι,
          reverse_prod_map_ι_of_pairwise_isOrtho (Q := (0 : QuadraticForm R M))
            (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ QuadraticMap.IsOrtho.all _ _),
          List.length_ofFn, map_smul, smul_eq_mul, List.map_ofFn, topIntegral_ofFn_exterior_ι b v,
          List.map_ofFn, berezinIntegral_ofFn_ι]
  rw [filtration_eq_top_of_basis Q b, top_le_iff, LinearMap.ker_eq_top] at hker
  exact LinearMap.congr_fun (sub_eq_zero.mp hker) x

/-- **Basis-change scaling of the Berezin integral**: for any two `Fin n`-bases `b` and `b'` of `M`,
`berezinIntegral Q b = b.det b' • berezinIntegral Q b'`. -/
theorem berezinIntegral_basis_change {n : ℕ} (Q : QuadraticForm R M)
    (b b' : Module.Basis (Fin n) R M) :
    berezinIntegral Q b = b.det b' • berezinIntegral Q b' := by
  have hdet (v : Fin n → M) : b.det v = b.det b' * b'.det v := by
    simpa using congr($(b.det.eq_smul_basis_det b') v)
  have hker : filtration Q n ≤
      LinearMap.ker (berezinIntegral Q b - b.det b' • berezinIntegral Q b') :=
    (filtration_le_iff Q).mpr fun l hl ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
      rcases lt_or_eq_of_le hl with hlt | heq
      · rw [berezinIntegral_eq_zero_of_mem_filtration Q b hlt (prod_map_ι_mem_filtration Q le_rfl),
          berezinIntegral_eq_zero_of_mem_filtration Q b' hlt (prod_map_ι_mem_filtration Q le_rfl),
          mul_zero]
      · obtain ⟨v, rfl⟩ := list_eq_ofFn_of_length_eq l n heq
        rw [List.map_ofFn, berezinIntegral_ofFn_ι, berezinIntegral_ofFn_ι, hdet]
  rw [filtration_eq_top_of_basis Q b, top_le_iff, LinearMap.ker_eq_top] at hker
  exact sub_eq_zero.mp hker

/-- Pointwise basis-change scaling formula
`berezinIntegral Q b x = b.det b' * berezinIntegral Q b' x`. -/
theorem berezinIntegral_basis_change_apply {n : ℕ} (Q : QuadraticForm R M)
    (b b' : Module.Basis (Fin n) R M) (x : CliffordAlgebra Q) :
    berezinIntegral Q b x = b.det b' * berezinIntegral Q b' x :=
  LinearMap.congr_fun (berezinIntegral_basis_change Q b b') x

/-! ### Even/Odd Supertrace vs. Cyclic-Trace Dichotomy -/

private lemma berezinIntegral_ι_mul_word {m : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin (m + 1)) R M) (w : M) {l : List M} (hl : l.length ≤ m + 1) :
    berezinIntegral Q b (ι Q w * (l.map (ι Q)).prod) =
      (-1 : R) ^ m * berezinIntegral Q b ((l.map (ι Q)).prod * ι Q w) := by
  have hleft_word : ι Q w * (l.map (ι Q)).prod = ((w :: l).map (ι Q)).prod := by simp
  have hright_word : (l.map (ι Q)).prod * ι Q w = ((l ++ [w]).map (ι Q)).prod := by simp
  rcases lt_or_eq_of_le hl with hlt | heq
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq'
    · rw [hleft_word, hright_word,
        berezinIntegral_eq_zero_of_mem_filtration Q b (k := m) (Nat.lt_succ_self m)
          (prod_map_ι_mem_filtration Q (by simp; omega)),
        berezinIntegral_eq_zero_of_mem_filtration Q b (k := m) (Nat.lt_succ_self m)
          (prod_map_ι_mem_filtration Q (by simp; omega)), mul_zero]
    · obtain ⟨uL, huL⟩ := list_eq_ofFn_of_length_eq (w :: l) (m + 1) (by simp [heq'])
      obtain ⟨uR, huR⟩ := list_eq_ofFn_of_length_eq (l ++ [w]) (m + 1) (by simp [heq'])
      have hext : ((l ++ [w]).map (ExteriorAlgebra.ι R)).prod =
          (-1 : R) ^ m • (((w :: l).map (ExteriorAlgebra.ι R)).prod) := by
        have h1 : ((l ++ [w]).map (ExteriorAlgebra.ι R)).prod =
            (l.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R w := by simp
        have h2 : ((w :: l).map (ExteriorAlgebra.ι R)).prod =
            ExteriorAlgebra.ι R w * (l.map (ExteriorAlgebra.ι R)).prod := by simp
        rw [h1, h2,
          prod_map_ι_mul_ι_of_forall_isOrtho (Q := (0 : QuadraticForm R M))
            (fun _ _ ↦ QuadraticMap.IsOrtho.all _ _),
          heq']
      have hsignSq : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hleft_word, hright_word, huL, List.map_ofFn, berezinIntegral_ofFn_ι,
        ← topIntegral_ofFn_exterior_ι b uL, ← List.map_ofFn, ← huL,
        huR, List.map_ofFn, berezinIntegral_ofFn_ι, ← topIntegral_ofFn_exterior_ι b uR,
        ← List.map_ofFn, ← huR, hext, map_smul, smul_eq_mul, ← mul_assoc, hsignSq, one_mul]
  · have hpar : (((m + 2 : ℕ) : ZMod 2)) ≠ ((m + 1 : ℕ) : ZMod 2) := by
      have hne : ∀ c : ZMod 2, c + 1 ≠ c := by decide
      have hm2 : (m + 2 : ℕ) = (m + 1) + 1 := rfl
      rw [hm2, Nat.cast_add, Nat.cast_one]
      exact hne (m + 1 : ℕ)
    have hmemL : ((w :: l).map (ι Q)).prod ∈ evenOdd Q ((m + 2 : ℕ) : ZMod 2) := by
      simpa only [List.length_cons, heq] using prod_map_ι_mem_evenOdd (Q := Q) (w :: l)
    have hmemR : ((l ++ [w]).map (ι Q)).prod ∈ evenOdd Q ((m + 2 : ℕ) : ZMod 2) := by
      simpa only [List.length_append, List.length_singleton, heq] using
        prod_map_ι_mem_evenOdd (Q := Q) (l ++ [w])
    rw [hleft_word, hright_word, berezinIntegral_eq_zero_of_mem_evenOdd_ne Q b hpar hmemL,
      berezinIntegral_eq_zero_of_mem_evenOdd_ne Q b hpar hmemR, mul_zero]

private lemma berezinIntegral_ι_mul_succ {m : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin (m + 1)) R M) (w : M) (y : CliffordAlgebra Q) :
    berezinIntegral Q b (ι Q w * y) = (-1 : R) ^ m * berezinIntegral Q b (y * ι Q w) := by
  let fL : CliffordAlgebra Q →ₗ[R] R :=
    berezinIntegral Q b ∘ₗ LinearMap.mulLeft R (ι Q w)
  let fR : CliffordAlgebra Q →ₗ[R] R :=
    (-1 : R) ^ m • (berezinIntegral Q b ∘ₗ LinearMap.mulRight R (ι Q w))
  have hker : filtration Q (m + 1) ≤ LinearMap.ker (fL - fR) :=
    (filtration_le_iff Q).mpr fun l hl ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact berezinIntegral_ι_mul_word Q b w hl
  rw [filtration_eq_top_of_basis Q b, top_le_iff, LinearMap.ker_eq_top] at hker
  exact LinearMap.congr_fun (sub_eq_zero.mp hker) y

/-- When the rank `n` is even, `berezinIntegral Q b` vanishes on the odd subspace `evenOdd Q 1`. -/
theorem berezinIntegral_eq_zero_of_mem_evenOdd_one_of_even {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) (hn : Even n) {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q 1) : berezinIntegral Q b x = 0 := by
  have hn0 : (n : ZMod 2) = 0 := by
    rw [← ZMod.natCast_mod n 2, Nat.even_iff.mp hn, Nat.cast_zero]
  exact berezinIntegral_eq_zero_of_mem_evenOdd_ne Q b (by rw [hn0]; decide) hx

private lemma berezinIntegral_ι_mul_koszul_of_even {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) (hn : Even n) (w : M) {q : ZMod 2}
    {y : CliffordAlgebra Q} (hy : y ∈ evenOdd Q q) :
    berezinIntegral Q b (ι Q w * y) =
      Superalgebra.koszulSign 1 q • berezinIntegral Q b (y * ι Q w) := by
  rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl
  · have hL : ι Q w * y ∈ evenOdd Q 1 := by
      simpa only [add_zero] using SetLike.mul_mem_graded (ι_mem_evenOdd_one Q w) hy
    have hR : y * ι Q w ∈ evenOdd Q 1 := by
      simpa only [zero_add] using SetLike.mul_mem_graded hy (ι_mem_evenOdd_one Q w)
    rw [berezinIntegral_eq_zero_of_mem_evenOdd_one_of_even Q b hn hL,
      berezinIntegral_eq_zero_of_mem_evenOdd_one_of_even Q b hn hR, smul_zero]
  · rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]
    rcases n with _ | m
    · have hw : w = 0 := b.repr.injective (Subsingleton.elim _ _)
      simp [hw]
    · have hm : Odd m := by
        rcases hn with ⟨l, hl⟩
        exact ⟨l - 1, by omega⟩
      rw [berezinIntegral_ι_mul_succ Q b w y, hm.neg_one_pow, neg_one_mul]

/-- **Even-rank Berezin supertrace theorem**: over any commutative ring `R`, when `n` is even,
`berezinIntegral Q b` is a supertrace on `CliffordAlgebra Q`:
`berezinIntegral Q b (x * y) = koszulSign p q • berezinIntegral Q b (y * x)` for all
`x ∈ evenOdd Q p` and `y ∈ evenOdd Q q`. -/
theorem berezinIntegral_mul_comm_koszul_of_even {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) (hn : Even n) {p q : ZMod 2}
    {x y : CliffordAlgebra Q} (hx : x ∈ evenOdd Q p) (hy : y ∈ evenOdd Q q) :
    berezinIntegral Q b (x * y) =
      Superalgebra.koszulSign p q • berezinIntegral Q b (y * x) := by
  have hsum : ∀ c d : ZMod 2, (1 : ZMod 2) + (c + d) + (c + (d + 1)) = 0 := by decide
  induction x, hx using CliffordAlgebra.evenOdd_induction generalizing q y with
  | range_ι_pow v hv =>
    rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl
    · obtain ⟨r, rfl⟩ := exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [Algebra.commutes, Superalgebra.koszulSign_zero_left, one_smul]
    · obtain ⟨w, rfl⟩ := exists_ι_of_mem_range_ι_pow_one hv
      exact berezinIntegral_ι_mul_koszul_of_even Q b hn w hy
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [add_mul, mul_add, map_add, map_add, ih₁ hy, ih₂ hy, smul_add]
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    have hxy : x * y ∈ evenOdd Q (p + q) := SetLike.mul_mem_graded hx hy
    have hm₂xy : ι Q m₂ * (x * y) ∈ evenOdd Q (1 + (p + q)) :=
      SetLike.mul_mem_graded (ι_mem_evenOdd_one Q m₂) hxy
    have hym₁ : y * ι Q m₁ ∈ evenOdd Q (q + 1) :=
      SetLike.mul_mem_graded hy (ι_mem_evenOdd_one Q m₁)
    have hxym₁ : x * (y * ι Q m₁) ∈ evenOdd Q (p + (q + 1)) :=
      SetLike.mul_mem_graded hx hym₁
    have hm₁m₂ : ι Q m₁ * ι Q m₂ ∈ evenOdd Q 0 :=
      SetLike.mul_mem_graded (ι_mem_evenOdd_one Q m₁) (ι_mem_evenOdd_one Q m₂)
    have hym₁m₂ : y * (ι Q m₁ * ι Q m₂) ∈ evenOdd Q q := by
      simpa only [add_zero] using SetLike.mul_mem_graded hy hm₁m₂
    calc
      berezinIntegral Q b (ι Q m₁ * ι Q m₂ * x * y)
          = berezinIntegral Q b (ι Q m₁ * (ι Q m₂ * (x * y))) := by simp only [mul_assoc]
      _ = Superalgebra.koszulSign 1 (1 + (p + q)) •
            berezinIntegral Q b (ι Q m₂ * (x * (y * ι Q m₁))) := by
          rw [berezinIntegral_ι_mul_koszul_of_even Q b hn m₁ hm₂xy]
          simp only [mul_assoc]
      _ = (Superalgebra.koszulSign 1 (1 + (p + q)) *
            Superalgebra.koszulSign 1 (p + (q + 1))) •
            berezinIntegral Q b (x * (y * (ι Q m₁ * ι Q m₂))) := by
          rw [berezinIntegral_ι_mul_koszul_of_even Q b hn m₂ hxym₁, smul_smul]
          simp only [mul_assoc]
      _ = berezinIntegral Q b (x * (y * (ι Q m₁ * ι Q m₂))) := by
          rw [← Superalgebra.koszulSign_add_right, hsum p q,
            Superalgebra.koszulSign_zero_right, one_smul]
      _ = Superalgebra.koszulSign p q •
            berezinIntegral Q b (y * (ι Q m₁ * ι Q m₂ * x)) := by
          rw [ih hym₁m₂]
          simp only [mul_assoc]

/-- In even rank `n`, `berezinIntegral Q b` vanishes on every homogeneous Koszul
supercommutator. -/
@[simp, grind =]
theorem berezinIntegral_supercommutator_eq_zero_of_even {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) (hn : Even n) {p q : ZMod 2}
    {x y : CliffordAlgebra Q} (hx : x ∈ evenOdd Q p) (hy : y ∈ evenOdd Q q) :
    berezinIntegral Q b (Superalgebra.supercommutator p q x y) = 0 := by
  have hsmul (u : ℤˣ) (z : CliffordAlgebra Q) :
      berezinIntegral Q b (u • z) = u • berezinIntegral Q b z := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [Superalgebra.supercommutator_def, map_sub, hsmul,
    berezinIntegral_mul_comm_koszul_of_even Q b hn hx hy, sub_self]

/-- When the rank `n` is odd, `berezinIntegral Q b` vanishes on the even subalgebra
`evenOdd Q 0`. -/
theorem berezinIntegral_eq_zero_of_mem_evenOdd_zero_of_odd {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) (hn : Odd n) {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q 0) : berezinIntegral Q b x = 0 := by
  have hn1 : (n : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod n 2, Nat.odd_iff.mp hn, Nat.cast_one]
  exact berezinIntegral_eq_zero_of_mem_evenOdd_ne Q b (by rw [hn1]; decide) hx

/-- **Odd-rank Berezin cyclic-trace theorem**: over any commutative ring `R`, when `n` is odd,
`berezinIntegral Q b` is a cyclic trace on all of `CliffordAlgebra Q`:
`berezinIntegral Q b (x * y) = berezinIntegral Q b (y * x)`. -/
theorem berezinIntegral_mul_comm_of_odd {n : ℕ} (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n) R M) (hn : Odd n) (x y : CliffordAlgebra Q) :
    berezinIntegral Q b (x * y) = berezinIntegral Q b (y * x) := by
  rcases hn with ⟨l, rfl⟩
  have hgen (w : M) (z : CliffordAlgebra Q) :
      berezinIntegral Q b (ι Q w * z) = berezinIntegral Q b (z * ι Q w) := by
    rw [berezinIntegral_ι_mul_succ Q b w z, (even_two_mul l).neg_one_pow, one_mul]
  induction x using CliffordAlgebra.left_induction generalizing y with
  | algebraMap r => rw [Algebra.commutes]
  | add x₁ x₂ ih₁ ih₂ => rw [add_mul, mul_add, map_add, map_add, ih₁, ih₂]
  | ι_mul x w ih =>
    calc
      berezinIntegral Q b (ι Q w * x * y)
          = berezinIntegral Q b (ι Q w * (x * y)) := by rw [mul_assoc]
      _ = berezinIntegral Q b (x * (y * ι Q w)) := by rw [hgen w (x * y), mul_assoc]
      _ = berezinIntegral Q b (y * (ι Q w * x)) := by rw [ih (y * ι Q w), mul_assoc]

/-! ### `[Nontrivial]` Separation Witnesses for the Even/Odd Dichotomy -/

/-- Over any commutative ring `R` and any quadratic form `Q` on `Fin 2 → R`,
`berezinIntegral Q (Pi.basisFun R (Fin 2))` evaluates to `1` on `ι e₀ * ι e₁` and `-1` on
`ι e₁ * ι e₀`. -/
theorem berezinIntegral_fin_two_swap (Q : QuadraticForm R (Fin 2 → R)) :
    berezinIntegral Q (Pi.basisFun R (Fin 2))
        (ι Q (Pi.single 0 1) * ι Q (Pi.single 1 1)) = 1 ∧
      berezinIntegral Q (Pi.basisFun R (Fin 2))
        (ι Q (Pi.single 1 1) * ι Q (Pi.single 0 1)) = -1 := by
  let b := Pi.basisFun R (Fin 2)
  have h01 : ι Q (Pi.single 0 1) * ι Q (Pi.single 1 1) = (List.ofFn (ι Q ∘ b)).prod := by
    simp [b, List.ofFn_succ]
  let v : Fin 2 → (Fin 2 → R) := ![b 1, b 0]
  have h10 : ι Q (Pi.single 1 1) * ι Q (Pi.single 0 1) = (List.ofFn (ι Q ∘ v)).prod := by
    simp [v, b, List.ofFn_succ]
  refine ⟨by rw [h01, berezinIntegral_ofFn_basis], ?_⟩
  rw [h10, berezinIntegral_ofFn_ι]
  have hperm : v = b ∘ Equiv.swap (0 : Fin 2) 1 := by funext i; fin_cases i <;> rfl
  rw [hperm, b.det.map_perm b (Equiv.swap (0 : Fin 2) 1),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.neg_smul, one_smul, b.det_self]

/-- Over any nontrivial commutative ring `R`, `berezinIntegral` in rank `2` is nonzero for every
quadratic form `Q`, and whenever `(2 : R) ≠ 0` it fails cyclicity (`∃ x y, ∫(x y) ≠ ∫(y x)`). -/
theorem exists_berezinIntegral_fin_two_not_cyclic [Nontrivial R] (h2 : (2 : R) ≠ 0)
    (Q : QuadraticForm R (Fin 2 → R)) :
    berezinIntegral Q (Pi.basisFun R (Fin 2)) ≠ 0 ∧
      ∃ x y : CliffordAlgebra Q,
        berezinIntegral Q (Pi.basisFun R (Fin 2)) (x * y) ≠
          berezinIntegral Q (Pi.basisFun R (Fin 2)) (y * x) := by
  obtain ⟨h01, h10⟩ := berezinIntegral_fin_two_swap Q
  refine ⟨fun hzero ↦ one_ne_zero (h01.symm.trans (LinearMap.congr_fun hzero _)),
    ι Q (Pi.single 0 1), ι Q (Pi.single 1 1), ?_⟩
  rw [h01, h10]
  intro heq
  apply h2
  calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := by nth_rw 1 [heq]
    _ = 0 := neg_add_cancel 1

/-- Over any nontrivial commutative ring `R`, `berezinIntegral` in odd rank `1` evaluates to `1` on
`ι Q (Pi.single 0 1)` and `0` on `1`, providing a nonzero odd cyclic trace witness. -/
theorem berezinIntegral_fin_one_witness [Nontrivial R] (Q : QuadraticForm R (Fin 1 → R)) :
    berezinIntegral Q (Pi.basisFun R (Fin 1)) (ι Q (Pi.single 0 1)) = 1 ∧
      berezinIntegral Q (Pi.basisFun R (Fin 1)) 1 = 0 ∧
      berezinIntegral Q (Pi.basisFun R (Fin 1)) ≠ 0 := by
  let b := Pi.basisFun R (Fin 1)
  have h1 : ι Q (Pi.single 0 1) = (List.ofFn (ι Q ∘ b)).prod := by simp [b, List.ofFn_succ]
  have eval1 : berezinIntegral Q b (ι Q (Pi.single 0 1)) = 1 := by
    rw [h1, berezinIntegral_ofFn_basis]
  refine ⟨eval1,
    berezinIntegral_eq_zero_of_mem_evenOdd_zero_of_odd Q b odd_one (SetLike.one_mem_graded _),
    fun hzero ↦ one_ne_zero (eval1.symm.trans (LinearMap.congr_fun hzero _))⟩

end BerezinIntegral

end CliffordAlgebra
