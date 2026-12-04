module

public import PaperLib.RingTheory.IntegralOrder.LocalDivisionOrder
public import PaperLib.RingTheory.IntegralOrder.Matrix
public import TauCeti.RingTheory.IntegralOrder.LeftOrder

import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Existence

/-!
# Local Maximal Orders, Conjugacy, Principality, and Unit Norm Surjectivity

Over a nonarchimedean local field `E`, this module establishes the structure theory of maximal
`𝒪[E]`-orders in finite-dimensional central simple `E`-algebras, proved under standard Lean axioms.

## Main definitions

- `PaperLib.IntegralOrder.matrixLocalDivisionOrder`: the standard entrywise maximal `𝒪[E]`-order
  `M_m(𝒪_D) ⊆ M_m(D)`.

## Main results

- `PaperLib.IntegralOrder.isPrincipalIdealRing_localDivisionOrder`,
  `PaperLib.IntegralOrder.isPrincipalIdealRing_matrixLocalDivisionOrder`, and
  `PaperLib.IntegralOrder.isPrincipalIdealRing_of_isMaximalOrder`: left-principality of ideals in
  every maximal `𝒪[E]`-order.
- `PaperLib.IntegralOrder.exists_maximalOrder_conj_matrixLocalDivisionOrder`,
  `PaperLib.IntegralOrder.exists_wedderburn_matrix_localDivisionOrder`, and
  `PaperLib.IntegralOrder.exists_conj_of_isMaximalOrder`: conjugacy of all maximal `𝒪[E]`-orders
  in a local central simple algebra.
- `PaperLib.IntegralOrder.exists_leftLattice_principal_local`: every full left lattice over a local
  maximal order is principal.
- `PaperLib.IntegralOrder.reducedNorm_matrix_diag_zero`: reduced norm of `diag(x, 1, ..., 1)` in
  `M_m(D)`.
- `PaperLib.IntegralOrder.reducedNorm_units_surjective_localMaximalOrder`: surjectivity of the
  reduced norm from `Λˣ` onto `𝒪[E]ˣ`.

## References

- I. Reiner, *Maximal Orders*, London Mathematical Society Monographs, New Series 28,
  Oxford University Press, 2003, §§17–18.
-/

public section

open Module Submodule Polynomial
open TauCeti TauCeti.Algebra TauCeti.IntegralOrder
open scoped ValuativeRel IsLocalRing Matrix IntermediateField

namespace PaperLib.IntegralOrder

universe u v

/-- Given a finitely generated `𝒪[E]`-submodule `M` and a spanning `𝒪[E]`-submodule `N` of an
`E`-vector space `A`, there exists a nonzero `c : 𝒪[E]` scaling `M` into `N`. -/
private lemma exists_nonzero_smul_le_of_fg_of_span_eq_top
    {E : Type u} {A : Type v} [Field E] [ValuativeRel E]
    [AddCommGroup A] [Module E A] [Module 𝒪[E] A] [IsScalarTower 𝒪[E] E A]
    {M N : Submodule 𝒪[E] A} (hM : M.FG) (hN : Submodule.span E (N : Set A) = ⊤) :
    ∃ c : 𝒪[E], c ≠ 0 ∧ ∀ x ∈ M, (c : E) • x ∈ N := by
  classical
  obtain ⟨sM, hsM⟩ := hM
  have hclear : ∀ z ∈ sM, ∃ c : 𝒪[E], c ≠ 0 ∧ (c : E) • z ∈ N := fun z _ ↦ by
    have hz : z ∈ Submodule.span E (N : Set A) := by rw [hN]; trivial
    refine Submodule.span_induction
      (fun a ha ↦ ⟨1, one_ne_zero, by simpa using ha⟩)
      ⟨1, one_ne_zero, by simp⟩
      (fun a b _ _ ⟨ca, hca0, hca⟩ ⟨cb, hcb0, hcb⟩ ↦
        ⟨ca * cb, mul_ne_zero hca0 hcb0, by
          have h1 : ((ca * cb : 𝒪[E]) : E) • (a + b) =
              cb • ((ca : E) • a) + ca • ((cb : E) • b) := by
            rw [Subring.coe_mul, smul_add, mul_smul, mul_smul, smul_comm (ca : E) (cb : E) a]
            rw [← algebraMap_smul E cb, ← algebraMap_smul E ca]; rfl
          rw [h1]
          exact N.add_mem (N.smul_mem cb hca) (N.smul_mem ca hcb)⟩)
      (fun e a _ ⟨ca, hca0, hca⟩ ↦ by
        obtain ⟨num, den, hden, hfrac⟩ := IsFractionRing.div_surjective (A := 𝒪[E]) e
        have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
        have hdenE : (den : E) ≠ 0 := fun h ↦ hden0 (Subtype.ext h)
        refine ⟨den * ca, mul_ne_zero hden0 hca0, ?_⟩
        have h1 : ((den * ca : 𝒪[E]) : E) • (e • a) = num • ((ca : E) • a) := by
          rw [smul_smul, ← algebraMap_smul E num, smul_smul, ← hfrac, Subring.coe_mul]
          congr 1; change (den : E) * (ca : E) * ((num : E) / (den : E)) = (num : E) * (ca : E)
          field_simp [hdenE]
        rw [h1]; exact N.smul_mem num hca) hz
  choose cf hcf0 hcf_mem using hclear
  let c : 𝒪[E] := ∏ z ∈ sM.attach, cf z.1 z.2
  refine ⟨c, Finset.prod_ne_zero_iff.mpr fun z _ ↦ hcf0 z.1 z.2, fun x hx ↦ ?_⟩
  rw [← hsM] at hx
  refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [smul_add]; exact N.add_mem ha hb)
    (fun r a _ ha ↦ by
      have h1 : (c : E) • (r • a) = r • ((c : E) • a) := smul_comm (c : E) r a
      rw [h1]; exact N.smul_mem r ha) hx
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun z : {z // z ∈ sM} ↦ cf z.1 z.2)
    (Finset.mem_attach sM ⟨a, ha⟩)
  have hq' : c = cf a ha * q := hq
  rw [hq', Subring.coe_mul, mul_comm, mul_smul]
  have hsm : (q : E) • ((cf a ha : E) • a) = q • ((cf a ha : E) • a) := algebraMap_smul E q _
  rw [hsm]; exact N.smul_mem q (hcf_mem a ha)

/-! ### Part 2: Matrix Orders over `𝒪_D`, Left-Principality, and Conjugacy of Maximal Orders -/

section MatrixLocalDivisionOrder

variable {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]

/-- Left-principality of every left ideal of `localDivisionOrder E D`. -/
theorem isPrincipalIdealRing_localDivisionOrder :
    IsPrincipalIdealRing (localDivisionOrder E D) := by
  classical
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : ∃ x ∈ I, x ≠ (0 : localDivisionOrder E D)
  · let w : Dˣ → ℤ := fun u ↦
      Multiplicative.toAdd (TauCeti.normalizedValuation E (reducedNormUnits E D u))
    have hw_nonneg : ∀ (x : localDivisionOrder E D) (hx : x.1 ≠ 0),
        0 ≤ w (Units.mk0 x.1 hx) := fun x hx ↦ by
      have hval : ValuativeRel.valuation E ((reducedNormUnits E D (Units.mk0 x.1 hx) : Eˣ) : E) ≤
          ValuativeRel.valuation E ((1 : Eˣ) : E) := by
        rw [Units.val_one, map_one, val_reducedNormUnits]
        exact (Valuation.mem_integer_iff _ _).mp
          ((mem_localDivisionOrder_iff_reducedNorm_mem x.1).mp x.2)
      simpa [w] using (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le 1
        (reducedNormUnits E D (Units.mk0 x.1 hx))).mpr hval
    have hex : ∃ n : ℕ, ∃ x ∈ I, ∃ hx : x.1 ≠ 0, w (Units.mk0 x.1 hx) = n := by
      obtain ⟨x, hxI, hx0⟩ := hI
      have hxD : x.1 ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
      exact ⟨(w (Units.mk0 x.1 hxD)).toNat, x, hxI, hxD,
        (Int.toNat_of_nonneg (hw_nonneg x hxD)).symm⟩
    obtain ⟨x₀, hx₀I, hx₀D, hx₀w⟩ := Nat.find_spec hex
    refine ⟨⟨x₀, le_antisymm ?_ (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hx₀I)⟩⟩
    intro x hxI
    rw [Submodule.mem_span_singleton]
    by_cases hxD : x.1 = 0
    · exact ⟨0, Subtype.ext (by simp [hxD])⟩
    · have hle : (Nat.find hex : ℤ) ≤ w (Units.mk0 x.1 hxD) := by
        have h1 : Nat.find hex ≤ (w (Units.mk0 x.1 hxD)).toNat :=
          Nat.find_min' hex ⟨x, hxI, hxD, (Int.toNat_of_nonneg (hw_nonneg x hxD)).symm⟩
        have h2 := Int.toNat_of_nonneg (hw_nonneg x hxD)
        omega
      let qD : Dˣ := Units.mk0 x.1 hxD * (Units.mk0 x₀.1 hx₀D)⁻¹
      have hqw : 0 ≤ w qD := by
        have hsub : w qD = w (Units.mk0 x.1 hxD) - w (Units.mk0 x₀.1 hx₀D) := by
          simp [w, qD, sub_eq_add_neg]
        omega
      have hq_mem : (qD : D) ∈ localDivisionOrder E D := by
        rw [mem_localDivisionOrder_iff_reducedNorm_mem, ← val_reducedNormUnits E qD,
          Valuation.mem_integer_iff]
        have hval := (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le 1
          (reducedNormUnits E D qD)).mp (by simpa [w] using hqw)
        simpa using hval
      refine ⟨⟨(qD : D), hq_mem⟩, Subtype.ext ?_⟩
      change (x.1 * x₀.1⁻¹) * x₀.1 = x.1
      rw [mul_assoc, inv_mul_cancel₀ hx₀D, mul_one]
  · push Not at hI
    refine ⟨⟨0, le_antisymm (fun x hx ↦ ?_) (by simp)⟩⟩
    rw [hI x hx]; exact zero_mem _

/-- Over a left principal ideal ring `R`, every submodule of `Fin m → R` is generated by `m`
elements. -/
private lemma exists_fin_span_submodule {R : Type*} [Ring R] [IsPrincipalIdealRing R] :
    ∀ (m : ℕ) (M : Submodule R (Fin m → R)),
      ∃ v : Fin m → Fin m → R, (∀ k, v k ∈ M) ∧
        ∀ x ∈ M, ∃ r : Fin m → R, x = ∑ k, r k • v k
  | 0, M => ⟨Fin.elim0, fun k ↦ k.elim0, fun x _ ↦ ⟨Fin.elim0, by ext i; exact i.elim0⟩⟩
  | m + 1, M => by
    let proj : (Fin (m + 1) → R) →ₗ[R] R := LinearMap.proj (Fin.last m)
    let I : Ideal R := M.map proj
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
    have hgI : g ∈ I := hg ▸ Submodule.subset_span (Set.mem_singleton g)
    obtain ⟨x₀, hx₀M, hx₀_last⟩ := Submodule.mem_map.mp hgI
    let initMap : (Fin m → R) →ₗ[R] (Fin (m + 1) → R) :=
      { toFun := fun u ↦ Fin.snoc u 0
        map_add' := fun u v ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        map_smul' := fun r u ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
    let M' : Submodule R (Fin m → R) := M.comap initMap
    obtain ⟨v', hv'M, hv'span⟩ := exists_fin_span_submodule m M'
    refine ⟨Fin.snoc (fun k ↦ initMap (v' k)) x₀, fun k ↦ ?_, fun x hxM ↦ ?_⟩
    · refine Fin.lastCases ?_ ?_ k
      · simpa using hx₀M
      · intro j; rw [Fin.snoc_castSucc]; exact hv'M j
    · have hx_last : x (Fin.last m) ∈ I := Submodule.mem_map_of_mem hxM
      rw [hg, Submodule.mem_span_singleton] at hx_last
      obtain ⟨c, hc⟩ := hx_last
      have hdiff_last : (x - c • x₀) (Fin.last m) = 0 := by
        have h1 : c * x₀ (Fin.last m) = x (Fin.last m) := by
          change c * proj x₀ = x (Fin.last m); rw [hx₀_last]; exact hc
        simp [h1]
      let u : Fin m → R := Fin.init (x - c • x₀)
      have hu_eq : initMap u = x - c • x₀ := by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [initMap, hdiff_last]
        · intro j; simp [initMap, u, Fin.init]
      have huM' : u ∈ M' := by
        change initMap u ∈ M; rw [hu_eq]; exact M.sub_mem hxM (M.smul_mem c hx₀M)
      obtain ⟨r', hr'⟩ := hv'span u huM'
      refine ⟨Fin.snoc r' c, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hsum : ∑ i : Fin m, r' i • initMap (v' i) = initMap u := by
        rw [hr', map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul initMap _ _).symm
      rw [hsum, hu_eq, sub_add_cancel]

variable (E D) in
/-- The standard matrix `𝒪[E]`-order `M_m(𝒪_D) ⊆ M_m(D)`. -/
noncomputable def matrixLocalDivisionOrder (m : ℕ) :
    Subalgebra 𝒪[E] (Matrix (Fin m) (Fin m) D) where
  carrier := {M | ∀ i j, M i j ∈ localDivisionOrder E D}
  mul_mem' {A B} hA hB i j := by
    change (∑ k, A i k * B k j) ∈ localDivisionOrder E D
    exact sum_mem fun k _ ↦ (localDivisionOrder E D).mul_mem (hA i k) (hB k j)
  one_mem' i j := by
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  add_mem' {A B} hA hB i j := (localDivisionOrder E D).add_mem (hA i j) (hB i j)
  zero_mem' _ _ := zero_mem _
  algebraMap_mem' r i j := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
    by_cases h : i = j
    · subst h; simp [Algebra.smul_def]
    · simp [Matrix.one_apply_ne h]

/-- Entrywise membership characterization of `matrixLocalDivisionOrder E D m`. -/
theorem mem_matrixLocalDivisionOrder_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) D) :
    M ∈ matrixLocalDivisionOrder E D m ↔ ∀ i j, M i j ∈ localDivisionOrder E D := by rfl

variable (E D) in
/-- `matrixLocalDivisionOrder E D m` is an `𝒪[E]`-order in `M_m(D)`. -/
theorem isOrder_matrixLocalDivisionOrder (m : ℕ) :
    IsOrder E (matrixLocalDivisionOrder E D m) := by
  have hO := isOrder_localDivisionOrder E D
  rw [isOrder_iff] at hO ⊢
  refine ⟨?_, ?_⟩
  · let e : matrixLocalDivisionOrder E D m ≃ₗ[𝒪[E]]
        (Fin m → Fin m → localDivisionOrder E D) :=
      { toFun := fun M i j ↦ ⟨M.1 i j, M.2 i j⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f i j).1, fun i j ↦ (f i j).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have _ : Module.Finite 𝒪[E] (localDivisionOrder E D) := hO.1
    exact Module.Finite.equiv e.symm
  · rw [eq_top_iff]; intro M _
    have hM : M = ∑ i : Fin m, ∑ j : Fin m, Matrix.single i j (M i j) := by
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a]
      · rw [Matrix.sum_apply, Finset.sum_eq_single b]
        · simp [Matrix.single]
        · intro c _ hcb; simp [Matrix.single, hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro c _ hca
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun d _ ↦ by simp [Matrix.single, hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hM]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    have hspanD : M i j ∈ Submodule.span E (localDivisionOrder E D : Set D) := by
      rw [hO.2]; trivial
    refine Submodule.span_induction
      (fun d hd ↦ Submodule.subset_span (fun a b ↦ by
        by_cases h : i = a ∧ j = b
        · rcases h with ⟨rfl, rfl⟩; simpa [Matrix.single] using hd
        · simp [Matrix.single, h]))
      (by simp)
      (fun a b _ _ ha hb ↦ by rw [Matrix.single_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by
        have hsm : Matrix.single i j (c • a) = c • Matrix.single i j a := by
          ext r s; by_cases h : i = r ∧ j = s <;> simp [Matrix.single, h]
        rw [hsm]; exact Submodule.smul_mem _ c ha) hspanD

variable (E D) in
/-- `matrixLocalDivisionOrder E D m` is a maximal `𝒪[E]`-order in `M_m(D)`. -/
theorem isMaximalOrder_matrixLocalDivisionOrder (m : ℕ) :
    IsMaximalOrder E (matrixLocalDivisionOrder E D m) := by
  rw [isMaximalOrder_iff_maximal]
  refine ⟨isOrder_matrixLocalDivisionOrder E D m, fun Γ hΓ hle M hM i j ↦ ?_⟩
  have hsingle : ∀ (a b : Fin m), Matrix.single a b (1 : D) ∈ Γ := fun a b ↦
    hle (fun r s ↦ by
      by_cases h : a = r ∧ b = s
      · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single]
      · simp [Matrix.single, h])
  have hprod : Matrix.single i i (M i j) ∈ Γ := by
    have heq : Matrix.single i i (M i j) =
        Matrix.single i i (1 : D) * M * Matrix.single j i (1 : D) := by
      ext a b
      by_cases ha : i = a <;> by_cases hb : i = b
      · subst ha hb
        rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, one_mul, mul_one,
          Matrix.single_apply_same]
      · simp [Matrix.single, hb, Matrix.mul_apply]
      · simp [Matrix.single, ha, Matrix.mul_apply]
      · simp [Matrix.single, hb, Matrix.mul_apply]
    rw [heq]
    exact Γ.mul_mem (Γ.mul_mem (hsingle i i) hM) (hsingle j i)
  have hint : IsIntegral 𝒪[E] (Matrix.single i i (M i j)) := hΓ.isIntegral hprod
  rw [mem_localDivisionOrder_iff_isIntegral]
  obtain ⟨p, hp_mon, hp_eval⟩ := hint
  refine ⟨p, hp_mon, ?_⟩
  have hpow : ∀ n : ℕ, (Matrix.single i i (M i j) ^ n) i i = (M i j) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', Matrix.single_mul_apply_same, ih]
  have heval_ii : (Polynomial.aeval (Matrix.single i i (M i j)) p) i i =
      Polynomial.aeval (M i j) p := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((p.coeff k : E) • (Matrix.single i i (M i j) ^ k)) i i = (p.coeff k : E) • (M i j) ^ k
    rw [Matrix.smul_apply, hpow k]
  rw [← Polynomial.aeval_def, ← heval_ii, Polynomial.aeval_def, hp_eval, Matrix.zero_apply]

/-- Every left ideal of `matrixLocalDivisionOrder E D m` is principal (`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_matrixLocalDivisionOrder (m : ℕ) [NeZero m] :
    IsPrincipalIdealRing (matrixLocalDivisionOrder E D m) := by
  have _ : IsPrincipalIdealRing (localDivisionOrder E D) :=
    isPrincipalIdealRing_localDivisionOrder
  let R := localDivisionOrder E D
  let ringEquiv : Matrix (Fin m) (Fin m) R ≃+* matrixLocalDivisionOrder E D m :=
    { toFun := fun A ↦ ⟨Matrix.of fun i j ↦ (A i j).1, fun i j ↦ (A i j).2⟩
      invFun := fun A ↦ Matrix.of fun i j ↦ ⟨A.1 i j, A.2 i j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun A B ↦ Subtype.ext (by
        ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]
        exact (map_sum (localDivisionOrder E D).val _ _).trans rfl)
      map_add' := fun _ _ ↦ rfl }
  refine ⟨fun I ↦ ?_⟩
  let rowMat : (Fin m → R) → Matrix (Fin m) (Fin m) R :=
    fun v ↦ Matrix.of fun i j ↦ if i = 0 then v j else 0
  let M : Submodule R (Fin m → R) :=
    { carrier := {v | ringEquiv (rowMat v) ∈ I}
      add_mem' := fun {u v} hu hv ↦ by
        have hadd : rowMat (u + v) = rowMat u + rowMat v := by
          ext i j; by_cases hi : i = 0 <;> simp [rowMat, hi]
        change ringEquiv (rowMat (u + v)) ∈ I; rw [hadd, ringEquiv.map_add]; exact I.add_mem hu hv
      zero_mem' := by
        have h0 : rowMat 0 = 0 := by ext i j; by_cases hi : i = 0 <;> simp [rowMat, hi]
        change ringEquiv (rowMat 0) ∈ I; rw [h0, ringEquiv.map_zero]; exact I.zero_mem
      smul_mem' := fun r {v} hv ↦ by
        have hsm : rowMat (fun j ↦ r * v j) = Matrix.single 0 0 r * rowMat v := by
          ext i j; by_cases hi : i = 0
          · subst hi; rw [Matrix.single_mul_apply_same]; simp [rowMat]
          · simp [rowMat, hi, Matrix.mul_apply, Matrix.single, Ne.symm hi]
        change ringEquiv (rowMat (fun j ↦ r * v j)) ∈ I; rw [hsm, ringEquiv.map_mul]
        exact I.mul_mem_left _ hv }
  have hrow_mem : ∀ X : Matrix (Fin m) (Fin m) R,
      ringEquiv X ∈ I ↔ ∀ i, X i ∈ M := fun X ↦ by
    refine ⟨fun hX i ↦ ?_, fun hall ↦ ?_⟩
    · have heq : rowMat (X i) = Matrix.single 0 i (1 : R) * X := by
        ext a b; by_cases ha : a = 0
        · subst ha; rw [Matrix.single_mul_apply_same, one_mul]; simp [rowMat]
        · simp [rowMat, ha, Matrix.mul_apply, Matrix.single, Ne.symm ha]
      change ringEquiv (rowMat (X i)) ∈ I; rw [heq, ringEquiv.map_mul]; exact I.mul_mem_left _ hX
    · have heq : X = ∑ i : Fin m, Matrix.single i 0 (1 : R) * rowMat (X i) := by
        ext a b
        rw [Matrix.sum_apply, Finset.sum_eq_single a]
        · rw [Matrix.single_mul_apply_same, one_mul]; simp [rowMat]
        · intro k _ hka
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun t _ ↦ by simp [Matrix.single, hka]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [heq]
      change ringEquiv.toAddMonoidHom (∑ i : Fin m, Matrix.single i 0 (1 : R) * rowMat (X i)) ∈ I
      rw [map_sum]
      exact Submodule.sum_mem I fun i _ ↦ by
        change ringEquiv (Matrix.single i 0 1 * rowMat (X i)) ∈ I
        rw [ringEquiv.map_mul]; exact I.mul_mem_left _ (hall i)
  obtain ⟨v, hvM, hv_span⟩ := exists_fin_span_submodule m M
  let A : Matrix (Fin m) (Fin m) R := Matrix.of v
  have hAI : ringEquiv A ∈ I := (hrow_mem A).mpr hvM
  refine ⟨⟨ringEquiv A, le_antisymm ?_ (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hAI)⟩⟩
  intro X hXI
  have hrows : ∀ i, (ringEquiv.symm X) i ∈ M :=
    (hrow_mem (ringEquiv.symm X)).mp (by simpa using hXI)
  choose r hr using fun i ↦ hv_span ((ringEquiv.symm X) i) (hrows i)
  let B : Matrix (Fin m) (Fin m) R := Matrix.of r
  have hBA : B * A = ringEquiv.symm X := Matrix.ext fun i j ↦ by
    have h1 := congrFun (hr i) j
    change ∑ k, r i k * v k j = ringEquiv.symm X i j
    simpa [Finset.sum_apply] using h1.symm
  rw [Submodule.mem_span_singleton]
  exact ⟨ringEquiv B, by change ringEquiv B * ringEquiv A = X; rw [← ringEquiv.map_mul, hBA]; simp⟩

/-- **Conjugacy of maximal orders in `M_m(D)`**: every maximal `𝒪[E]`-order in `M_m(D)` is
conjugate by a unit `g : (M_m(D))ˣ` to `matrixLocalDivisionOrder E D m`. -/
theorem exists_maximalOrder_conj_matrixLocalDivisionOrder {m : ℕ} [NeZero m]
    {Λ : Subalgebra 𝒪[E] (Matrix (Fin m) (Fin m) D)} (hΛ : IsMaximalOrder E Λ) :
    ∃ g : (Matrix (Fin m) (Fin m) D)ˣ,
      Subalgebra.map ((PaperLib.Units.conjAlgEquiv E g).restrictScalars 𝒪[E]).toAlgHom Λ =
        matrixLocalDivisionOrder E D m := by
  classical
  let Γ := matrixLocalDivisionOrder E D m
  have hΓ_ord : IsOrder E Γ := isOrder_matrixLocalDivisionOrder E D m
  have hΛ_ord : IsOrder E Λ := hΛ.isOrder
  have _ : Module.Finite 𝒪[E] Γ := hΓ_ord.finite
  have _ : Module.Finite 𝒪[E] Λ := hΛ_ord.finite
  let L : Submodule 𝒪[E] (Matrix (Fin m) (Fin m) D) :=
    Submodule.span 𝒪[E] {z | ∃ y ∈ Γ, ∃ x ∈ Λ, z = y * x}
  have hL_fg : L.FG := by
    obtain ⟨sΓ, hsΓ⟩ := Module.Finite.fg_top (R := 𝒪[E]) (M := Γ)
    obtain ⟨sΛ, hsΛ⟩ := Module.Finite.fg_top (R := 𝒪[E]) (M := Λ)
    let sProd : Finset (Matrix (Fin m) (Fin m) D) :=
      sΓ.biUnion fun a ↦ sΛ.image fun b ↦ a.1 * b.1
    refine ⟨sProd, le_antisymm ?_ ?_⟩
    · refine Submodule.span_le.mpr ?_
      intro z hz
      simp only [Finset.mem_coe, sProd, Finset.mem_biUnion, Finset.mem_image] at hz
      rcases hz with ⟨a, _, b, _, rfl⟩
      exact Submodule.subset_span ⟨a.1, a.2, b.1, b.2, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro z ⟨y, hy, x, hx, rfl⟩
      have hy' : (⟨y, hy⟩ : Γ) ∈ Submodule.span 𝒪[E] (sΓ : Set Γ) := by rw [hsΓ]; trivial
      have hx' : (⟨x, hx⟩ : Λ) ∈ Submodule.span 𝒪[E] (sΛ : Set Λ) := by rw [hsΛ]; trivial
      have h1 : ∀ a ∈ Submodule.span 𝒪[E] (sΓ : Set Γ),
          a.1 * x ∈ Submodule.span 𝒪[E] (sProd : Set (Matrix (Fin m) (Fin m) D)) := fun a ha ↦ by
        refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by
            change (u.1 + v.1) * x ∈ _; rw [add_mul]; exact add_mem hu hv)
          (fun r u _ hu ↦ by
            change (r • u.1) * x ∈ _; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) ha
        exact Submodule.span_induction
          (p := fun w _ ↦ b.1 * w.1 ∈ Submodule.span 𝒪[E] (sProd : Set (Matrix (Fin m) (Fin m) D)))
          (fun c hc ↦ Submodule.subset_span (by
            simp only [Finset.mem_coe, sProd, Finset.mem_biUnion, Finset.mem_image]
            exact ⟨b, hb, c, hc, rfl⟩))
          (by simp)
          (fun u v _ _ hu hv ↦ by
            change b.1 * (u.1 + v.1) ∈ _; rw [mul_add]; exact add_mem hu hv)
          (fun r u _ hu ↦ by
            change b.1 * (r • u.1) ∈ _; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hx'
      exact h1 ⟨y, hy⟩ hy'
  obtain ⟨c, hc0, hcL⟩ := exists_nonzero_smul_le_of_fg_of_span_eq_top
    (M := L) (N := Subalgebra.toSubmodule Γ) hL_fg hΓ_ord.span_eq_top
  let I : Ideal Γ :=
    { carrier := {w : Γ | ∃ z ∈ L, w.1 = (c : E) • z}
      add_mem' := fun {a b} ⟨za, hza, ha⟩ ⟨zb, hzb, hb⟩ ↦
        ⟨za + zb, L.add_mem hza hzb, by change a.1 + b.1 = _; rw [ha, hb, smul_add]⟩
      zero_mem' := ⟨0, L.zero_mem, by simp⟩
      smul_mem' := fun r {a} ⟨za, hza, ha⟩ ↦ by
        have hmul : r.1 * za ∈ L := by
          refine Submodule.span_induction
            (fun _ ⟨y, hy, x, hx, h⟩ ↦ Submodule.subset_span
              ⟨r.1 * y, Γ.mul_mem r.2 hy, x, hx, by rw [h, mul_assoc]⟩)
            (by simp) (fun u v _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)
            (fun s u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ s hu) hza
        exact ⟨r.1 * za, hmul, by change r.1 * a.1 = _; rw [ha, mul_smul_comm]⟩ }
  have _ : IsPrincipalIdealRing Γ := isPrincipalIdealRing_matrixLocalDivisionOrder m
  obtain ⟨g₀, hg₀⟩ := IsPrincipalIdealRing.principal I
  have hg₀I : g₀ ∈ I := hg₀ ▸ Submodule.subset_span (Set.mem_singleton g₀)
  obtain ⟨zg₀, hzg₀L, hg₀_eq⟩ := hg₀I
  have hc1I : (⟨(c : E) • 1, hcL 1 (Submodule.subset_span ⟨1, Γ.one_mem, 1, Λ.one_mem, by simp⟩)⟩ :
      Γ) ∈ I := ⟨1, Submodule.subset_span ⟨1, Γ.one_mem, 1, Λ.one_mem, by simp⟩, rfl⟩
  rw [hg₀, Submodule.mem_span_singleton] at hc1I
  obtain ⟨r₁, hr₁⟩ := hc1I
  have hcE : (c : E) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
  have hinv_left : ((c : E)⁻¹ • r₁.1) * g₀.1 = 1 := by
    have h1 : r₁.1 * g₀.1 = (c : E) • 1 := congrArg Subtype.val hr₁
    rw [smul_mul_assoc, h1, smul_smul, inv_mul_cancel₀ hcE, one_smul]
  have hg₀_unit : IsUnit g₀.1 := by
    let b := (c : E)⁻¹ • r₁.1
    have hbg : b * g₀.1 = 1 := hinv_left
    have hsurj : Function.Surjective (LinearMap.mulRight E g₀.1) := fun w ↦
      ⟨w * b, by change (w * b) * g₀.1 = w; rw [mul_assoc, hbg, mul_one]⟩
    have hinj : Function.Injective (LinearMap.mulRight E g₀.1) :=
      (LinearMap.injective_iff_surjective (f := LinearMap.mulRight E g₀.1)).mpr hsurj
    have hgb : g₀.1 * b = 1 := hinj (by
      change (g₀.1 * b) * g₀.1 = 1 * g₀.1; rw [mul_assoc, hbg, mul_one, one_mul])
    exact ⟨⟨g₀.1, b, hgb, hbg⟩, rfl⟩
  obtain ⟨g, hg⟩ := hg₀_unit
  refine ⟨g, ?_⟩
  have hle_conj :
      Subalgebra.map ((PaperLib.Units.conjAlgEquiv E g).restrictScalars 𝒪[E]).toAlgHom Λ ≤
        Γ := by
    rintro _ ⟨x, hxΛ, rfl⟩
    have hzgx : zg₀ * x ∈ L := by
      refine Submodule.span_induction
        (fun _ ⟨y, hy, w, hw, h⟩ ↦ Submodule.subset_span
          ⟨y, hy, w * x, Λ.mul_mem hw hxΛ, by rw [h, mul_assoc]⟩)
        (by simp) (fun u v _ _ hu hv ↦ by rw [add_mul]; exact add_mem hu hv)
        (fun s u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ s hu) hzg₀L
    have hgx_eq : g₀.1 * x = (c : E) • (zg₀ * x) := by rw [hg₀_eq, smul_mul_assoc]
    have hgxI : (⟨g₀.1 * x, hgx_eq ▸ hcL (zg₀ * x) hzgx⟩ : Γ) ∈ I := ⟨zg₀ * x, hzgx, hgx_eq⟩
    rw [hg₀, Submodule.mem_span_singleton] at hgxI
    obtain ⟨y, hy⟩ := hgxI
    have hy1 : y.1 * g₀.1 = g₀.1 * x := congrArg Subtype.val hy
    change PaperLib.Units.conjAlgEquiv E g x ∈ Γ
    rw [PaperLib.Units.conjAlgEquiv_apply, hg, ← hy1, mul_assoc, ← hg, Units.mul_inv, mul_one]
    exact y.2
  have hmax_conj : IsMaximalOrder E
      (Subalgebra.map ((PaperLib.Units.conjAlgEquiv E g).restrictScalars 𝒪[E]).toAlgHom Λ) :=
    PaperLib.IntegralOrder.IsMaximalOrder.map_algEquiv hΛ (PaperLib.Units.conjAlgEquiv E g)
  exact (isMaximalOrder_iff_maximal.mp hmax_conj).eq_of_le hΓ_ord hle_conj

end MatrixLocalDivisionOrder

section LocalCentralSimpleMaximalOrder

/-- **Wedderburn structure + maximal order transfer**: every finite-dimensional central simple
`E`-algebra `A` is `E`-isomorphic to `M_m(D)` for a central division `E`-algebra `D`, and the image
of `M_m(𝒪_D)` is a maximal `𝒪[E]`-order in `A`. -/
theorem exists_wedderburn_matrix_localDivisionOrder
    (E : Type u) (A : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A] :
    ∃ (m : ℕ) (_ : NeZero m) (D : Type v) (_ : DivisionRing D) (_ : Algebra E D)
      (_ : Algebra.IsCentral E D) (_ : FiniteDimensional E D)
      (Φ : A ≃ₐ[E] Matrix (Fin m) (Fin m) D),
      IsMaximalOrder E
        (Subalgebra.map ((Φ.symm).restrictScalars 𝒪[E]).toAlgHom
          (matrixLocalDivisionOrder E D m)) := by
  have _ : IsArtinianRing A := IsArtinianRing.of_finite E A
  obtain ⟨m, hm, D, _, _, ⟨Φ⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing E A
  have _ : FiniteDimensional E (Matrix (Fin m) (Fin m) D) :=
    FiniteDimensional.of_injective Φ.symm.toLinearMap Φ.symm.injective
  have _ : FiniteDimensional E D := by
    let emb : D →ₗ[E] Matrix (Fin m) (Fin m) D :=
      { toFun := fun d ↦ Matrix.single 0 0 d
        map_add' := fun _ _ ↦ Matrix.single_add _ _ _ _
        map_smul' := fun c a ↦ by
          ext r s; by_cases h : (0 : Fin m) = r ∧ (0 : Fin m) = s <;> simp [Matrix.single, h] }
    exact FiniteDimensional.of_injective emb (fun a b hab ↦ by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) D ↦ M 0 0) hab
      simpa [emb, Matrix.single] using h)
  have _ : Algebra.IsCentral E D := by
    refine ⟨fun d hd ↦ ?_⟩
    have hZ : Matrix.scalar (Fin m) d ∈ Subalgebra.center E (Matrix (Fin m) (Fin m) D) := by
      rw [Subalgebra.mem_center_iff]; intro M; ext i j
      simp only [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · simp [Subalgebra.mem_center_iff.mp hd (M i j)]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hZ_A : Φ.symm (Matrix.scalar (Fin m) d) ∈ Subalgebra.center E A := by
      rw [Subalgebra.mem_center_iff]; intro a
      apply Φ.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      exact Subalgebra.mem_center_iff.mp hZ (Φ a)
    obtain ⟨c, hc⟩ := Algebra.IsCentral.out hZ_A
    refine ⟨c, ?_⟩
    have h1 := congrArg (fun M : Matrix (Fin m) (Fin m) D ↦ M 0 0)
      (by simpa using congrArg Φ hc)
    simpa [Matrix.scalar_apply, Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one] using h1
  exact ⟨m, hm, D, inferInstance, inferInstance, inferInstance, inferInstance, Φ,
    PaperLib.IntegralOrder.IsMaximalOrder.map_algEquiv
      (isMaximalOrder_matrixLocalDivisionOrder E D m) Φ.symm⟩

/-- **Conjugacy of maximal orders in a local central simple algebra**: any two maximal `𝒪[E]`-orders
in a finite-dimensional central simple `E`-algebra `A` are conjugate by a unit `g : Aˣ`. -/
theorem exists_conj_of_isMaximalOrder
    {E : Type u} {A : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A]
    {Λ₁ Λ₂ : Subalgebra 𝒪[E] A} (h₁ : IsMaximalOrder E Λ₁) (h₂ : IsMaximalOrder E Λ₂) :
    ∃ g : Aˣ,
      Subalgebra.map
        ((PaperLib.Units.conjAlgEquiv E g).restrictScalars 𝒪[E]).toAlgHom Λ₁ = Λ₂ := by
  obtain ⟨m, _, D, _, _, _, _, Φ, _⟩ := exists_wedderburn_matrix_localDivisionOrder E A
  obtain ⟨g₁, hg₁⟩ := exists_maximalOrder_conj_matrixLocalDivisionOrder
    (PaperLib.IntegralOrder.IsMaximalOrder.map_algEquiv h₁ Φ)
  obtain ⟨g₂, hg₂⟩ := exists_maximalOrder_conj_matrixLocalDivisionOrder
    (PaperLib.IntegralOrder.IsMaximalOrder.map_algEquiv h₂ Φ)
  let gM : (Matrix (Fin m) (Fin m) D)ˣ := g₂⁻¹ * g₁
  let g : Aˣ := Units.map Φ.symm.toMonoidHom gM
  refine ⟨g, ?_⟩
  have hconj_eq : ∀ x : A, PaperLib.Units.conjAlgEquiv E g x =
      Φ.symm (PaperLib.Units.conjAlgEquiv E g₂⁻¹
        (PaperLib.Units.conjAlgEquiv E g₁ (Φ x))) := fun x ↦ by
    apply Φ.injective
    simp [g, gM, PaperLib.Units.conjAlgEquiv_apply, mul_assoc]
  ext y; constructor
  · rintro ⟨x, hx₁, rfl⟩
    change PaperLib.Units.conjAlgEquiv E g x ∈ Λ₂
    rw [hconj_eq]
    have h1 : PaperLib.Units.conjAlgEquiv E g₁ (Φ x) ∈ matrixLocalDivisionOrder E D m := by
      rw [← hg₁]; exact ⟨Φ x, ⟨x, hx₁, rfl⟩, rfl⟩
    rw [← hg₂] at h1
    rcases h1 with ⟨_, ⟨z, hz₂, rfl⟩, hz_eq⟩
    have hz_eq' :
        Φ.symm (PaperLib.Units.conjAlgEquiv E g₂⁻¹ (PaperLib.Units.conjAlgEquiv E g₁ (Φ x))) =
          z := by
      apply Φ.injective
      rw [AlgEquiv.apply_symm_apply, ← hz_eq]
      simp [PaperLib.Units.conjAlgEquiv_apply, mul_assoc]
    rwa [hz_eq']
  · intro hy₂
    have h2 : PaperLib.Units.conjAlgEquiv E g₂ (Φ y) ∈ matrixLocalDivisionOrder E D m := by
      rw [← hg₂]; exact ⟨Φ y, ⟨y, hy₂, rfl⟩, rfl⟩
    rw [← hg₁] at h2
    rcases h2 with ⟨_, ⟨x, hx₁, rfl⟩, hx_eq⟩
    refine ⟨x, hx₁, ?_⟩
    have hx_eq' :
        PaperLib.Units.conjAlgEquiv E g₁ (Φ x) = PaperLib.Units.conjAlgEquiv E g₂ (Φ y) :=
      hx_eq
    change PaperLib.Units.conjAlgEquiv E g x = y
    rw [hconj_eq, hx_eq']
    apply Φ.injective
    rw [AlgEquiv.apply_symm_apply]
    simp [PaperLib.Units.conjAlgEquiv_apply, mul_assoc]

/-- Every maximal `𝒪[E]`-order `Λ` in a finite-dimensional central simple `E`-algebra `A` can be
mapped onto `matrixLocalDivisionOrder E D m` by an `E`-algebra equivalence `A ≃ₐ[E] M_m(D)`. -/
private lemma exists_algEquiv_matrixLocalDivisionOrder_of_isMaximalOrder
    {E : Type u} {A : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A]
    {Λ : Subalgebra 𝒪[E] A} (hΛ : IsMaximalOrder E Λ) :
    ∃ (m : ℕ) (_ : NeZero m) (D : Type v) (_ : DivisionRing D) (_ : Algebra E D)
      (_ : Algebra.IsCentral E D) (_ : FiniteDimensional E D)
      (ψ : A ≃ₐ[E] Matrix (Fin m) (Fin m) D),
      Subalgebra.map (ψ.restrictScalars 𝒪[E]).toAlgHom Λ =
        matrixLocalDivisionOrder E D m := by
  obtain ⟨m, hm, D, _, _, _, _, Φ, hM⟩ := exists_wedderburn_matrix_localDivisionOrder E A
  obtain ⟨g, hg⟩ := exists_conj_of_isMaximalOrder hΛ hM
  let ψ : A ≃ₐ[E] Matrix (Fin m) (Fin m) D := (PaperLib.Units.conjAlgEquiv E g).trans Φ
  refine ⟨m, hm, D, inferInstance, inferInstance, inferInstance, inferInstance, ψ, ?_⟩
  ext M; constructor
  · rintro ⟨x, hx, rfl⟩
    have hgx : PaperLib.Units.conjAlgEquiv E g x ∈
        Subalgebra.map ((Φ.symm).restrictScalars 𝒪[E]).toAlgHom
          (matrixLocalDivisionOrder E D m) := hg ▸ ⟨x, hx, rfl⟩
    rcases hgx with ⟨N, hN, hN_eq⟩
    change Φ (PaperLib.Units.conjAlgEquiv E g x) ∈ matrixLocalDivisionOrder E D m
    have hN_eq' : Φ.symm N = PaperLib.Units.conjAlgEquiv E g x := hN_eq
    rw [← hN_eq', AlgEquiv.apply_symm_apply]; exact hN
  · intro hM'
    have h1 : Φ.symm M ∈
        Subalgebra.map ((PaperLib.Units.conjAlgEquiv E g).restrictScalars 𝒪[E]).toAlgHom Λ :=
      hg.symm ▸ ⟨M, hM', rfl⟩
    rcases h1 with ⟨x, hx, hx_eq⟩
    refine ⟨x, hx, ?_⟩
    change Φ (PaperLib.Units.conjAlgEquiv E g x) = M
    have hx_eq' : PaperLib.Units.conjAlgEquiv E g x = Φ.symm M := hx_eq
    rw [hx_eq', AlgEquiv.apply_symm_apply]

/-- Every maximal `𝒪[E]`-order `Λ` in a finite-dimensional central simple `E`-algebra `A` is a left
principal ideal ring (`IsPrincipalIdealRing Λ`). -/
theorem isPrincipalIdealRing_of_isMaximalOrder
    {E : Type u} {A : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A]
    {Λ : Subalgebra 𝒪[E] A} (hΛ : IsMaximalOrder E Λ) :
    IsPrincipalIdealRing Λ := by
  obtain ⟨m, _, D, _, _, _, _, ψ, hmap⟩ :=
    exists_algEquiv_matrixLocalDivisionOrder_of_isMaximalOrder hΛ
  let eRing : Λ ≃+* matrixLocalDivisionOrder E D m :=
    { toFun := fun x ↦ ⟨ψ x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨ψ.symm y.1, by
        have hy : y.1 ∈ Subalgebra.map (ψ.restrictScalars 𝒪[E]).toAlgHom Λ := hmap.symm ▸ y.2
        rcases hy with ⟨x, hx, hxy⟩
        have hxy' : ψ x = y.1 := hxy
        have : ψ.symm y.1 = x := ψ.injective (by rw [AlgEquiv.apply_symm_apply, hxy'])
        rwa [this]⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ψ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add ψ x.1 y.1) }
  have _ : IsPrincipalIdealRing (matrixLocalDivisionOrder E D m) :=
    isPrincipalIdealRing_matrixLocalDivisionOrder m
  refine ⟨fun I ↦ ?_⟩
  let J : Ideal (matrixLocalDivisionOrder E D m) :=
    { carrier := {y | eRing.symm y ∈ I}
      add_mem' := fun {a b} ha hb ↦ by
        change eRing.symm (a + b) ∈ I; rw [eRing.symm.map_add]; exact I.add_mem ha hb
      zero_mem' := by change eRing.symm 0 ∈ I; rw [eRing.symm.map_zero]; exact I.zero_mem
      smul_mem' := fun r {y} hy ↦ by
        change eRing.symm (r * y) ∈ I; rw [eRing.symm.map_mul]; exact I.mul_mem_left _ hy }
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
  refine ⟨⟨eRing.symm a, le_antisymm ?_ ?_⟩⟩
  · intro x hxI
    have hxJ : eRing x ∈ J := by change eRing.symm (eRing x) ∈ I; simpa using hxI
    rw [ha, Submodule.mem_span_singleton] at hxJ
    obtain ⟨r, hr⟩ := hxJ
    have hr' : r * a = eRing x := hr
    rw [Submodule.mem_span_singleton]
    refine ⟨eRing.symm r, ?_⟩
    change eRing.symm r * eRing.symm a = x
    rw [← eRing.symm.map_mul, hr', RingEquiv.symm_apply_apply]
  · rw [Submodule.span_singleton_le_iff_mem]
    have haJ : a ∈ J := ha ▸ Submodule.subset_span (Set.mem_singleton a)
    exact haJ

end LocalCentralSimpleMaximalOrder

/-! ### Part 3: Local Principality of Full Left Lattices and Reduced-Norm Unit Surjectivity -/

section LocalPrincipalityAndNormSurjectivity

open scoped TensorProduct

/-- **Local principality of full left lattices**: over a nonarchimedean local field `E`, every full
`𝒪[E]`-lattice `I` in a finite-dimensional central simple `E`-algebra `A` whose left order contains
a maximal `𝒪[E]`-order `Λ` is principal (`I = Λ · α` for some `α : Aˣ`). -/
theorem exists_leftLattice_principal_local
    {E : Type u} {A : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A]
    {Λ : Subalgebra 𝒪[E] A} (hΛ : TauCeti.IntegralOrder.IsMaximalOrder E Λ)
    (I : Submodule 𝒪[E] A) [I.IsFullLattice E] (hI : Λ ≤ I.leftOrder) :
    ∃ α : Aˣ, I = (Subalgebra.toSubmodule Λ).map (LinearMap.mulRight 𝒪[E] (α : A)) := by
  obtain ⟨c, hc0, hc⟩ := exists_nonzero_smul_le_of_fg_of_span_eq_top
    (M := I) (N := Subalgebra.toSubmodule Λ) (Submodule.IsLattice.fg E I) hΛ.isOrder.span_eq_top
  have hcE : (c : E) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
  let J : Ideal Λ :=
    { carrier := {w : Λ | ∃ x ∈ I, w.1 = (c : E) • x}
      add_mem' := fun {a b} ⟨xa, hxa, ha⟩ ⟨xb, hxb, hb⟩ ↦
        ⟨xa + xb, I.add_mem hxa hxb, by change a.1 + b.1 = _; rw [ha, hb, smul_add]⟩
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      smul_mem' := fun r {a} ⟨x, hxI, ha⟩ ↦
        ⟨r.1 * x, (Submodule.mem_leftOrder_iff.mp (hI r.2)) x hxI, by
          change r.1 * a.1 = _; rw [ha, mul_smul_comm]⟩ }
  have _ : IsPrincipalIdealRing Λ := isPrincipalIdealRing_of_isMaximalOrder hΛ
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
  have ha_unit : IsUnit a.1 := by
    have hrange_le : I ≤ (LinearMap.range (LinearMap.mulRight E a.1)).restrictScalars 𝒪[E] := by
      intro x hxI
      have hcxJ : (⟨(c : E) • x, hc x hxI⟩ : Λ) ∈ J := ⟨x, hxI, rfl⟩
      rw [ha, Submodule.mem_span_singleton] at hcxJ
      obtain ⟨r, hr⟩ := hcxJ
      have hr' : r.1 * a.1 = (c : E) • x := congrArg Subtype.val hr
      refine ⟨(c : E)⁻¹ • r.1, ?_⟩
      change ((c : E)⁻¹ • r.1) * a.1 = x
      rw [smul_mul_assoc, hr', smul_smul, inv_mul_cancel₀ hcE, one_smul]
    have hrange_top : LinearMap.range (LinearMap.mulRight E a.1) = ⊤ := by
      rw [eq_top_iff, ← Submodule.IsFullLattice.span_eq_top (A := E) (M := I)]
      exact Submodule.span_le.mpr hrange_le
    have hsurj : Function.Surjective (LinearMap.mulRight E a.1) :=
      LinearMap.range_eq_top.mp hrange_top
    have hinj : Function.Injective (LinearMap.mulRight E a.1) :=
      (LinearMap.injective_iff_surjective (f := LinearMap.mulRight E a.1)).mpr hsurj
    obtain ⟨b, hb⟩ := hsurj 1
    have hba : b * a.1 = 1 := hb
    have hab : a.1 * b = 1 := hinj (by
      change (a.1 * b) * a.1 = 1 * a.1; rw [mul_assoc, hba, mul_one, one_mul])
    exact ⟨⟨a.1, b, hab, hba⟩, rfl⟩
  obtain ⟨aU, haU⟩ := ha_unit
  let cU : Aˣ := Units.map (algebraMap E A : E →* A) (Units.mk0 (c : E) hcE)
  let α : Aˣ := cU⁻¹ * aU
  have hα_val : (α : A) = (c : E)⁻¹ • a.1 := by
    change ((cU⁻¹ : Aˣ) : A) * (aU : A) = (c : E)⁻¹ • a.1
    rw [haU, Algebra.smul_def]; rfl
  refine ⟨α, le_antisymm ?_ ?_⟩
  · intro x hxI
    have hcxJ : (⟨(c : E) • x, hc x hxI⟩ : Λ) ∈ J := ⟨x, hxI, rfl⟩
    rw [ha, Submodule.mem_span_singleton] at hcxJ
    obtain ⟨r, hr⟩ := hcxJ
    have hr' : r.1 * a.1 = (c : E) • x := congrArg Subtype.val hr
    refine ⟨r.1, r.2, ?_⟩
    change r.1 * (α : A) = x
    rw [hα_val, mul_smul_comm, hr', smul_smul, inv_mul_cancel₀ hcE, one_smul]
  · rintro _ ⟨r, hrΛ, rfl⟩
    have hraJ : (⟨r, hrΛ⟩ : Λ) * a ∈ J := by
      rw [ha, Submodule.mem_span_singleton]; exact ⟨⟨r, hrΛ⟩, rfl⟩
    obtain ⟨x, hxI, hx_eq⟩ := hraJ
    have hx_eq' : r * a.1 = (c : E) • x := hx_eq
    have heq : LinearMap.mulRight 𝒪[E] (α : A) r = x := by
      change r * (α : A) = x
      rw [hα_val, mul_smul_comm, hx_eq', smul_smul, inv_mul_cancel₀ hcE, one_smul]
    rwa [heq]

/-- For a finite-dimensional central division `E`-algebra `D`, the reduced norm of
`diag(x, 1, ..., 1)` in `M_m(D)` equals `reducedNorm E D x`. -/
theorem reducedNorm_matrix_diag_zero
    {E : Type u} {D : Type v} [Field E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {m : ℕ} [NeZero m] (x : D) :
    reducedNorm E (Matrix (Fin m) (Fin m) D)
      (Matrix.diagonal fun i : Fin m ↦ if i = 0 then x else 1) = reducedNorm E D x := by
  let Ω := SeparableClosure E
  let d := deg E D
  obtain ⟨ΨD⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed E Ω D
  let eProd : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
  let toMat : Matrix (Fin m) (Fin m) D →ₐ[E] Matrix (Fin d × Fin m) (Fin d × Fin m) Ω :=
    { toFun := fun A ↦ Matrix.of fun p q ↦ ΨD (1 ⊗ₜ[E] A p.2 q.2) p.1 q.1
      map_one' := Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ by
        by_cases hij : i = j
        · subst hij
          change ΨD (1 ⊗ₜ[E] (1 : Matrix (Fin m) (Fin m) D) i i) a b =
            (1 : Matrix (Fin d × Fin m) (Fin d × Fin m) Ω) (a, i) (b, i)
          have h1 : (1 : Matrix (Fin m) (Fin m) D) i i = 1 := Matrix.one_apply_eq i
          have htm : ((1 : Ω) ⊗ₜ[E] (1 : D)) = 1 := rfl
          rw [h1, htm, map_one]
          by_cases hab : a = b
          · subst hab; simp
          · simp [Matrix.one_apply_ne, hab]
        · have h0 : (1 : Matrix (Fin m) (Fin m) D) i j = 0 := Matrix.one_apply_ne hij
          simp [Matrix.of_apply, h0, Matrix.one_apply_ne, hij]
      map_mul' := fun A B ↦ Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ by
        simp only [Matrix.of_apply, Matrix.mul_apply, TensorProduct.tmul_sum, map_sum,
          Matrix.sum_apply]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmul : ((1 : Ω) ⊗ₜ[E] (A i k * B k j)) =
            ((1 : Ω) ⊗ₜ[E] A i k) * ((1 : Ω) ⊗ₜ[E] B k j) := by simp
        rw [hmul, map_mul, Matrix.mul_apply]
      map_zero' := by ext ⟨a, i⟩ ⟨b, j⟩; simp
      map_add' := fun A B ↦ by ext ⟨a, i⟩ ⟨b, j⟩; simp [TensorProduct.tmul_add]
      commutes' := fun r ↦ by
        ext ⟨a, i⟩ ⟨b, j⟩
        simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
        by_cases hij : i = j
        · subst hij
          have h1 : (1 : Matrix (Fin m) (Fin m) D) i i = 1 := Matrix.one_apply_eq i
          have htm : ((1 : Ω) ⊗ₜ[E] (r • (1 : D))) =
              algebraMap E Ω r • ((1 : Ω) ⊗ₜ[E] (1 : D)) := by
            rw [TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, smul_one_smul]
          have h1' : ((1 : Ω) ⊗ₜ[E] (1 : D)) = 1 := rfl
          rw [h1, htm, map_smul, h1', map_one, Matrix.smul_apply]
          by_cases hab : a = b
          · subst hab; simp [Algebra.smul_def]
          · simp [Matrix.one_apply_ne, hab]
        · have h0 : (1 : Matrix (Fin m) (Fin m) D) i j = 0 := Matrix.one_apply_ne hij
          simp [h0, Matrix.one_apply_ne, hij] }
  let liftMap : Ω ⊗[E] Matrix (Fin m) (Fin m) D →ₐ[Ω]
      Matrix (Fin d × Fin m) (Fin d × Fin m) Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId Ω _) toMat fun ω A ↦ by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [Algebra.algebraMap_eq_smul_one]
  have hlift_tmul : ∀ (ω : Ω) (A : Matrix (Fin m) (Fin m) D),
      liftMap (ω ⊗ₜ[E] A) = ω • toMat A := fun ω A ↦ by
    change (Algebra.ofId Ω (Matrix (Fin d × Fin m) (Fin d × Fin m) Ω) ω) * toMat A = ω • toMat A
    simp [Algebra.algebraMap_eq_smul_one]
  let singleLin : Fin m → Fin m → (D →ₗ[E] Matrix (Fin m) (Fin m) D) := fun i j ↦
    { toFun := fun y ↦ Matrix.single i j y
      map_add' := fun _ _ ↦ Matrix.single_add _ _ _ _
      map_smul' := fun r y ↦ by
        ext a b; by_cases h : i = a ∧ j = b <;> simp [Matrix.single, h] }
  let invFun : Matrix (Fin d × Fin m) (Fin d × Fin m) Ω → Ω ⊗[E] Matrix (Fin m) (Fin m) D :=
    fun M ↦ ∑ i : Fin m, ∑ j : Fin m,
      (LinearMap.lTensor Ω (singleLin i j)) (ΨD.symm (Matrix.of fun a b ↦ M (a, i) (b, j)))
  have hleft : Function.LeftInverse invFun liftMap := by
    intro t
    refine TensorProduct.inductionOn t (fun ω A ↦ ?_) (fun u v hu hv ↦ ?_)
    · have hA : A = ∑ i : Fin m, ∑ j : Fin m, Matrix.single i j (A i j) := by
        ext r s
        rw [Matrix.sum_apply, Finset.sum_eq_single r]
        · rw [Matrix.sum_apply, Finset.sum_eq_single s]
          · simp [Matrix.single]
          · intro k _ hks; simp [Matrix.single, hks]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        · intro k _ hkr
          rw [Matrix.sum_apply]
          exact Finset.sum_eq_zero fun l _ ↦ by simp [Matrix.single, hkr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hterm : ∀ i j : Fin m,
          (Matrix.of fun a b ↦ liftMap (ω ⊗ₜ[E] A) (a, i) (b, j)) = ΨD (ω ⊗ₜ[E] A i j) := by
        intro i j; ext a b
        have h2 : ω ⊗ₜ[E] A i j = ω • ((1 : Ω) ⊗ₜ[E] A i j) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [Matrix.of_apply, hlift_tmul, Matrix.smul_apply, h2, map_smul, Matrix.smul_apply]
        rfl
      conv_rhs => rw [hA, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hterm i j, AlgEquiv.symm_apply_apply]
      rfl
    · have hadd : invFun (liftMap (u + v)) = invFun (liftMap u) + invFun (liftMap v) := by
        simp only [invFun, map_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hM : (Matrix.of fun a b ↦ (liftMap u + liftMap v) (a, i) (b, j)) =
            (Matrix.of fun a b ↦ liftMap u (a, i) (b, j)) +
            (Matrix.of fun a b ↦ liftMap v (a, i) (b, j)) := rfl
        rw [hM, map_add, map_add]
      rw [hadd, hu, hv]
  have hfin_eq : finrank Ω (Ω ⊗[E] Matrix (Fin m) (Fin m) D) =
      finrank Ω (Matrix (Fin d × Fin m) (Fin d × Fin m) Ω) := by
    have hD : finrank E D = d * d := by
      have hsq : d ^ 2 = finrank E D := deg_sq E D
      rw [sq] at hsq; exact hsq.symm
    have h1 : finrank Ω (Ω ⊗[E] Matrix (Fin m) (Fin m) D) =
        finrank E (Matrix (Fin m) (Fin m) D) := by
      let bE := Module.finBasis E (Matrix (Fin m) (Fin m) D)
      have hbΩ := bE.baseChange Ω
      rw [finrank_eq_card_basis hbΩ, finrank_eq_card_basis bE]
      simp [Fintype.card_fin]
    rw [h1, finrank_matrix, finrank_matrix, hD]
    simp [Fintype.card_fin, Fintype.card_prod]; ring
  have hbij : Function.Bijective liftMap :=
    ⟨hleft.injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hleft.injective⟩
  let Ψ : Ω ⊗[E] Matrix (Fin m) (Fin m) D ≃ₐ[Ω] Matrix (Fin (d * m)) (Fin (d * m)) Ω :=
    (AlgEquiv.ofBijective liftMap hbij).trans (Matrix.reindexAlgEquiv Ω Ω eProd)
  let Dmat : Matrix (Fin m) (Fin m) D := Matrix.diagonal fun i : Fin m ↦ if i = 0 then x else 1
  apply RingHom.injective (algebraMap E Ω)
  rw [algebraMap_reducedNorm_eq_det E Ψ Dmat, algebraMap_reducedNorm_eq_det E ΨD x]
  change ((Matrix.reindex eProd eProd) (liftMap (1 ⊗ₜ[E] Dmat))).det = (ΨD (1 ⊗ₜ[E] x)).det
  rw [Matrix.det_reindex_self]
  have hbd : liftMap (1 ⊗ₜ[E] Dmat) =
      Matrix.blockDiagonal (fun i : Fin m ↦ if i = 0 then ΨD (1 ⊗ₜ[E] x) else 1) :=
    Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ by
      rw [hlift_tmul, one_smul, Matrix.blockDiagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        change ΨD (1 ⊗ₜ[E] Dmat i i) a b = (if i = 0 then ΨD (1 ⊗ₜ[E] x) else 1) a b
        by_cases hi : i = 0
        · simp [Dmat, hi]
        · have h1 : ((1 : Ω) ⊗ₜ[E] (1 : D)) = 1 := rfl
          simp [Dmat, hi, h1]
      · simp [toMat, Dmat, hij]
  rw [hbd, Matrix.det_blockDiagonal, Finset.prod_eq_single (0 : Fin m)]
  · simp
  · intro i _ hi0; simp [hi0]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin m)) h0

/-- **Surjectivity of the reduced norm on units of a local maximal order**: over a nonarchimedean
local field `E`, for any maximal `𝒪[E]`-order `Λ` in a finite-dimensional central simple `E`-algebra
`A` and any unit `u : 𝒪[E]ˣ`, there exists `w : Λˣ` with `reducedNorm E A w = u`. -/
theorem reducedNorm_units_surjective_localMaximalOrder
    {E : Type} {A : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A]
    {Λ : Subalgebra 𝒪[E] A} (hΛ : TauCeti.IntegralOrder.IsMaximalOrder E Λ) (u : 𝒪[E]ˣ) :
    ∃ w : Λˣ, TauCeti.Algebra.reducedNorm E A (w : A) = (u : E) := by
  obtain ⟨m, hm, D, _, _, _, _, ψ, hmap⟩ :=
    exists_algEquiv_matrixLocalDivisionOrder_of_isMaximalOrder hΛ
  let d := deg E D
  have hd_pos : 0 < d := deg_pos E D
  let F : IntermediateField E (SeparableClosure E) :=
    TauCeti.unramifiedExtension E (SeparableClosure E) d
  have _ : FiniteDimensional E F := TauCeti.finiteDimensional_unramifiedExtension E _ d
  let _ := TauCeti.finiteIntermediateFieldValuativeRel E (SeparableClosure E) F
  let _ := TauCeti.finiteIntermediateFieldTopology E (SeparableClosure E) F
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (SeparableClosure E) F
  have _ := TauCeti.finiteIntermediateField_valuativeExtension E (SeparableClosure E) F
  have _ : IsGalois E F := TauCeti.isGalois_unramifiedExtension E _ d
  have _ : IsUnramified E F := TauCeti.isUnramified_unramifiedExtension
  have hfinF : finrank E F = d := TauCeti.finrank_unramifiedExtension hd_pos.ne'
  obtain ⟨_, _, ι, _, _, _, _, _, he_F, _, _, _⟩ :=
    exists_uniformizer_localDivisionOrder E D F hfinF
  let u₀ : TauCeti.unitFiltration E 0 :=
    (TauCeti.unitFiltrationZeroEquivIntegerUnits (K := E)).symm u
  have hu₀_mem : (u₀ : Eˣ) ∈ Subgroup.map (Algebra.normUnits E) (TauCeti.unitFiltration F 0) := by
    rw [TauCeti.map_normUnits_unitFiltration E F 0]; exact u₀.2
  obtain ⟨v₀, hv₀, hv₀_norm⟩ := hu₀_mem
  let w₀ : 𝒪[F]ˣ := TauCeti.unitFiltrationZeroEquivIntegerUnits (K := F) ⟨v₀, hv₀⟩
  have hw₀_coe : ((w₀ : 𝒪[F]) : F) = (v₀ : F) :=
    TauCeti.coe_unitFiltrationZeroEquivIntegerUnits ⟨v₀, hv₀⟩
  have hw₀_norm : Algebra.norm E ((w₀ : 𝒪[F]) : F) = (u : E) := by
    have h1 : ((Algebra.normUnits E v₀ : Eˣ) : E) = ((u₀ : Eˣ) : E) :=
      congrArg (fun x : Eˣ ↦ (x : E)) hv₀_norm
    have h2 : ((u₀ : Eˣ) : E) = ((u : 𝒪[E]) : E) :=
      TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm u
    simpa [hw₀_coe, h2] using h1
  have hι_mem : ∀ z : 𝒪[F], ι (z : F) ∈ localDivisionOrder E D := fun z ↦ (he_F z).1
  let x : D := ι ((w₀ : 𝒪[F]) : F)
  let xInv : D := ι (((w₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F)
  have hxxInv : x * xInv = 1 := by
    rw [← map_mul]; change ι (((w₀ * w₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = 1; simp
  have hxInvx : xInv * x = 1 := by
    rw [← map_mul]; change ι (((w₀⁻¹ * w₀ : 𝒪[F]ˣ) : 𝒪[F]) : F) = 1; simp
  let diagM : D → Matrix (Fin m) (Fin m) D :=
    fun y ↦ Matrix.diagonal fun i : Fin m ↦ if i = 0 then y else 1
  have hdiag_mem : ∀ {y : D}, y ∈ localDivisionOrder E D →
      diagM y ∈ matrixLocalDivisionOrder E D m := fun {y} hy i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [diagM, Matrix.diagonal_apply_eq]
      split_ifs
      · exact hy
      · exact (localDivisionOrder E D).one_mem
    · simp [diagM, Matrix.diagonal_apply_ne _ hij]
  let wM : (matrixLocalDivisionOrder E D m)ˣ :=
    { val := ⟨diagM x, hdiag_mem (hι_mem w₀)⟩
      inv := ⟨diagM xInv, hdiag_mem (hι_mem (w₀⁻¹ : 𝒪[F]ˣ))⟩
      val_inv := Subtype.ext (by
        ext i j; simp only [diagM]
        by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi, hxxInv]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij])
      inv_val := Subtype.ext (by
        ext i j; simp only [diagM]
        by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi, hxInvx]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]) }
  have hmem_inv : ∀ M : matrixLocalDivisionOrder E D m, ψ.symm M.1 ∈ Λ := fun M ↦ by
    have hM' : M.1 ∈ Subalgebra.map (ψ.restrictScalars 𝒪[E]).toAlgHom Λ := hmap.symm ▸ M.2
    rcases hM' with ⟨y, hy, hy_eq⟩
    have hy_eq' : ψ y = M.1 := hy_eq
    have : ψ.symm M.1 = y := ψ.injective (by rw [AlgEquiv.apply_symm_apply, hy_eq'])
    rwa [this]
  let w : Λˣ :=
    { val := ⟨ψ.symm wM.1.1, hmem_inv wM.1⟩
      inv := ⟨ψ.symm (wM⁻¹ : (matrixLocalDivisionOrder E D m)ˣ).1.1, hmem_inv (wM⁻¹).1⟩
      val_inv := Subtype.ext (by
        change ψ.symm wM.1.1 * ψ.symm (wM⁻¹).1.1 = 1
        rw [← map_mul]; change ψ.symm ((wM * wM⁻¹).1.1) = 1; simp)
      inv_val := Subtype.ext (by
        change ψ.symm (wM⁻¹).1.1 * ψ.symm wM.1.1 = 1
        rw [← map_mul]; change ψ.symm ((wM⁻¹ * wM).1.1) = 1; simp) }
  refine ⟨w, ?_⟩
  have h1 : reducedNorm E A (w : A) = reducedNorm E (Matrix (Fin m) (Fin m) D) (diagM x) := by
    rw [← reducedNorm_algEquiv E ψ (w : A)]
    change reducedNorm E (Matrix (Fin m) (Fin m) D) (ψ (ψ.symm (diagM x))) = _
    rw [AlgEquiv.apply_symm_apply]
  rw [h1, reducedNorm_matrix_diag_zero x]
  rw [reducedNorm_algHom_subfield E ι ((w₀ : 𝒪[F]) : F), hfinF, Nat.div_self hd_pos, pow_one,
    hw₀_norm]

end LocalPrincipalityAndNormSurjectivity

end PaperLib.IntegralOrder
