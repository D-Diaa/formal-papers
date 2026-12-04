module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Span Wedge-Annihilation and Unconditional Plücker Subspace Recovery

Given a commutative ring `R` and an `R`-module `M`, this module develops characteristic-free
span wedge-annihilation, perturbation invariance of exterior products, and unconditional Plücker
subspace recovery in `ExteriorAlgebra R M` for submodules spanned by upper-triangularly dualized
tuples with projective quotients:

1. **Span wedge-annihilation and perturbation invariance**:
   - `ExteriorAlgebra.ιMulti_mul_ι_eq_zero_of_mem_span` and
     `ExteriorAlgebra.ι_mul_ιMulti_eq_zero_of_mem_span`: wedging `ιMulti R q v` on either side by
     `ι R z` vanishes for all `z ∈ Submodule.span R (Set.range v)`.
   - `ExteriorAlgebra.ιMulti_mul_ιMulti_add_eq_of_mem_span`: perturbing `u : Fin d → M` by `z` in
     `Submodule.span R (Set.range v)` leaves `ιMulti R q v * ιMulti R d u` invariant.
2. **Upper-triangular dual systems and unconditional Plücker recovery**:
   - `ExteriorAlgebra.IsUpperTriangularDual`:
     `(∀ i, ξ i (v i) = 1) ∧ ∀ ⦃i j⦄, i < j → ξ i (v j) = 0`.
   - `ExteriorAlgebra.IsUpperTriangularDual.smul_ιMulti_eq_zero_iff`,
     `ExteriorAlgebra.IsUpperTriangularDual.apply_eq_zero_of_ιMulti_mul_ι_eq_zero`,
     `ExteriorAlgebra.IsUpperTriangularDual.mem_span_range_iff_of_projective`, and
     `ExteriorAlgebra.ker_eq_ker_of_wedge_annihilator_eq_of_projective`: scalar torsion-freeness,
     functional annihilation, unconditional Plücker recovery for projective quotients, and kernel
     uniqueness from matching wedge-annihilators, together with biorthogonal/basis instances and
     nontriviality witnesses on `Fin 2 → R`.

## Main declarations

- `ExteriorAlgebra.ιMulti_mul_ι_eq_zero_of_mem_span`,
  `ExteriorAlgebra.ι_mul_ιMulti_eq_zero_of_mem_span`,
  `ExteriorAlgebra.ιMulti_mul_ιMulti_add_eq_of_mem_span`
- `ExteriorAlgebra.IsUpperTriangularDual`,
  `ExteriorAlgebra.IsUpperTriangularDual.smul_ιMulti_eq_zero_iff`,
  `ExteriorAlgebra.IsUpperTriangularDual.apply_eq_zero_of_ιMulti_mul_ι_eq_zero`,
  `ExteriorAlgebra.IsUpperTriangularDual.mem_span_range_iff_of_projective`,
  `ExteriorAlgebra.ker_eq_ker_of_wedge_annihilator_eq_of_projective`,
  `Module.Basis.isUpperTriangularDual_coord_comp`,
  `Module.Basis.exists_isUpperTriangularDual_of_injective`
-/

@[expose] public section

namespace ExteriorAlgebra

/-! ### 1. Span Wedge-Annihilation and Perturbation Invariance -/

section SpanWedgeAnnihilation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Right span wedge-annihilation**: wedging `ιMulti R q v` on the right by `ι R z` vanishes for
every `z ∈ Submodule.span R (Set.range v)`. -/
theorem ιMulti_mul_ι_eq_zero_of_mem_span {q : ℕ} {v : Fin q → M} {z : M}
    (hz : z ∈ Submodule.span R (Set.range v)) :
    ιMulti R q v * ι R z = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h1 : ι R (v k) = ιMulti R 1 ![v k] := by simp [ιMulti_succ_apply, Matrix.vecTail]
    rw [h1, ιMulti_mul_ιMulti]
    refine (ιMulti R (q + 1)).map_eq_zero_of_eq (Fin.append v ![v k])
      (i := Fin.castAdd 1 k) (j := Fin.natAdd q 0) (by simp) ?_
    exact Fin.ne_of_val_ne (ne_of_lt (by simp))
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [map_add, mul_add, ihx, ihy, add_zero]
  | smul _ _ _ ih => rw [map_smul, mul_smul_comm, ih, smul_zero]

/-- **Left span wedge-annihilation**: wedging `ιMulti R q v` on the left by `ι R z` vanishes for
every `z ∈ Submodule.span R (Set.range v)`. -/
theorem ι_mul_ιMulti_eq_zero_of_mem_span {q : ℕ} {v : Fin q → M} {z : M}
    (hz : z ∈ Submodule.span R (Set.range v)) :
    ι R z * ιMulti R q v = 0 := by
  rw [ι_mul_ιMulti_anticomm, ιMulti_mul_ι_eq_zero_of_mem_span hz, smul_zero]

/-- **Perturbation invariance of exterior products**: perturbing `u : Fin d → M` by any tuple
`z : Fin d → M` with entries in `Submodule.span R (Set.range v)` leaves
`ιMulti R q v * ιMulti R d u` unchanged. -/
theorem ιMulti_mul_ιMulti_add_eq_of_mem_span {q d : ℕ} (v : Fin q → M) (u z : Fin d → M)
    (hz : ∀ j, z j ∈ Submodule.span R (Set.range v)) :
    ιMulti R q v * ιMulti R d (u + z) = ιMulti R q v * ιMulti R d u := by
  induction d generalizing q v with
  | zero => simp
  | succ d ih =>
    have htail : Matrix.vecTail (u + z) = Matrix.vecTail u + Matrix.vecTail z := rfl
    have h1 : ι R (u 0) = ιMulti R 1 ![u 0] := by simp [ιMulti_succ_apply, Matrix.vecTail]
    have hmem : ∀ j : Fin d,
        Matrix.vecTail z j ∈ Submodule.span R (Set.range (Fin.append v ![u 0])) := fun j ↦
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd 1 i, by simp⟩) (hz j.succ)
    rw [ιMulti_succ_apply, htail, Pi.add_apply, map_add, ← mul_assoc, mul_add,
      ιMulti_mul_ι_eq_zero_of_mem_span (hz 0), add_zero, h1, ιMulti_mul_ιMulti,
      ih (Fin.append v ![u 0]) (Matrix.vecTail u) (Matrix.vecTail z) hmem,
      ← ιMulti_mul_ιMulti, ← h1, mul_assoc, ← ιMulti_succ_apply]

end SpanWedgeAnnihilation

/-! ### 2. Upper-Triangular Dual Systems and Unconditional Plücker Recovery -/

section UpperTriangularDual

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Upper-triangular dual system**: a tuple of vectors `v : Fin q → M` and linear forms
`ξ : Fin q → Module.Dual R M` satisfying `ξ i (v i) = 1` for all `i` and `ξ i (v j) = 0` for
`i < j`. -/
def IsUpperTriangularDual {q : ℕ} (v : Fin q → M) (ξ : Fin q → Module.Dual R M) : Prop :=
  (∀ i, ξ i (v i) = 1) ∧ ∀ ⦃i j⦄, i < j → ξ i (v j) = 0

/-- Characterization of an upper-triangular dual system by its diagonal and upper entries. -/
@[grind =]
theorem isUpperTriangularDual_iff {q : ℕ} {v : Fin q → M} {ξ : Fin q → Module.Dual R M} :
    IsUpperTriangularDual v ξ ↔ (∀ i, ξ i (v i) = 1) ∧ ∀ ⦃i j⦄, i < j → ξ i (v j) = 0 :=
  Iff.rfl

/-- Diagonal evaluation `ξ i (v i) = 1` of an upper-triangular dual system. -/
theorem IsUpperTriangularDual.diag {q : ℕ} {v : Fin q → M} {ξ : Fin q → Module.Dual R M}
    (h : IsUpperTriangularDual v ξ) (i : Fin q) : ξ i (v i) = 1 :=
  h.1 i

/-- Strictly upper-triangular vanishing `ξ i (v j) = 0` for `i < j`. -/
theorem IsUpperTriangularDual.above_diag {q : ℕ} {v : Fin q → M} {ξ : Fin q → Module.Dual R M}
    (h : IsUpperTriangularDual v ξ) {i j : Fin q} (hij : i < j) : ξ i (v j) = 0 :=
  h.2 hij

/-- Dropping the first entry preserves an upper-triangular dual system. -/
theorem IsUpperTriangularDual.vecTail {q : ℕ} {v : Fin (q + 1) → M}
    {ξ : Fin (q + 1) → Module.Dual R M} (h : IsUpperTriangularDual v ξ) :
    IsUpperTriangularDual (Matrix.vecTail v) (Matrix.vecTail ξ) :=
  ⟨fun i ↦ h.1 i.succ, fun _ _ hij ↦ h.2 (Fin.succ_lt_succ_iff.mpr hij)⟩

/-- Upper-triangular dual systems are preserved by a linear equivalence `e : M ≃ₗ[R] N`. -/
theorem isUpperTriangularDual_congr {q : ℕ} (e : M ≃ₗ[R] N) (v : Fin q → M)
    (ξ : Fin q → Module.Dual R M) :
    IsUpperTriangularDual (e ∘ v) (fun i ↦ (ξ i).comp e.symm.toLinearMap) ↔
      IsUpperTriangularDual v ξ := by
  simp [isUpperTriangularDual_iff]

/-- Every biorthogonal pair (`ξ i (v j) = δ_{i, j}`) forms an upper-triangular dual system. -/
theorem isUpperTriangularDual_of_biorthogonal {q : ℕ} {v : Fin q → M}
    {ξ : Fin q → Module.Dual R M} (h : ∀ i j, ξ i (v j) = if i = j then 1 else 0) :
    IsUpperTriangularDual v ξ :=
  ⟨fun i ↦ by simp [h], fun _ _ hij ↦ by simp [h, hij.ne]⟩

/-- Contracting `ιMulti R r w` on the left by a functional `d` vanishing on all `w i` yields `0`. -/
theorem contractLeft_ιMulti_eq_zero_of_forall_eq_zero (d : Module.Dual R M) {r : ℕ}
    (w : Fin r → M) (hd : ∀ i, d (w i) = 0) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (ιMulti R r w) = 0 := by
  rcases r with _ | r
  · simp [CliffordAlgebra.contractLeft_one]
  · rw [TauCeti.ExteriorAlgebra.contractLeft_ιMulti]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hd i]

/-- **Scalar torsion-freeness**: if `IsUpperTriangularDual v ξ`, then
`c • ιMulti R q v = 0 ↔ c = 0` for every `c : R`. -/
theorem IsUpperTriangularDual.smul_ιMulti_eq_zero_iff {q : ℕ} {v : Fin q → M}
    {ξ : Fin q → Module.Dual R M} (h : IsUpperTriangularDual v ξ) (c : R) :
    c • ιMulti R q v = 0 ↔ c = 0 := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ zero_smul _ _⟩
  induction q with
  | zero => simpa [Algebra.algebraMap_eq_smul_one] using congrArg algebraMapInv hc
  | succ q ih =>
    have hstep := congrArg
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (ξ 0)) hc
    have htail0 := contractLeft_ιMulti_eq_zero_of_forall_eq_zero (ξ 0) (Matrix.vecTail v)
      fun j ↦ h.above_diag (Fin.succ_pos j)
    rw [map_smul, ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul, h.diag 0, one_smul,
      htail0, mul_zero, sub_zero, map_zero] at hstep
    exact ih h.vecTail hstep

/-- Over a nontrivial commutative ring `R`, `ιMulti R q v ≠ 0` whenever `IsUpperTriangularDual v ξ`
holds. -/
theorem IsUpperTriangularDual.ιMulti_ne_zero [Nontrivial R] {q : ℕ} {v : Fin q → M}
    {ξ : Fin q → Module.Dual R M} (h : IsUpperTriangularDual v ξ) :
    ιMulti R q v ≠ 0 := fun h0 ↦
  one_ne_zero ((h.smul_ιMulti_eq_zero_iff 1).mp (by rw [one_smul, h0]))

/-- **Functional annihilation**: if `IsUpperTriangularDual v ξ`, `d` vanishes on all `v i`, and
`ιMulti R q v * ι R x = 0`, then `d x = 0`. -/
theorem IsUpperTriangularDual.apply_eq_zero_of_ιMulti_mul_ι_eq_zero {q : ℕ} {v : Fin q → M}
    {ξ : Fin q → Module.Dual R M} (h : IsUpperTriangularDual v ξ) {d : Module.Dual R M}
    (hd : ∀ i, d (v i) = 0) {x : M} (hx : ιMulti R q v * ι R x = 0) :
    d x = 0 := by
  have hx' : ι R x * ιMulti R q v = 0 := by rw [ι_mul_ιMulti_anticomm, hx, smul_zero]
  have hc := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d) hx'
  rw [CliffordAlgebra.contractLeft_ι_mul, contractLeft_ιMulti_eq_zero_of_forall_eq_zero d v hd,
    mul_zero, sub_zero, map_zero] at hc
  exact (h.smul_ιMulti_eq_zero_iff (d x)).mp hc

/-- **Projective-quotient unconditional Plücker subspace recovery**: if `IsUpperTriangularDual v ξ`
and `Submodule.span R (Set.range v) = LinearMap.ker p` for `p : M →ₗ[R] Q` into a projective
`R`-module `Q`, then `x ∈ Submodule.span R (Set.range v) ↔ ιMulti R q v * ι R x = 0`. -/
theorem IsUpperTriangularDual.mem_span_range_iff_of_projective {Q : Type*} [AddCommGroup Q]
    [Module R Q] [Module.Projective R Q] {q : ℕ} {v : Fin q → M} {ξ : Fin q → Module.Dual R M}
    (h : IsUpperTriangularDual v ξ) {p : M →ₗ[R] Q}
    (hp : Submodule.span R (Set.range v) = LinearMap.ker p) (x : M) :
    x ∈ Submodule.span R (Set.range v) ↔ ιMulti R q v * ι R x = 0 := by
  refine ⟨ιMulti_mul_ι_eq_zero_of_mem_span, fun hx ↦ ?_⟩
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R Q›
  have hsx : s (p x) = 0 := by
    ext y
    refine h.apply_eq_zero_of_ιMulti_mul_ι_eq_zero (d := (Finsupp.lapply y).comp (s.comp p))
      (fun i ↦ ?_) hx
    have hvi : v i ∈ LinearMap.ker p := hp ▸ Submodule.subset_span ⟨i, rfl⟩
    simp [LinearMap.mem_ker.mp hvi]
  rw [hp, LinearMap.mem_ker, ← hs (p x), hsx, map_zero]

/-- **Kernel uniqueness from wedge-annihilators**: if two maps `p₁ : M →ₗ[R] Q₁` and
`p₂ : M →ₗ[R] Q₂` into projective `R`-modules have kernels spanned by upper-triangularly dualized
tuples with identical right wedge-annihilators, then `LinearMap.ker p₁ = LinearMap.ker p₂`. -/
theorem ker_eq_ker_of_wedge_annihilator_eq_of_projective {Q₁ Q₂ : Type*} [AddCommGroup Q₁]
    [Module R Q₁] [Module.Projective R Q₁] [AddCommGroup Q₂] [Module R Q₂]
    [Module.Projective R Q₂] {q₁ q₂ : ℕ} {v₁ : Fin q₁ → M} {ξ₁ : Fin q₁ → Module.Dual R M}
    {v₂ : Fin q₂ → M} {ξ₂ : Fin q₂ → Module.Dual R M} (h₁ : IsUpperTriangularDual v₁ ξ₁)
    (h₂ : IsUpperTriangularDual v₂ ξ₂) {p₁ : M →ₗ[R] Q₁} {p₂ : M →ₗ[R] Q₂}
    (hp₁ : Submodule.span R (Set.range v₁) = LinearMap.ker p₁)
    (hp₂ : Submodule.span R (Set.range v₂) = LinearMap.ker p₂)
    (hann : {x : M | ιMulti R q₁ v₁ * ι R x = 0} = {x : M | ιMulti R q₂ v₂ * ι R x = 0}) :
    LinearMap.ker p₁ = LinearMap.ker p₂ := by
  ext x
  rw [← hp₁, ← hp₂, h₁.mem_span_range_iff_of_projective hp₁,
    h₂.mem_span_range_iff_of_projective hp₂]
  exact Set.ext_iff.mp hann x

/-- `Pi.basisFun R (Fin 2)` and `LinearMap.proj` form an upper-triangular dual system on
`Fin 2 → R`. -/
theorem isUpperTriangularDual_basisFun_proj :
    IsUpperTriangularDual (⇑(Pi.basisFun R (Fin 2)))
      (fun i : Fin 2 ↦ LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) i) :=
  isUpperTriangularDual_of_biorthogonal fun i j ↦ by
    simp [Pi.basisFun_apply, Pi.single_apply]

/-- Positive witness: `Pi.basisFun R (Fin 2)` admits an upper-triangular dual system. -/
theorem exists_isUpperTriangularDual_basisFun_fin_two :
    ∃ ξ : Fin 2 → Module.Dual R (Fin 2 → R),
      IsUpperTriangularDual (⇑(Pi.basisFun R (Fin 2))) ξ :=
  ⟨_, isUpperTriangularDual_basisFun_proj⟩

/-- Negative witness: over any nontrivial commutative ring `R`, the zero pair on `Fin 2 → R` admits
no upper-triangular dual system. -/
theorem not_exists_isUpperTriangularDual_zero [Nontrivial R] :
    ¬ ∃ ξ : Fin 2 → Module.Dual R (Fin 2 → R),
      IsUpperTriangularDual (0 : Fin 2 → (Fin 2 → R)) ξ := by
  rintro ⟨ξ, hξ⟩
  have h0 := hξ.diag 0
  simp only [Pi.zero_apply, map_zero] at h0
  exact zero_ne_one h0

/-- Concrete pair negative witness: over any nontrivial commutative ring `R`,
`Pi.basisFun R (Fin 2)` paired with the zero dual tuple is not an upper-triangular dual system. -/
theorem not_isUpperTriangularDual_zero_dual [Nontrivial R] :
    ¬ IsUpperTriangularDual (⇑(Pi.basisFun R (Fin 2)))
      (fun _ : Fin 2 ↦ (0 : Module.Dual R (Fin 2 → R))) := fun h ↦
  zero_ne_one (h.diag 0)

/-- Over any nontrivial commutative ring `R`, `ι R ![1, 0] * ι R ![0, 1] ≠ 0` in
`ExteriorAlgebra R (Fin 2 → R)`. -/
theorem ι_vec_one_zero_mul_ι_vec_zero_one_ne_zero [Nontrivial R] :
    ι R (![1, 0] : Fin 2 → R) * ι R (![0, 1] : Fin 2 → R) ≠ 0 := by
  have hb0 : Pi.basisFun R (Fin 2) 0 = ![1, 0] := by ext i; fin_cases i <;> simp
  have hb1 : Pi.basisFun R (Fin 2) 1 = ![0, 1] := by ext i; fin_cases i <;> simp
  have hmul : ιMulti R 2 ⇑(Pi.basisFun R (Fin 2)) =
      ι R (![1, 0] : Fin 2 → R) * ι R (![0, 1] : Fin 2 → R) := by
    simp [ιMulti_succ_apply, Matrix.vecTail, hb0, hb1]
  rw [← hmul]
  exact isUpperTriangularDual_basisFun_proj.ιMulti_ne_zero

end UpperTriangularDual

end ExteriorAlgebra

namespace Module.Basis

/-! ### 3. Basis Subsets and Upper-Triangular Dual Systems -/

section BasisUpperTriangular

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For any basis `b : Module.Basis I R M` and injective `e : Fin q → I`, `b ∘ e` and
`b.coord ∘ e` form an upper-triangular dual system. -/
theorem isUpperTriangularDual_coord_comp (b : Module.Basis I R M) {q : ℕ} {e : Fin q → I}
    (he : Function.Injective e) :
    _root_.ExteriorAlgebra.IsUpperTriangularDual (b ∘ e) (b.coord ∘ e) := by
  classical
  refine _root_.ExteriorAlgebra.isUpperTriangularDual_of_biorthogonal fun i j ↦ ?_
  simp [Function.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, he.eq_iff, eq_comm]

/-- Every injective tuple `v : Fin q → M` of elements of a basis `b : Module.Basis I R M` admits an
upper-triangular dual system. -/
theorem exists_isUpperTriangularDual_of_injective (b : Module.Basis I R M) {q : ℕ} {v : Fin q → M}
    (hv : Function.Injective v) (hb : ∀ i, v i ∈ Set.range b) :
    ∃ ξ : Fin q → Module.Dual R M, _root_.ExteriorAlgebra.IsUpperTriangularDual v ξ := by
  choose e he using hb
  have he_inj : Function.Injective e := fun i j hij ↦ hv (by rw [← he i, ← he j, hij])
  have hv_eq : v = b ∘ e := funext fun i ↦ (he i).symm
  exact ⟨b.coord ∘ e, hv_eq ▸ b.isUpperTriangularDual_coord_comp he_inj⟩

end BasisUpperTriangular

end Module.Basis
