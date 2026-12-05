module

public import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Defs
public import TauCeti.RepresentationTheory.Tensor.Square

/-!
# Divided-Power Symmetric Basis and Characteristic-Free Linear Equivalence

This module constructs the divided-power symmetric-square basis
`TauCeti.BraidGroup.dividedSymBasisTensor`, the explicit `R`-linear forward map
`TauCeti.BraidGroup.krammerToSymmetricTensors` from `StrandPair n → R` into
`TauCeti.symmetricTensors R (Fin (n - 1) → R)`, the pure-tensor coordinate functionals
`TauCeti.BraidGroup.tensorCoordLinearMap` and `TauCeti.BraidGroup.tensorCoordNat`, and the
explicit characteristic-free inverse `TauCeti.BraidGroup.symmetricTensorsToKrammer` via
four-term rectangle telescoping, yielding `TauCeti.BraidGroup.krammerSymmetricTensorsLinearEquiv`
over every commutative ring `R`.

## Main declarations

- `TauCeti.BraidGroup.dividedSymBasisVal`, `TauCeti.BraidGroup.dividedSymBasisTensor`:
  the standard divided-power symmetric-square basis elements `f_a ⊗ₜ f_a` (`a = b`) and
  `f_a ⊗ₜ f_b + f_b ⊗ₜ f_a` (`a ≠ b`) in `TauCeti.symmetricTensors R (Fin m → R)`.
- `TauCeti.BraidGroup.krammerToSymmetricTensorsVec`,
  `TauCeti.BraidGroup.krammerToSymmetricTensors`: explicit `R`-linear map `Φ_{n, q}` sending
  `v_{j, k}` (`0 ≤ j < k < n`) to
  `∑_{j ≤ a < k} q^{-a} (f_a ⊗ f_a) + ∑_{j ≤ a < b < k} q^{-b} (f_a ⊗ f_b + f_b ⊗ f_a)`.
- `TauCeti.BraidGroup.tensorCoordLinearMap`, `TauCeti.BraidGroup.tensorCoordNat`,
  `TauCeti.BraidGroup.tensorCoordLinearMap_comm`, `TauCeti.BraidGroup.tensor_eq_of_forall_coord`,
  `TauCeti.BraidGroup.tensorCoord_coe_krammerToSymmetricTensorsVec`:
  pure-tensor coordinate extraction, symmetry, extensionality, and basis evaluation.
- `TauCeti.BraidGroup.symmetricTensorsToKrammer`,
  `TauCeti.BraidGroup.krammerSymmetricTensorsLinearEquiv`: explicit characteristic-free `R`-linear
  inverse via second-order rectangle telescoping and the resulting `R`-linear equivalence.
-/

public section

open scoped TensorProduct

namespace TauCeti.BraidGroup

section KrammerBurauSquare

variable {R : Type*} [CommRing R]

/-! ### 1. Divided-Power Symmetric Basis and Forward Map `Φ_{n, q}` -/

/-- Standard divided-power symmetric-square basis element `w_{a, b}` in
`(Fin m → R) ⊗[R] (Fin m → R)`: `f_a ⊗ₜ f_a` when `a = b`, and `f_a ⊗ₜ f_b + f_b ⊗ₜ f_a` when
`a ≠ b`. -/
def dividedSymBasisVal {m : ℕ} (a b : Fin m) : (Fin m → R) ⊗[R] (Fin m → R) :=
  if a = b then Pi.single a (1 : R) ⊗ₜ[R] Pi.single a (1 : R)
  else
    Pi.single a (1 : R) ⊗ₜ[R] Pi.single b (1 : R) +
      Pi.single b (1 : R) ⊗ₜ[R] Pi.single a (1 : R)

/-- Definitional unfolding of `dividedSymBasisVal`. -/
theorem dividedSymBasisVal_def {m : ℕ} (a b : Fin m) :
    dividedSymBasisVal (R := R) a b =
      if a = b then Pi.single a (1 : R) ⊗ₜ[R] Pi.single a (1 : R)
      else
        Pi.single a (1 : R) ⊗ₜ[R] Pi.single b (1 : R) +
          Pi.single b (1 : R) ⊗ₜ[R] Pi.single a (1 : R) := (rfl)

/-- Diagonal specialization of `dividedSymBasisVal`: `w_{a, a} = f_a ⊗ₜ f_a`. -/
@[simp, grind =]
theorem dividedSymBasisVal_self {m : ℕ} (a : Fin m) :
    dividedSymBasisVal (R := R) a a = Pi.single a (1 : R) ⊗ₜ[R] Pi.single a (1 : R) := by
  simp [dividedSymBasisVal_def]

/-- Off-diagonal evaluation of `dividedSymBasisVal`: `w_{a, b} = f_a ⊗ₜ f_b + f_b ⊗ₜ f_a`
when `a ≠ b`. -/
@[simp, grind =]
theorem dividedSymBasisVal_of_ne {m : ℕ} {a b : Fin m} (h : a ≠ b) :
    dividedSymBasisVal (R := R) a b =
      Pi.single a (1 : R) ⊗ₜ[R] Pi.single b (1 : R) +
        Pi.single b (1 : R) ⊗ₜ[R] Pi.single a (1 : R) := by
  rw [dividedSymBasisVal_def, ite_eq_right h]

/-- Every `dividedSymBasisVal a b` lies in `TauCeti.symmetricTensors R (Fin m → R)`. -/
theorem dividedSymBasisVal_mem_symmetricTensors {m : ℕ} (a b : Fin m) :
    dividedSymBasisVal (R := R) a b ∈ TauCeti.symmetricTensors R (Fin m → R) := by
  rw [TauCeti.mem_symmetricTensors, dividedSymBasisVal_def]
  split_ifs with h
  · simp
  · simp [add_comm]

/-- Bundled divided-power symmetric basis element in `TauCeti.symmetricTensors R (Fin m → R)`. -/
def dividedSymBasisTensor {m : ℕ} (a b : Fin m) : TauCeti.symmetricTensors R (Fin m → R) :=
  ⟨dividedSymBasisVal a b, dividedSymBasisVal_mem_symmetricTensors a b⟩

/-- Coercion of `dividedSymBasisTensor a b` to `(Fin m → R) ⊗[R] (Fin m → R)` equals
`dividedSymBasisVal a b`. -/
@[simp, grind =]
theorem coe_dividedSymBasisTensor {m : ℕ} (a b : Fin m) :
    (dividedSymBasisTensor (R := R) a b : (Fin m → R) ⊗[R] (Fin m → R)) =
      dividedSymBasisVal a b := (rfl)

/-- Image `Φ_{n, q}(v_{j, k})` of a basis vector `p = (j, k) : StrandPair n` inside
`TauCeti.symmetricTensors R (Fin (n - 1) → R)`. -/
def krammerToSymmetricTensorsVec {n : ℕ} (q : Rˣ) (p : StrandPair n) :
    TauCeti.symmetricTensors R (Fin (n - 1) → R) :=
  (∑ a ∈ Finset.univ.filter (fun a : Fin (n - 1) ↦ (p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2),
    (((q⁻¹ : Rˣ) : R) ^ (a : ℕ)) • dividedSymBasisTensor a a) +
  ∑ ab ∈ Finset.univ.filter (fun ab : Fin (n - 1) × Fin (n - 1) ↦
      (p.1.1 : ℕ) ≤ ab.1 ∧ (ab.1 : ℕ) < ab.2 ∧ (ab.2 : ℕ) < p.1.2),
    (((q⁻¹ : Rˣ) : R) ^ (ab.2 : ℕ)) • dividedSymBasisTensor ab.1 ab.2

/-- Definitional unfolding of `krammerToSymmetricTensorsVec`. -/
theorem krammerToSymmetricTensorsVec_def {n : ℕ} (q : Rˣ) (p : StrandPair n) :
    krammerToSymmetricTensorsVec q p =
      (∑ a ∈ Finset.univ.filter (fun a : Fin (n - 1) ↦ (p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2),
        (((q⁻¹ : Rˣ) : R) ^ (a : ℕ)) • dividedSymBasisTensor a a) +
      ∑ ab ∈ Finset.univ.filter (fun ab : Fin (n - 1) × Fin (n - 1) ↦
          (p.1.1 : ℕ) ≤ ab.1 ∧ (ab.1 : ℕ) < ab.2 ∧ (ab.2 : ℕ) < p.1.2),
        (((q⁻¹ : Rˣ) : R) ^ (ab.2 : ℕ)) • dividedSymBasisTensor ab.1 ab.2 := (rfl)

/-- Underlying tensor in `(Fin (n - 1) → R) ⊗[R] (Fin (n - 1) → R)` of
`krammerToSymmetricTensorsVec q p`: sum over all `(a, b) ∈ [j, k)²` of
`q^{-max(a, b)} (f_a ⊗ₜ f_b)`. -/
theorem coe_krammerToSymmetricTensorsVec {n : ℕ} (q : Rˣ) (p : StrandPair n) :
    (krammerToSymmetricTensorsVec q p : (Fin (n - 1) → R) ⊗[R] (Fin (n - 1) → R)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n - 1) ↦ (p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2),
        ∑ b ∈ Finset.univ.filter (fun b : Fin (n - 1) ↦ (p.1.1 : ℕ) ≤ b ∧ (b : ℕ) < p.1.2),
          (((q⁻¹ : Rˣ) : R) ^ max (a : ℕ) (b : ℕ)) •
            (Pi.single a (1 : R) ⊗ₜ[R] Pi.single b (1 : R)) := by
  let S : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun a : Fin (n - 1) ↦ (p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2
  rw [krammerToSymmetricTensorsVec_def, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
  simp_rw [Submodule.coe_smul, coe_dividedSymBasisTensor]
  change (∑ a ∈ S, (((q⁻¹ : Rˣ) : R) ^ (a : ℕ)) • dividedSymBasisVal a a) +
      (∑ ab ∈ Finset.univ.filter (fun ab : Fin (n - 1) × Fin (n - 1) ↦
          (p.1.1 : ℕ) ≤ ab.1 ∧ (ab.1 : ℕ) < ab.2 ∧ (ab.2 : ℕ) < p.1.2),
        (((q⁻¹ : Rˣ) : R) ^ (ab.2 : ℕ)) • dividedSymBasisVal ab.1 ab.2) =
    ∑ a ∈ S, ∑ b ∈ S,
      (((q⁻¹ : Rˣ) : R) ^ max (a : ℕ) (b : ℕ)) • (Pi.single a (1 : R) ⊗ₜ[R] Pi.single b (1 : R))
  rw [← Finset.sum_product']
  have hpart : S ×ˢ S =
      S.diag ∪ ((S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2) ∪
        (S ×ˢ S).filter (fun ab ↦ ab.2 < ab.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_union, Finset.mem_diag, Finset.mem_filter]
    refine ⟨fun ⟨ha, hb⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨⟨ha, hb⟩, hlt⟩)
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inr (Or.inr ⟨⟨ha, hb⟩, hgt⟩)
    · rintro (⟨ha, rfl⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩)
      · exact ⟨ha, ha⟩
      · exact ⟨ha, hb⟩
      · exact ⟨ha, hb⟩
  have hdisj₁ : Disjoint S.diag
      ((S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2) ∪ (S ×ˢ S).filter (fun ab ↦ ab.2 < ab.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hdiag hrest
    rw [Finset.mem_diag] at hdiag
    rcases Finset.mem_union.mp hrest with h1 | h2 <;>
      [exact (Finset.mem_filter.mp h1).2.ne hdiag.2;
       exact (Finset.mem_filter.mp h2).2.ne' hdiag.2]
  have hdisj₂ : Disjoint ((S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2))
      ((S ×ˢ S).filter (fun ab ↦ ab.2 < ab.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂]
  congr 1
  · rw [Finset.sum_diag]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [max_self]
  · have hswap : ∑ x ∈ (S ×ˢ S).filter (fun ab ↦ ab.2 < ab.1),
        (((q⁻¹ : Rˣ) : R) ^ max (x.1 : ℕ) (x.2 : ℕ)) •
          ((Pi.single x.1 (1 : R) : Fin (n - 1) → R) ⊗ₜ[R]
            (Pi.single x.2 (1 : R) : Fin (n - 1) → R)) =
        ∑ x ∈ (S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2),
          (((q⁻¹ : Rˣ) : R) ^ max (x.2 : ℕ) (x.1 : ℕ)) •
            ((Pi.single x.2 (1 : R) : Fin (n - 1) → R) ⊗ₜ[R]
              (Pi.single x.1 (1 : R) : Fin (n - 1) → R)) := by
      refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) (fun ⟨a, b⟩ h ↦ ?_)
        (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦ ?_) (fun ⟨a, b⟩ h ↦ ⟨(b, a), ?_, rfl⟩)
        (fun _ _ ↦ rfl)
      · obtain ⟨hab_mem, hlt⟩ := Finset.mem_filter.mp h
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩
      · cases h; rfl
      · obtain ⟨hab_mem, hlt⟩ := Finset.mem_filter.mp h
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩
    rw [hswap, ← Finset.sum_add_distrib]
    have hfilt : (Finset.univ.filter fun ab : Fin (n - 1) × Fin (n - 1) ↦
        (p.1.1 : ℕ) ≤ ab.1 ∧ (ab.1 : ℕ) < ab.2 ∧ (ab.2 : ℕ) < p.1.2) =
        (S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2) := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    have hlt : a < b := (Finset.mem_filter.mp hab).2
    have hlt_val : (a : ℕ) ≤ b := hlt.le
    rw [dividedSymBasisVal_of_ne hlt.ne, smul_add, max_eq_right hlt_val, max_comm,
      max_eq_right hlt_val]

/-- Explicit `R`-linear map `Φ_{n, q}` from the Lawrence–Krammer–Bigelow module `StrandPair n → R`
to the divided-power symmetric square `TauCeti.symmetricTensors R (Fin (n - 1) → R)`. -/
def krammerToSymmetricTensors (n : ℕ) (q : Rˣ) :
    (StrandPair n → R) →ₗ[R] TauCeti.symmetricTensors R (Fin (n - 1) → R) where
  toFun v := ∑ p : StrandPair n, v p • krammerToSymmetricTensorsVec q p
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

/-- Definitional unfolding of `krammerToSymmetricTensors`. -/
theorem krammerToSymmetricTensors_def (n : ℕ) (q : Rˣ) (v : StrandPair n → R) :
    krammerToSymmetricTensors n q v =
      ∑ p : StrandPair n, v p • krammerToSymmetricTensorsVec q p := (rfl)

/-- Evaluation of `krammerToSymmetricTensors n q` on a scaled basis vector `Pi.single p c`. -/
@[simp, grind =]
theorem krammerToSymmetricTensors_single (n : ℕ) (q : Rˣ) (p : StrandPair n) (c : R) :
    krammerToSymmetricTensors n q (Pi.single p c) = c • krammerToSymmetricTensorsVec q p := by
  rw [krammerToSymmetricTensors_def, Finset.sum_eq_single p]
  · simp
  · intro p' _ hp'; simp [Pi.single_eq_of_ne hp']
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-! ### 2. Tensor Coordinates and Characteristic-Free Linear Inverse -/

/-- Bilinear functional extracting the `(a, b)` pure-tensor coordinate from
`(Fin m → R) ⊗[R] (Fin m → R)`. -/
def tensorCoordLinearMap {m : ℕ} (a b : Fin m) :
    ((Fin m → R) ⊗[R] (Fin m → R)) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ u a * v b
          map_add' := fun _ _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc] }

/-- Evaluation of `tensorCoordLinearMap a b` on a pure tensor `u ⊗ₜ[R] v`. -/
@[simp, grind =]
theorem tensorCoordLinearMap_tmul {m : ℕ} (a b : Fin m) (u v : Fin m → R) :
    tensorCoordLinearMap a b (u ⊗ₜ[R] v) = u a * v b := (rfl)

/-- Swapping tensor factors via `TensorProduct.comm` transposes pure-tensor coordinates. -/
theorem tensorCoordLinearMap_comm {m : ℕ} (a b : Fin m)
    (z : (Fin m → R) ⊗[R] (Fin m → R)) :
    tensorCoordLinearMap a b (TensorProduct.comm R (Fin m → R) (Fin m → R) z) =
      tensorCoordLinearMap b a z := by
  have hcomp : (tensorCoordLinearMap (R := R) a b).comp
        (TensorProduct.comm R (Fin m → R) (Fin m → R)).toLinearMap =
      tensorCoordLinearMap b a := by
    apply TensorProduct.ext'
    intro u v
    simp [mul_comm]
  exact DFunLike.congr_fun hcomp z

/-- Two tensors in `(Fin m → R) ⊗[R] (Fin m → R)` are equal if all of their pure-tensor
coordinates coincide. -/
theorem tensor_eq_of_forall_coord {m : ℕ} {x y : (Fin m → R) ⊗[R] (Fin m → R)}
    (h : ∀ a b : Fin m, tensorCoordLinearMap a b x = tensorCoordLinearMap a b y) : x = y := by
  let B := (Pi.basisFun R (Fin m)).tensorProduct (Pi.basisFun R (Fin m))
  apply B.repr.injective
  ext ⟨a, b⟩
  have hrepr : (Finsupp.lapply (a, b)).comp B.repr.toLinearMap = tensorCoordLinearMap a b := by
    apply TensorProduct.ext'
    intro u v
    simp [B, Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, mul_comm]
  have hx := DFunLike.congr_fun hrepr x
  have hy := DFunLike.congr_fun hrepr y
  simpa using hx.trans ((h a b).trans hy.symm)

/-- Pure-tensor `(a, b)` coordinate of `krammerToSymmetricTensorsVec q p`: equals
`q^{-max(a, b)}` on `[p.1.1, p.1.2)²` and `0` elsewhere. -/
theorem tensorCoord_coe_krammerToSymmetricTensorsVec {n : ℕ} (q : Rˣ) (p : StrandPair n)
    (a b : Fin (n - 1)) :
    tensorCoordLinearMap a b
        (krammerToSymmetricTensorsVec q p : (Fin (n - 1) → R) ⊗[R] (Fin (n - 1) → R)) =
      if ((p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2) ∧ ((p.1.1 : ℕ) ≤ b ∧ (b : ℕ) < p.1.2) then
        ((q⁻¹ : Rˣ) : R) ^ max (a : ℕ) (b : ℕ)
      else 0 := by
  rw [coe_krammerToSymmetricTensorsVec, map_sum]
  simp_rw [map_sum, map_smul, tensorCoordLinearMap_tmul, smul_eq_mul, Pi.single_apply]
  by_cases ha : (p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2
  · rw [Finset.sum_eq_single a]
    · by_cases hb : (p.1.1 : ℕ) ≤ b ∧ (b : ℕ) < p.1.2
      · rw [Finset.sum_eq_single b]
        · simp [ha, hb]
        · intro b' _ hb'; simp [hb'.symm]
        · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩) hmem
      · have hnot : ¬ (((p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2) ∧
            ((p.1.1 : ℕ) ≤ b ∧ (b : ℕ) < p.1.2)) := fun h ↦ hb h.2
        rw [ite_eq_right hnot, Finset.sum_eq_zero]
        intro b' hb'
        have hne : b' ≠ b := fun h ↦ hb (h ▸ (Finset.mem_filter.mp hb').2)
        simp [hne.symm]
    · intro a' _ ha'
      rw [Finset.sum_eq_zero]
      intro _ _
      simp [ha'.symm]
    · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩) hmem
  · have hnot : ¬ (((p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2) ∧
        ((p.1.1 : ℕ) ≤ b ∧ (b : ℕ) < p.1.2)) := fun h ↦ ha h.1
    rw [ite_eq_right hnot, Finset.sum_eq_zero]
    intro a' ha'
    have hne : a' ≠ a := fun h ↦ ha (h ▸ (Finset.mem_filter.mp ha').2)
    rw [Finset.sum_eq_zero]
    intro _ _
    simp [hne.symm]

/-- Natural-number indexed pure-tensor coordinate functional (`0` outside `Fin m × Fin m`). -/
def tensorCoordNat {m : ℕ} (a b : ℕ) :
    ((Fin m → R) ⊗[R] (Fin m → R)) →ₗ[R] R :=
  if ha : a < m then
    if hb : b < m then tensorCoordLinearMap ⟨a, ha⟩ ⟨b, hb⟩ else 0
  else 0

private theorem tensorCoordNat_of_lt {m : ℕ} {a b : ℕ} (ha : a < m) (hb : b < m)
    (z : (Fin m → R) ⊗[R] (Fin m → R)) :
    tensorCoordNat a b z = tensorCoordLinearMap ⟨a, ha⟩ ⟨b, hb⟩ z := by
  simp [tensorCoordNat, ha, hb]

private theorem tensorCoordNat_of_not_lt {m : ℕ} {a b : ℕ} (h : ¬ (a < m ∧ b < m))
    (z : (Fin m → R) ⊗[R] (Fin m → R)) :
    tensorCoordNat a b z = 0 := by
  rw [tensorCoordNat]
  split_ifs with ha hb
  · exact absurd ⟨ha, hb⟩ h
  · rfl
  · rfl

private theorem tensorCoordNat_coe_krammerToSymmetricTensorsVec {n : ℕ} (q : Rˣ) (p : StrandPair n)
    (a b : ℕ) :
    tensorCoordNat a b
        (krammerToSymmetricTensorsVec q p : (Fin (n - 1) → R) ⊗[R] (Fin (n - 1) → R)) =
      if ((p.1.1 : ℕ) ≤ a ∧ a < p.1.2) ∧ ((p.1.1 : ℕ) ≤ b ∧ b < p.1.2) then
        ((q⁻¹ : Rˣ) : R) ^ max a b
      else 0 := by
  have hp_lt : (p.1.2 : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt p.1.2.isLt
  by_cases hab : a < n - 1 ∧ b < n - 1
  · rw [tensorCoordNat_of_lt hab.1 hab.2, tensorCoord_coe_krammerToSymmetricTensorsVec]
  · have hnot : ¬ (((p.1.1 : ℕ) ≤ a ∧ a < p.1.2) ∧ ((p.1.1 : ℕ) ≤ b ∧ b < p.1.2)) := by
      rintro ⟨⟨_, ha2⟩, ⟨_, hb2⟩⟩
      exact hab ⟨by omega, by omega⟩
    rw [tensorCoordNat_of_not_lt hab, ite_eq_right hnot]

/-- Explicit characteristic-free `R`-linear inverse
`TauCeti.symmetricTensors R (Fin (n - 1) → R) →ₗ[R] (StrandPair n → R)` to
`krammerToSymmetricTensors n q`, recovering the `(j, k)` coordinate via four-term rectangle
telescoping. -/
def symmetricTensorsToKrammer (n : ℕ) (q : Rˣ) :
    TauCeti.symmetricTensors R (Fin (n - 1) → R) →ₗ[R] (StrandPair n → R) :=
  LinearMap.pi fun p : StrandPair n ↦
    let j := (p.1.1 : ℕ)
    let k := (p.1.2 : ℕ)
    ((q : R) ^ (k - 1)) • (tensorCoordNat j (k - 1)).comp (Submodule.subtype _) -
      ((q : R) ^ k) • (tensorCoordNat j k).comp (Submodule.subtype _) -
      (if 1 ≤ j then
        ((q : R) ^ (k - 1)) • (tensorCoordNat (j - 1) (k - 1)).comp (Submodule.subtype _)
       else 0) +
      (if 1 ≤ j then
        ((q : R) ^ k) • (tensorCoordNat (j - 1) k).comp (Submodule.subtype _)
       else 0)

/-- Coordinatewise evaluation formula for `symmetricTensorsToKrammer n q z p`. -/
theorem symmetricTensorsToKrammer_apply (n : ℕ) (q : Rˣ)
    (z : TauCeti.symmetricTensors R (Fin (n - 1) → R)) (p : StrandPair n) :
    symmetricTensorsToKrammer n q z p =
      (q : R) ^ ((p.1.2 : ℕ) - 1) * tensorCoordNat (p.1.1 : ℕ) ((p.1.2 : ℕ) - 1) z.1 -
        (q : R) ^ (p.1.2 : ℕ) * tensorCoordNat (p.1.1 : ℕ) (p.1.2 : ℕ) z.1 -
        (if 1 ≤ (p.1.1 : ℕ) then
          (q : R) ^ ((p.1.2 : ℕ) - 1) * tensorCoordNat ((p.1.1 : ℕ) - 1) ((p.1.2 : ℕ) - 1) z.1
         else 0) +
        (if 1 ≤ (p.1.1 : ℕ) then
          (q : R) ^ (p.1.2 : ℕ) * tensorCoordNat ((p.1.1 : ℕ) - 1) (p.1.2 : ℕ) z.1
         else 0) := by
  simp only [symmetricTensorsToKrammer, LinearMap.pi_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    smul_eq_mul]
  split_ifs <;> simp

/-- Left-inverse identity: `symmetricTensorsToKrammer n q` composed with
`krammerToSymmetricTensors n q` is the identity on `StrandPair n → R`. -/
theorem symmetricTensorsToKrammer_krammerToSymmetricTensors (n : ℕ) (q : Rˣ)
    (v : StrandPair n → R) :
    symmetricTensorsToKrammer n q (krammerToSymmetricTensors n q v) = v := by
  have hv : v = ∑ p₀ : StrandPair n, v p₀ • Pi.single p₀ 1 := by ext r; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
  rw [map_smul, map_smul, krammerToSymmetricTensors_single, one_smul]
  congr 1
  ext p
  rw [symmetricTensorsToKrammer_apply]
  simp only [tensorCoordNat_coe_krammerToSymmetricTensorsVec]
  have hp : (p.1.1 : ℕ) < p.1.2 := p.2
  have hp₀ : (p₀.1.1 : ℕ) < p₀.1.2 := p₀.2
  have hunit_cancel : ∀ d : ℕ, (q : R) ^ d * ((q⁻¹ : Rˣ) : R) ^ d = 1 := fun d ↦ by
    rw [← mul_pow, Units.mul_inv, one_pow]
  set j := (p.1.1 : ℕ)
  set k := (p.1.2 : ℕ)
  set j₀ := (p₀.1.1 : ℕ)
  set k₀ := (p₀.1.2 : ℕ)
  have hmax1 : max j (k - 1) = k - 1 := Nat.max_eq_right (by omega)
  have hmax2 : max j k = k := Nat.max_eq_right (by omega)
  have hmax3 : max (j - 1) (k - 1) = k - 1 := Nat.max_eq_right (by omega)
  have hmax4 : max (j - 1) k = k := Nat.max_eq_right (by omega)
  rw [hmax1, hmax2, hmax3, hmax4]
  have hterm : ∀ (P : Prop) [Decidable P] (d : ℕ),
      (q : R) ^ d * (if P then ((q⁻¹ : Rˣ) : R) ^ d else 0) = if P then 1 else 0 :=
    fun P _ d ↦ by split_ifs <;> [exact hunit_cancel d; exact mul_zero _]
  rw [hterm, hterm]
  have hterm3 : (if 1 ≤ j then
        (q : R) ^ (k - 1) *
          (if (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀) then
            ((q⁻¹ : Rˣ) : R) ^ (k - 1) else 0)
      else 0) =
      if 1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀) then 1 else 0 := by
    by_cases hj1 : 1 ≤ j
    · rw [ite_eq_left hj1, hterm]
      split_ifs with hc1 hc2 <;> tauto
    · simp [hj1]
  have hterm4 : (if 1 ≤ j then
        (q : R) ^ k *
          (if (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k ∧ k < k₀) then
            ((q⁻¹ : Rˣ) : R) ^ k else 0)
      else 0) =
      if 1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k ∧ k < k₀) then 1 else 0 := by
    by_cases hj1 : 1 ≤ j
    · rw [ite_eq_left hj1, hterm]
      split_ifs with hc1 hc2 <;> tauto
    · simp [hj1]
  rw [hterm3, hterm4, Pi.single_apply]
  have hp_iff : p = p₀ ↔ j = j₀ ∧ k = k₀ := by
    refine ⟨fun h ↦ ⟨congrArg (fun r : StrandPair n ↦ (r.1.1 : ℕ)) h,
      congrArg (fun r : StrandPair n ↦ (r.1.2 : ℕ)) h⟩,
      fun ⟨h₁, h₂⟩ ↦ StrandPair.ext (Fin.ext h₁) (Fin.ext h₂)⟩
  rw [if_congr hp_iff rfl rfl]
  have hj_split : (j₀ ≤ j ∧ j < k₀) ↔ (j = j₀ ∨ (1 ≤ j ∧ j₀ ≤ j - 1 ∧ j - 1 < k₀ ∧ j < k₀)) := by
    omega
  by_cases hk_hi : k₀ < k
  · have h1 : ¬ ((j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) := by omega
    have h2 : ¬ ((j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k ∧ k < k₀)) := by omega
    have h3 : ¬ (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) := by omega
    have h4 : ¬ (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k ∧ k < k₀)) := by omega
    have h5 : ¬ (j = j₀ ∧ k = k₀) := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]; ring
  by_cases hk_lo : k ≤ j₀
  · have h1 : ¬ ((j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) := by omega
    have h2 : ¬ ((j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k ∧ k < k₀)) := by omega
    have h3 : ¬ (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) := by omega
    have h4 : ¬ (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k ∧ k < k₀)) := by omega
    have h5 : ¬ (j = j₀ ∧ k = k₀) := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]; ring
  by_cases hk_eq : k = k₀
  · have h2 : ¬ ((j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k ∧ k < k₀)) := by omega
    have h4 : ¬ (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k ∧ k < k₀)) := by omega
    by_cases hj_lo : j < j₀
    · have h1 : ¬ ((j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) := by omega
      have h3 : ¬ (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) := by omega
      have h5 : ¬ (j = j₀ ∧ k = k₀) := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
      ring
    · by_cases hj_eq : j = j₀
      · have h1 : (j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀) := by omega
        have h3 : ¬ (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) := by omega
        have h5 : j = j₀ ∧ k = k₀ := ⟨hj_eq, hk_eq⟩
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
        ring
      · have h1 : (j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀) := by omega
        have h3 : 1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀) := by omega
        have h5 : ¬ (j = j₀ ∧ k = k₀) := by omega
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5]
        ring
  · have h12 : ((j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) ↔
        ((j₀ ≤ j ∧ j < k₀) ∧ (j₀ ≤ k ∧ k < k₀)) := by omega
    have h34 : (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k - 1 ∧ k - 1 < k₀)) ↔
        (1 ≤ j ∧ (j₀ ≤ j - 1 ∧ j - 1 < k₀) ∧ (j₀ ≤ k ∧ k < k₀)) := by omega
    have h5 : ¬ (j = j₀ ∧ k = k₀) := by omega
    rw [if_congr h12 rfl rfl, if_congr h34 rfl rfl, ite_eq_right h5]
    ring

/-- Right-inverse identity: `krammerToSymmetricTensors n q` composed with
`symmetricTensorsToKrammer n q` is the identity on `symmetricTensors R (Fin (n - 1) → R)`. -/
theorem krammerToSymmetricTensors_symmetricTensorsToKrammer (n : ℕ) (q : Rˣ)
    (z : TauCeti.symmetricTensors R (Fin (n - 1) → R)) :
    krammerToSymmetricTensors n q (symmetricTensorsToKrammer n q z) = z := by
  apply Subtype.ext
  apply tensor_eq_of_forall_coord
  intro a b
  have hsymm : ∀ (w : TauCeti.symmetricTensors R (Fin (n - 1) → R)) (c d : Fin (n - 1)),
      tensorCoordLinearMap c d w.1 = tensorCoordLinearMap d c w.1 := fun w c d ↦ by
    conv_lhs => rw [← TauCeti.mem_symmetricTensors.mp w.2]
    exact tensorCoordLinearMap_comm c d w.1
  suffices hle : ∀ {a b : Fin (n - 1)}, (a : ℕ) ≤ b →
      tensorCoordLinearMap a b
        (krammerToSymmetricTensors n q (symmetricTensorsToKrammer n q z)).1 =
      tensorCoordLinearMap a b z.1 by
    rcases le_total (a : ℕ) (b : ℕ) with hab | hba
    · exact hle hab
    · rw [hsymm _ a b, hle hba, hsymm z b a]
  intro a b hab
  rw [krammerToSymmetricTensors_def, Submodule.coe_sum, map_sum]
  simp_rw [Submodule.coe_smul, map_smul, smul_eq_mul, tensorCoord_coe_krammerToSymmetricTensorsVec,
    max_eq_right hab]
  have ha_lt : (a : ℕ) < n - 1 := a.isLt
  have hb_lt : (b : ℕ) < n - 1 := b.isLt
  have htel_fin : ∀ (f : ℕ → R) (M : ℕ),
      (∑ t : Fin (M + 1), (f (t : ℕ) - f ((t : ℕ) + 1))) = f 0 - f (M + 1) := by
    intro f M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      abel
  have htel_fin_rev : ∀ (f : ℕ → R) (M : ℕ),
      (∑ t : Fin (M + 1), (f (t : ℕ) - if 1 ≤ (t : ℕ) then f ((t : ℕ) - 1) else 0)) = f M := by
    intro f M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, show 1 ≤ M + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [ih]
      abel
  let M_k : ℕ := n - 2 - (b : ℕ)
  have hMk : M_k + 1 = n - 1 - (b : ℕ) := by omega
  let rectMap : Fin ((a : ℕ) + 1) × Fin (M_k + 1) → StrandPair n := fun ⟨j', k'⟩ ↦
    StrandPair.mk' ⟨j', by omega⟩ ⟨(b : ℕ) + 1 + k', by omega⟩ (by simp [Fin.lt_def]; omega)
  have hsum_rect : (∑ p : StrandPair n,
      symmetricTensorsToKrammer n q z p *
        (if ((p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2) ∧ ((p.1.1 : ℕ) ≤ b ∧ (b : ℕ) < p.1.2) then
          ((q⁻¹ : Rˣ) : R) ^ (b : ℕ) else 0)) =
      (((q⁻¹ : Rˣ) : R) ^ (b : ℕ)) *
        ∑ j' : Fin ((a : ℕ) + 1), ∑ k' : Fin (M_k + 1),
          symmetricTensorsToKrammer n q z (rectMap (j', k')) := by
    have hmul_ite : ∀ p : StrandPair n,
        symmetricTensorsToKrammer n q z p *
          (if ((p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2) ∧ ((p.1.1 : ℕ) ≤ b ∧ (b : ℕ) < p.1.2) then
            ((q⁻¹ : Rˣ) : R) ^ (b : ℕ) else 0) =
        if ((p.1.1 : ℕ) ≤ a ∧ (b : ℕ) < p.1.2) then
          (((q⁻¹ : Rˣ) : R) ^ (b : ℕ)) * symmetricTensorsToKrammer n q z p else 0 := by
      intro p
      have hc : (((p.1.1 : ℕ) ≤ a ∧ (a : ℕ) < p.1.2) ∧ ((p.1.1 : ℕ) ≤ b ∧ (b : ℕ) < p.1.2)) ↔
          ((p.1.1 : ℕ) ≤ a ∧ (b : ℕ) < p.1.2) := by omega
      rw [if_congr hc rfl rfl]
      split_ifs <;> ring
    simp_rw [hmul_ite]
    rw [← Finset.sum_filter, ← Finset.sum_product', Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun jk _ ↦ rectMap jk) (fun ⟨j', k'⟩ _ ↦ ?_)
      (fun ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rectMap,
        StrandPair.mk'_fst, StrandPair.mk'_snd]
      have := j'.isLt
      exact ⟨by omega, by omega⟩
    · have h1 : (j₁ : ℕ) = j₂ := congrArg (fun r : StrandPair n ↦ (r.1.1 : ℕ)) heq
      have h2 : (b : ℕ) + 1 + (k₁ : ℕ) = (b : ℕ) + 1 + (k₂ : ℕ) :=
        congrArg (fun r : StrandPair n ↦ (r.1.2 : ℕ)) heq
      exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.add_left_cancel h2))
    · obtain ⟨hja, hbk⟩ := (Finset.mem_filter.mp hp).2
      have hp2 := p.1.2.isLt
      refine ⟨(⟨p.1.1, by omega⟩, ⟨(p.1.2 : ℕ) - ((b : ℕ) + 1), by omega⟩),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      refine StrandPair.ext (Fin.ext rfl) (Fin.ext ?_)
      change (b : ℕ) + 1 + ((p.1.2 : ℕ) - ((b : ℕ) + 1)) = (p.1.2 : ℕ)
      omega
  rw [hsum_rect]
  let g : ℕ → ℕ → R := fun j₀ t ↦
    (q : R) ^ ((b : ℕ) + t) * tensorCoordNat j₀ ((b : ℕ) + t) z.1
  have hinner : ∀ j' : Fin ((a : ℕ) + 1),
      (∑ k' : Fin (M_k + 1), symmetricTensorsToKrammer n q z (rectMap (j', k'))) =
        g (j' : ℕ) 0 - if 1 ≤ (j' : ℕ) then g ((j' : ℕ) - 1) 0 else 0 := by
    intro j'
    have hrew : ∀ k' : Fin (M_k + 1),
        symmetricTensorsToKrammer n q z (rectMap (j', k')) =
          (g (j' : ℕ) (k' : ℕ) - if 1 ≤ (j' : ℕ) then g ((j' : ℕ) - 1) (k' : ℕ) else 0) -
            (g (j' : ℕ) ((k' : ℕ) + 1) -
              if 1 ≤ (j' : ℕ) then g ((j' : ℕ) - 1) ((k' : ℕ) + 1) else 0) := by
      intro k'
      rw [symmetricTensorsToKrammer_apply]
      have hk_sub : (b : ℕ) + 1 + (k' : ℕ) - 1 = (b : ℕ) + (k' : ℕ) := by omega
      have hk_add : (b : ℕ) + 1 + (k' : ℕ) = (b : ℕ) + ((k' : ℕ) + 1) := by omega
      change (q : R) ^ ((b : ℕ) + 1 + (k' : ℕ) - 1) *
            tensorCoordNat (j' : ℕ) ((b : ℕ) + 1 + (k' : ℕ) - 1) z.1 -
          (q : R) ^ ((b : ℕ) + 1 + (k' : ℕ)) *
            tensorCoordNat (j' : ℕ) ((b : ℕ) + 1 + (k' : ℕ)) z.1 -
          (if 1 ≤ (j' : ℕ) then
            (q : R) ^ ((b : ℕ) + 1 + (k' : ℕ) - 1) *
              tensorCoordNat ((j' : ℕ) - 1) ((b : ℕ) + 1 + (k' : ℕ) - 1) z.1 else 0) +
          (if 1 ≤ (j' : ℕ) then
            (q : R) ^ ((b : ℕ) + 1 + (k' : ℕ)) *
              tensorCoordNat ((j' : ℕ) - 1) ((b : ℕ) + 1 + (k' : ℕ)) z.1 else 0) = _
      rw [hk_sub, hk_add]
      dsimp only [g]
      by_cases hj1 : 1 ≤ (j' : ℕ)
      · rw [ite_eq_left hj1, ite_eq_left hj1]; ring
      · rw [ite_eq_right hj1, ite_eq_right hj1]; ring
    simp_rw [hrew]
    have htel1 :=
      htel_fin (fun t ↦ g (j' : ℕ) t - if 1 ≤ (j' : ℕ) then g ((j' : ℕ) - 1) t else 0) M_k
    rw [htel1]
    have htop1 : g (j' : ℕ) (M_k + 1) = 0 := by
      simp only [g, show (b : ℕ) + (M_k + 1) = n - 1 by omega]
      rw [tensorCoordNat_of_not_lt (by omega), mul_zero]
    have htop2 : (if 1 ≤ (j' : ℕ) then g ((j' : ℕ) - 1) (M_k + 1) else 0) = 0 := by
      split_ifs
      · simp only [g, show (b : ℕ) + (M_k + 1) = n - 1 by omega]
        rw [tensorCoordNat_of_not_lt (by omega), mul_zero]
      · rfl
    rw [htop1, htop2, sub_zero, sub_zero]
  simp_rw [hinner]
  have htel2 := htel_fin_rev (fun t ↦ g t 0) (a : ℕ)
  rw [htel2]
  simp only [g, Nat.add_zero, tensorCoordNat_of_lt ha_lt hb_lt]
  have hunit_cancel : ((q⁻¹ : Rˣ) : R) ^ (b : ℕ) * (q : R) ^ (b : ℕ) = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  rw [← mul_assoc, hunit_cancel, one_mul]

/-- Explicit characteristic-free `R`-linear equivalence between `StrandPair n → R` and
`TauCeti.symmetricTensors R (Fin (n - 1) → R)`. -/
def krammerSymmetricTensorsLinearEquiv (n : ℕ) (q : Rˣ) :
    (StrandPair n → R) ≃ₗ[R] TauCeti.symmetricTensors R (Fin (n - 1) → R) :=
  LinearEquiv.ofLinearMap (krammerToSymmetricTensors n q) (symmetricTensorsToKrammer n q)
    (LinearMap.ext (krammerToSymmetricTensors_symmetricTensorsToKrammer n q))
    (LinearMap.ext (symmetricTensorsToKrammer_krammerToSymmetricTensors n q))

/-- Forward application of `krammerSymmetricTensorsLinearEquiv n q`. -/
@[simp, grind =]
theorem krammerSymmetricTensorsLinearEquiv_apply (n : ℕ) (q : Rˣ) (v : StrandPair n → R) :
    krammerSymmetricTensorsLinearEquiv n q v = krammerToSymmetricTensors n q v := (rfl)

/-- Inverse application of `krammerSymmetricTensorsLinearEquiv n q`. -/
@[simp, grind =]
theorem krammerSymmetricTensorsLinearEquiv_symm_apply (n : ℕ) (q : Rˣ)
    (z : TauCeti.symmetricTensors R (Fin (n - 1) → R)) :
    (krammerSymmetricTensorsLinearEquiv n q).symm z = symmetricTensorsToKrammer n q z := (rfl)

end KrammerBurauSquare

end TauCeti.BraidGroup
