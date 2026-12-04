module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.QuasiAlgClosed
public import Mathlib.FieldTheory.IsRealClosed.Basic

import PaperLib.FieldTheory.IsRealClosed.ArtinSchreier
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Lang's $C_r$ and Strong $C_r$ Hierarchy, Lang–Nagata Multi-Form Theorem, and Algebraic Permanence

This module develops Lang's Diophantine dimension hierarchy (`Field.IsCr` and `Field.IsStrongCr`)
on top of `Field.IsC1` from `PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.QuasiAlgClosed`:

1. **Definitions, bridges, and invariance**: `Field.IsCr r K` (single homogeneous form of degree
   `d > 0` in `n > d ^ r` variables) and `Field.IsStrongCr r K` (finite systems in
   `n > ∑ j, d j ^ r` variables), monotonicity in `r`, level-`0` equivalence with `IsAlgClosed`,
   level-`1` equivalence with `Field.IsC1`, ring/algebra equivalence invariance, and finite-index
   invariance across arbitrary finite types.
2. **Chevalley–Warning for systems**: every finite field is strongly $C_1$
   (`Field.IsStrongCr.of_finite`).
3. **Semireal obstructions and Artin–Schreier rigidity**: in every $C_1$ field `-1` is a sum of two
   squares, no semireal, strictly ordered, or real-closed field is $C_r$ for any `r` (in particular
   `ℝ` and `ℚ`), and any $C_1$ field of finite codimension inside an algebraically closed field is
   already algebraically closed.
4. **Normic forms and the Lang–Nagata multi-form theorem**: coefficientwise linear pushforward
   `MvPolynomial.mapLinear`, left-multiplication matrix `MvPolynomial.leftMulMatrix`, iterated
   anisotropic normic forms over non-algebraically-closed fields, and the Lang–Nagata equivalence
   between `Field.IsCr r K` and common nontrivial zeros for equal-degree systems of `s` forms in
   `n > s * d ^ r` variables (`Field.IsCr.exists_common_ne_zero_eval_eq_zero`,
   `Field.isCr_iff_multiform`).
5. **Lang's algebraic permanence**: algebraic extensions preserve both `Field.IsCr r` (via
   Lang–Nagata) and `Field.IsStrongCr r` (via Weil restriction along a finite basis).

## Main declarations

- `MvPolynomial.IsHomogeneous.eval_zero`, `Field.IsCr`, `Field.isCr_iff`, `Field.IsStrongCr`,
  `Field.isStrongCr_iff`, `Field.IsStrongCr.isCr`, `Field.instIsCrOfIsStrongCr`.
- `Field.IsCr.mono`, `Field.IsStrongCr.mono`, `Field.isStrongCr_zero_iff_isAlgClosed`,
  `Field.isCr_zero_iff_isAlgClosed`, `Field.instIsStrongCrOfIsAlgClosed`, `Field.isCr_one_iff_isC1`,
  `Field.IsCr.isC1`, `Field.instIsCrOneOfIsC1`.
- `RingEquiv.isCr`, `RingEquiv.isCr_iff`, `AlgEquiv.isCr`, `AlgEquiv.isCr_iff`,
  `RingEquiv.isStrongCr`, `RingEquiv.isStrongCr_iff`, `AlgEquiv.isStrongCr`,
  `AlgEquiv.isStrongCr_iff`.
- `Field.IsCr.exists_ne_zero_eval_eq_zero_of_fintype`, `Field.isCr_iff_forall_fintype`,
  `Field.IsC1.exists_ne_zero_eval_eq_zero_of_fintype`, `Field.isC1_iff_forall_fintype`,
  `Field.IsStrongCr.exists_ne_zero_eval_eq_zero_of_fintype`, `Field.isStrongCr_iff_forall_fintype`.
- `Field.IsStrongCr.of_finite`, `Field.instIsStrongCrOneOfFinite`.
- `Field.IsC1.exists_sq_add_sq_eq_neg_one`, `Field.not_isCr_of_isSemireal`,
  `Field.not_isCr_of_isStrictOrderedRing`, `Field.not_isCr_of_isRealClosed`,
  `Field.IsC1.not_isSemireal`, `Field.IsC1.not_isRealClosed`, `Real.not_isCr`, `Rat.not_isCr`,
  `Field.IsC1.finrank_eq_one_of_isAlgClosed`, `Field.IsC1.isAlgClosed_of_finiteDimensional`.
- `MvPolynomial.mapLinear`, `MvPolynomial.leftMulMatrix`,
  `MvPolynomial.det_isHomogeneous_of_entries`, `MvPolynomial.IsHomogeneous.det_leftMulMatrix`,
  `MvPolynomial.eval_det_leftMulMatrix`, `IsAlgClosed.exists_anisotropic_pow_of_not_isAlgClosed`.
- `Field.IsCr.exists_common_ne_zero_eval_eq_zero`, `Field.isCr_iff_multiform`.
- `Field.IsCr.of_finiteDimensional`, `Field.IsCr.of_isAlgebraic`,
  `Field.IsStrongCr.of_finiteDimensional`, `Field.IsStrongCr.of_isAlgebraic`.
-/

public section

open scoped TensorProduct IntermediateField

universe u v

/-! ### Lang's $C_r$ and strong $C_r$ hierarchy -/

/-- Every homogeneous multivariate polynomial of positive degree over a commutative semiring
vanishes at the zero vector. -/
theorem MvPolynomial.IsHomogeneous.eval_zero {R σ : Type*} [CommSemiring R] {d : ℕ}
    (hd : 0 < d) {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) :
    MvPolynomial.eval 0 f = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  exact hf.coeff_eq_zero (d := 0) (by simpa using hd.ne)

namespace Field

/-- Lang's Diophantine dimension condition $C_r$: a field `K` satisfies `Field.IsCr r K` when every
homogeneous polynomial of positive degree `d` in `n > d ^ r` variables over `K` admits a nonzero
zero in `Fin n → K`. -/
class IsCr (r : ℕ) (K : Type*) [Field K] : Prop where
  /-- Every homogeneous polynomial of degree `0 < d` with `d ^ r < n` in `n` variables over `K`
  vanishes at some nonzero vector in `Fin n → K`. -/
  exists_ne_zero_eval_eq_zero :
    ∀ ⦃n d : ℕ⦄, 0 < d → d ^ r < n → ∀ ⦃f : MvPolynomial (Fin n) K⦄, f.IsHomogeneous d →
      ∃ v : Fin n → K, v ≠ 0 ∧ MvPolynomial.eval v f = 0

/-- Characterization of `Field.IsCr r K` via homogeneous forms of degree `0 < d` in `n > d ^ r`
variables. -/
@[simp, grind =]
theorem isCr_iff (r : ℕ) (K : Type*) [Field K] :
    IsCr r K ↔ ∀ ⦃n d : ℕ⦄, 0 < d → d ^ r < n → ∀ ⦃f : MvPolynomial (Fin n) K⦄,
      f.IsHomogeneous d → ∃ v : Fin n → K, v ≠ 0 ∧ MvPolynomial.eval v f = 0 :=
  ⟨fun h ↦ h.exists_ne_zero_eval_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Lang's strong $C_r$ condition (`Field.IsStrongCr r K`): every finite system of `m` homogeneous
polynomials of positive degrees `d j` in `n > ∑ j, d j ^ r` variables over `K` admits a common
nonzero zero in `Fin n → K`. -/
class IsStrongCr (r : ℕ) (K : Type*) [Field K] : Prop where
  /-- Every finite family of homogeneous polynomials of positive degrees `d j` with
  `(∑ j, d j ^ r) < n` vanishes simultaneously at some nonzero vector in `Fin n → K`. -/
  exists_ne_zero_eval_eq_zero :
    ∀ ⦃m n : ℕ⦄ (d : Fin m → ℕ) (f : Fin m → MvPolynomial (Fin n) K),
      (∀ j, 0 < d j) → (∑ j, d j ^ r) < n → (∀ j, (f j).IsHomogeneous (d j)) →
      ∃ v : Fin n → K, v ≠ 0 ∧ ∀ j, MvPolynomial.eval v (f j) = 0

/-- Characterization of `Field.IsStrongCr r K` via finite systems of homogeneous forms of positive
degrees `d j` with `(∑ j, d j ^ r) < n`. -/
@[simp, grind =]
theorem isStrongCr_iff (r : ℕ) (K : Type*) [Field K] :
    IsStrongCr r K ↔ ∀ ⦃m n : ℕ⦄ (d : Fin m → ℕ) (f : Fin m → MvPolynomial (Fin n) K),
      (∀ j, 0 < d j) → (∑ j, d j ^ r) < n → (∀ j, (f j).IsHomogeneous (d j)) →
      ∃ v : Fin n → K, v ≠ 0 ∧ ∀ j, MvPolynomial.eval v (f j) = 0 :=
  ⟨fun h ↦ h.exists_ne_zero_eval_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Every strongly $C_r$ field is a $C_r$ field (the single-equation case `m = 1`). -/
theorem IsStrongCr.isCr {r : ℕ} {K : Type*} [Field K] [h : IsStrongCr r K] : IsCr r K where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    obtain ⟨v, hv0, hvf⟩ := h.exists_ne_zero_eval_eq_zero (n := n) (fun _ : Fin 1 ↦ d)
      (fun _ : Fin 1 ↦ f) (fun _ ↦ hd) (by simpa using hdn) (fun _ ↦ hf)
    exact ⟨v, hv0, hvf 0⟩

/-- Low-priority instance deducing `Field.IsCr r K` from `Field.IsStrongCr r K`. -/
instance (priority := 100) instIsCrOfIsStrongCr (r : ℕ) (K : Type*) [Field K] [IsStrongCr r K] :
    IsCr r K := IsStrongCr.isCr

/-- Monotonicity of Lang's $C_r$ hierarchy: if `r ≤ s` and `K` is $C_r$, then `K` is $C_s$. -/
theorem IsCr.mono {r s : ℕ} {K : Type*} [Field K] (hrs : r ≤ s) [h : IsCr r K] : IsCr s K where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf :=
    h.exists_ne_zero_eval_eq_zero (n := n) (d := d) (f := f) hd
      ((Nat.pow_le_pow_right hd hrs).trans_lt hdn) hf

/-- Monotonicity of Lang's strong $C_r$ hierarchy: if `r ≤ s` and `K` is strongly $C_r$, then `K`
is strongly $C_s$. -/
theorem IsStrongCr.mono {r s : ℕ} {K : Type*} [Field K] (hrs : r ≤ s) [h : IsStrongCr r K] :
    IsStrongCr s K where
  exists_ne_zero_eval_eq_zero {m n} d f hd hdn hf :=
    h.exists_ne_zero_eval_eq_zero (m := m) (n := n) d f hd
      ((Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_right (hd j) hrs).trans_lt hdn) hf

private lemma isAlgClosed_of_isCr_zero {K : Type*} [Field K] (h : IsCr 0 K) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun p hp_monic hp_irr ↦ ?_
  let d := p.natDegree
  let F : MvPolynomial (Fin 2) K := ∑ i ∈ Finset.range (d + 1),
    MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)
  have hF : F.IsHomogeneous d := MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ by
    have hid : i + (d - i) = d := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hmul := (MvPolynomial.isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
      (MvPolynomial.isHomogeneous_X_pow (R := K) (1 : Fin 2) (d - i))
    rw [hid] at hmul; rw [mul_assoc]; exact hmul.C_mul (p.coeff i)
  obtain ⟨v, hv0, hveval⟩ :=
    h.exists_ne_zero_eval_eq_zero hp_irr.natDegree_pos (by simp : d ^ 0 < 2) hF
  have hv_sum : ∑ i ∈ Finset.range (d + 1), p.coeff i * v 0 ^ i * v 1 ^ (d - i) = 0 := by
    simpa [F] using hveval
  have hv1 : v 1 ≠ 0 := fun hv1_zero ↦ by
    rw [Finset.sum_eq_single d (fun i hi hid ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [hv1_zero, zero_pow (by omega : d - i ≠ 0)])
      (fun hd_mem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_mem)] at hv_sum
    simp only [Nat.sub_self, pow_zero, mul_one, d, Polynomial.coeff_natDegree,
      hp_monic.leadingCoeff, one_mul] at hv_sum
    have hv0_zero : v 0 = 0 := eq_zero_of_pow_eq_zero hv_sum
    exact hv0 (funext fun idx ↦ by fin_cases idx <;> assumption)
  refine ⟨v 0 / v 1, (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero d hv1)⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans hv_sum
  have hpow : v 1 ^ d = v 1 ^ i * v 1 ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [div_pow, hpow, mul_assoc (p.coeff i), ← mul_assoc (v 0 ^ i / v 1 ^ i),
    div_mul_cancel₀ _ (pow_ne_zero i hv1), ← mul_assoc]

/-- At level `0`, `Field.IsStrongCr 0 K` holds if and only if `K` is algebraically closed. -/
theorem isStrongCr_zero_iff_isAlgClosed (K : Type*) [Field K] :
    IsStrongCr 0 K ↔ IsAlgClosed K :=
  ⟨fun h ↦ isAlgClosed_of_isCr_zero h.isCr, fun hK ↦
    { exists_ne_zero_eval_eq_zero := fun {m n} d f hd hdn hf ↦
        @MvPolynomial.exists_ne_zero_eval_eq_zero_of_isAlgClosed K _ hK m n
          (by simpa using hdn) d hd f hf }⟩

/-- At level `0`, `Field.IsCr 0 K` holds if and only if `K` is algebraically closed. -/
theorem isCr_zero_iff_isAlgClosed (K : Type*) [Field K] : IsCr 0 K ↔ IsAlgClosed K :=
  ⟨isAlgClosed_of_isCr_zero, fun h ↦ ((isStrongCr_zero_iff_isAlgClosed K).mpr h).isCr⟩

/-- Low-priority instance making every algebraically closed field strongly $C_r$ for every `r`. -/
instance (priority := 100) instIsStrongCrOfIsAlgClosed (r : ℕ) (K : Type*) [Field K]
    [IsAlgClosed K] : IsStrongCr r K :=
  have : IsStrongCr 0 K := (isStrongCr_zero_iff_isAlgClosed K).mpr inferInstance
  IsStrongCr.mono (Nat.zero_le r)

/-- At level `1`, `Field.IsCr 1 K` coincides with `Field.IsC1 K`. -/
theorem isCr_one_iff_isC1 (K : Type*) [Field K] : IsCr 1 K ↔ IsC1 K := by simp [isCr_iff, isC1_iff]

/-- Bridge from `Field.IsCr 1 K` to `Field.IsC1 K`. -/
theorem IsCr.isC1 (K : Type*) [Field K] [IsCr 1 K] : IsC1 K := (isCr_one_iff_isC1 K).mp ‹_›

/-- Low-priority instance making every `Field.IsC1` field a `Field.IsCr 1` field. -/
instance (priority := 100) instIsCrOneOfIsC1 (K : Type*) [Field K] [IsC1 K] : IsCr 1 K :=
  (isCr_one_iff_isC1 K).mpr ‹_›

end Field

/-! ### Equivalence transport, finite-index invariance, and Chevalley–Warning -/

section Equiv

private lemma eval_comp_ringEquiv {σ K L : Type*} [CommSemiring K] [CommSemiring L] (e : K ≃+* L)
    (w : σ → K) (f : MvPolynomial σ L) :
    MvPolynomial.eval (e ∘ w) f =
      e (MvPolynomial.eval w (MvPolynomial.map (e.symm : L →+* K) f)) := by
  have hmap : MvPolynomial.map (e : K →+* L) (MvPolynomial.map (e.symm : L →+* K) f) = f := by
    rw [MvPolynomial.map_map, show (e : K →+* L).comp (e.symm : L →+* K) = .id L by ext; simp,
      MvPolynomial.map_id]
  conv_lhs => rw [← hmap, MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp (e : K →+* L) w (MvPolynomial.map (e.symm : L →+* K) f)).symm

/-- Lang's $C_r$ property transfers along a ring equivalence of fields. -/
theorem RingEquiv.isCr {r : ℕ} {K L : Type*} [Field K] [Field L] [Field.IsCr r K]
    (e : K ≃+* L) : Field.IsCr r L where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    obtain ⟨w, hw0, hweval⟩ := Field.IsCr.exists_ne_zero_eval_eq_zero (r := r) (n := n) (d := d)
      hd hdn (hf.map (e.symm : L →+* K))
    refine ⟨e ∘ w, fun h ↦ hw0 (funext fun i ↦ e.injective (by simpa using congr_fun h i)), ?_⟩
    rw [eval_comp_ringEquiv e w f, hweval, map_zero]

/-- Two ring-equivalent fields are simultaneously $C_r$. -/
theorem RingEquiv.isCr_iff {r : ℕ} {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    Field.IsCr r K ↔ Field.IsCr r L :=
  ⟨fun h ↦ @RingEquiv.isCr r K L _ _ h e, fun h ↦ @RingEquiv.isCr r L K _ _ h e.symm⟩

/-- Lang's $C_r$ property transfers along an algebra equivalence of fields. -/
theorem AlgEquiv.isCr {r : ℕ} {R K L : Type*} [CommSemiring R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Field.IsCr r K] (e : K ≃ₐ[R] L) : Field.IsCr r L :=
  e.toRingEquiv.isCr

/-- Two algebra-equivalent fields are simultaneously $C_r$. -/
theorem AlgEquiv.isCr_iff {r : ℕ} {R K L : Type*} [CommSemiring R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L) : Field.IsCr r K ↔ Field.IsCr r L :=
  e.toRingEquiv.isCr_iff

/-- Lang's strong $C_r$ property transfers along a ring equivalence of fields. -/
theorem RingEquiv.isStrongCr {r : ℕ} {K L : Type*} [Field K] [Field L] [Field.IsStrongCr r K]
    (e : K ≃+* L) : Field.IsStrongCr r L where
  exists_ne_zero_eval_eq_zero {m n} d f hd hdn hf := by
    obtain ⟨w, hw0, hweval⟩ := Field.IsStrongCr.exists_ne_zero_eval_eq_zero (r := r) (m := m)
      (n := n) d (fun j ↦ MvPolynomial.map (e.symm : L →+* K) (f j)) hd hdn
      (fun j ↦ (hf j).map (e.symm : L →+* K))
    refine ⟨e ∘ w, fun h ↦ hw0 (funext fun i ↦ e.injective (by simpa using congr_fun h i)),
      fun j ↦ ?_⟩
    rw [eval_comp_ringEquiv e w (f j), hweval j, map_zero]

/-- Two ring-equivalent fields are simultaneously strongly $C_r$. -/
theorem RingEquiv.isStrongCr_iff {r : ℕ} {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    Field.IsStrongCr r K ↔ Field.IsStrongCr r L :=
  ⟨fun h ↦ @RingEquiv.isStrongCr r K L _ _ h e, fun h ↦ @RingEquiv.isStrongCr r L K _ _ h e.symm⟩

/-- Lang's strong $C_r$ property transfers along an algebra equivalence of fields. -/
theorem AlgEquiv.isStrongCr {r : ℕ} {R K L : Type*} [CommSemiring R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Field.IsStrongCr r K] (e : K ≃ₐ[R] L) : Field.IsStrongCr r L :=
  e.toRingEquiv.isStrongCr

/-- Two algebra-equivalent fields are simultaneously strongly $C_r$. -/
theorem AlgEquiv.isStrongCr_iff {r : ℕ} {R K L : Type*} [CommSemiring R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L) : Field.IsStrongCr r K ↔ Field.IsStrongCr r L :=
  e.toRingEquiv.isStrongCr_iff

end Equiv

namespace Field

section FintypeAndFinite

/-- Over a $C_r$ field `K`, every homogeneous polynomial of positive degree `d` indexed by a finite
type `ι` with `d ^ r < Fintype.card ι` admits a nonzero zero in `ι → K`. -/
theorem IsCr.exists_ne_zero_eval_eq_zero_of_fintype {r : ℕ} {K ι : Type*} [Field K] [IsCr r K]
    [Fintype ι] {d : ℕ} (hd : 0 < d) (hcard : d ^ r < Fintype.card ι) {f : MvPolynomial ι K}
    (hf : f.IsHomogeneous d) : ∃ v : ι → K, v ≠ 0 ∧ MvPolynomial.eval v f = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨w, hw0, hweval⟩ :=
    IsCr.exists_ne_zero_eval_eq_zero (r := r) hd hcard (hf.rename_isHomogeneous (f := e))
  exact ⟨w ∘ e, fun h ↦ hw0 (funext fun j ↦ by simpa using congr_fun h (e.symm j)),
    by rwa [← MvPolynomial.eval_rename]⟩

/-- Finite-index invariance of Lang's $C_r$ condition across any universe `v`. -/
theorem isCr_iff_forall_fintype (r : ℕ) (K : Type u) [Field K] :
    IsCr r K ↔ ∀ (ι : Type v) [Fintype ι] ⦃d : ℕ⦄, 0 < d → d ^ r < Fintype.card ι →
      ∀ ⦃f : MvPolynomial ι K⦄, f.IsHomogeneous d →
        ∃ v : ι → K, v ≠ 0 ∧ MvPolynomial.eval v f = 0 := by
  refine ⟨fun _ ι _ d hd hcard f hf ↦ IsCr.exists_ne_zero_eval_eq_zero_of_fintype hd hcard hf,
    fun h ↦ ⟨fun {n d} hd hdn {f} hf ↦ ?_⟩⟩
  obtain ⟨w, hw0, hweval⟩ := h (ULift.{v} (Fin n)) hd (by simpa using hdn)
    (hf.rename_isHomogeneous (f := Equiv.ulift.symm))
  exact ⟨w ∘ Equiv.ulift.symm, fun h0 ↦ hw0 (funext fun j ↦ congr_fun h0 j.down),
    by rwa [← MvPolynomial.eval_rename]⟩

/-- Over a $C_1$ field `K`, every homogeneous polynomial of positive degree `d` indexed by a finite
type `ι` with `d < Fintype.card ι` admits a nonzero zero in `ι → K`. -/
theorem IsC1.exists_ne_zero_eval_eq_zero_of_fintype {K ι : Type*} [Field K] [IsC1 K] [Fintype ι]
    {d : ℕ} (hd : 0 < d) (hcard : d < Fintype.card ι) {f : MvPolynomial ι K}
    (hf : f.IsHomogeneous d) : ∃ v : ι → K, v ≠ 0 ∧ MvPolynomial.eval v f = 0 :=
  IsCr.exists_ne_zero_eval_eq_zero_of_fintype (r := 1) hd (by simpa using hcard) hf

/-- Finite-index invariance of quasi-algebraic closure (`Field.IsC1`) across any universe `v`. -/
theorem isC1_iff_forall_fintype (K : Type u) [Field K] :
    IsC1 K ↔ ∀ (ι : Type v) [Fintype ι] ⦃d : ℕ⦄, 0 < d → d < Fintype.card ι →
      ∀ ⦃f : MvPolynomial ι K⦄, f.IsHomogeneous d →
        ∃ v : ι → K, v ≠ 0 ∧ MvPolynomial.eval v f = 0 := by
  simpa [pow_one] using (isCr_one_iff_isC1 K).symm.trans (isCr_iff_forall_fintype.{u, v} 1 K)

/-- Over a strongly $C_r$ field `K`, every finite family of homogeneous forms indexed by finite
types `ι` and `σ` with `(∑ j : ι, d j ^ r) < Fintype.card σ` admits a common nonzero zero. -/
theorem IsStrongCr.exists_ne_zero_eval_eq_zero_of_fintype {r : ℕ} {K ι σ : Type*} [Field K]
    [IsStrongCr r K] [Fintype ι] [Fintype σ] (d : ι → ℕ) (f : ι → MvPolynomial σ K)
    (hd : ∀ j, 0 < d j) (hsum : (∑ j : ι, d j ^ r) < Fintype.card σ)
    (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    ∃ v : σ → K, v ≠ 0 ∧ ∀ j, MvPolynomial.eval v (f j) = 0 := by
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hsum' : (∑ k : Fin (Fintype.card ι), d (eι.symm k) ^ r) < Fintype.card σ := by
    rwa [Fintype.sum_equiv eι.symm _ (fun j ↦ d j ^ r) fun _ ↦ rfl]
  obtain ⟨w, hw0, hweval⟩ := IsStrongCr.exists_ne_zero_eval_eq_zero (r := r)
    (fun k ↦ d (eι.symm k)) (fun k ↦ MvPolynomial.rename eσ (f (eι.symm k)))
    (fun k ↦ hd (eι.symm k)) hsum' (fun k ↦ (hf (eι.symm k)).rename_isHomogeneous)
  refine ⟨w ∘ eσ, fun h0 ↦ hw0 (funext fun i ↦ by simpa using congr_fun h0 (eσ.symm i)),
    fun j ↦ ?_⟩
  have hj := hweval (eι j)
  simpa [MvPolynomial.eval_rename] using hj

/-- Finite-index invariance of Lang's strong $C_r$ condition across any universe `v`. -/
theorem isStrongCr_iff_forall_fintype (r : ℕ) (K : Type u) [Field K] :
    IsStrongCr r K ↔ ∀ (ι σ : Type v) [Fintype ι] [Fintype σ] (d : ι → ℕ)
      (f : ι → MvPolynomial σ K), (∀ j, 0 < d j) → (∑ j : ι, d j ^ r) < Fintype.card σ →
      (∀ j, (f j).IsHomogeneous (d j)) →
        ∃ v : σ → K, v ≠ 0 ∧ ∀ j, MvPolynomial.eval v (f j) = 0 := by
  refine ⟨fun _ ι σ _ _ d f hd hsum hf ↦
    IsStrongCr.exists_ne_zero_eval_eq_zero_of_fintype d f hd hsum hf,
    fun h ↦ ⟨fun {m n} d f hd hsum hf ↦ ?_⟩⟩
  let eι : ULift.{v} (Fin m) ≃ Fin m := Equiv.ulift
  let eσ : ULift.{v} (Fin n) ≃ Fin n := Equiv.ulift
  have hsum' : (∑ j : ULift.{v} (Fin m), d (eι j) ^ r) < Fintype.card (ULift.{v} (Fin n)) := by
    simpa [Fintype.sum_equiv eι (fun j ↦ d (eι j) ^ r) (fun j ↦ d j ^ r) fun _ ↦ rfl] using hsum
  obtain ⟨w, hw0, hweval⟩ := h (ULift.{v} (Fin m)) (ULift.{v} (Fin n)) (fun j ↦ d (eι j))
    (fun j ↦ MvPolynomial.rename eσ.symm (f (eι j))) (fun j ↦ hd (eι j)) hsum'
    (fun j ↦ (hf (eι j)).rename_isHomogeneous)
  refine ⟨w ∘ eσ.symm, fun h0 ↦ hw0 (funext fun i ↦ congr_fun h0 (eσ i)), fun j ↦ ?_⟩
  have hj := hweval (eι.symm j)
  simpa [MvPolynomial.eval_rename] using hj

/-- **Chevalley–Warning Theorem (Strong $C_1$ Form)**: every finite field is strongly $C_1$. -/
theorem IsStrongCr.of_finite (K : Type*) [Field K] [Finite K] : IsStrongCr 1 K where
  exists_ne_zero_eval_eq_zero {m n} d f hd hsum hf := by
    classical
    cases nonempty_fintype K
    let p := ringChar K
    have hdeg : (∑ j : Fin m, (f j).totalDegree) < Fintype.card (Fin n) := by
      simpa using lt_of_le_of_lt
        (Finset.sum_le_sum fun j _ ↦ by simpa using (hf j).totalDegree_le) hsum
    have hdvd : p ∣ Fintype.card { x : Fin n → K // ∀ j, MvPolynomial.eval x (f j) = 0 } := by
      convert char_dvd_card_solutions_of_fintype_sum_lt p hdeg
    let z0 : { x : Fin n → K // ∀ j, MvPolynomial.eval x (f j) = 0 } :=
      ⟨0, fun j ↦ (hf j).eval_zero (hd j)⟩
    have hcard : 1 < Fintype.card { x : Fin n → K // ∀ j, MvPolynomial.eval x (f j) = 0 } :=
      lt_of_lt_of_le Nat.one_lt_two ((CharP.char_is_prime K p).two_le.trans
        (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨z0⟩) hdvd))
    obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card hcard z0
    exact ⟨z.1, fun h ↦ hz (Subtype.ext h), z.2⟩

/-- Low-priority instance making every finite field strongly $C_1$. -/
instance (priority := 100) instIsStrongCrOneOfFinite (K : Type*) [Field K] [Finite K] :
    IsStrongCr 1 K := IsStrongCr.of_finite K

end FintypeAndFinite

/-! ### Non-semireality, ordered-field obstructions, and Artin–Schreier rigidity -/

section NonrealAndRigidity

/-- In every quasi-algebraically closed ($C_1$) field `K`, `-1` is a sum of two squares. -/
theorem IsC1.exists_sq_add_sq_eq_neg_one (K : Type*) [Field K] [IsC1 K] :
    ∃ a b : K, a ^ 2 + b ^ 2 = -1 := by
  let f : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2
  have hf : f.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X_pow (R := K) (0 : Fin 3) 2).add
      (MvPolynomial.isHomogeneous_X_pow (R := K) (1 : Fin 3) 2)).add
      (MvPolynomial.isHomogeneous_X_pow (R := K) (2 : Fin 3) 2)
  obtain ⟨v, hv0, hveval⟩ :=
    IsC1.exists_ne_zero_eval_eq_zero (by omega : 0 < 2) (by omega : 2 < 3) hf
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by simpa [f] using hveval
  by_cases h2 : v 2 = 0
  · rw [h2, zero_pow two_ne_zero, add_zero] at hsum
    by_cases h1 : v 1 = 0
    · rw [h1, zero_pow two_ne_zero, add_zero] at hsum
      have h0 : v 0 = 0 := sq_eq_zero_iff.mp hsum
      exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hv0
    · refine ⟨v 0 / v 1, 0, ?_⟩
      rw [zero_pow two_ne_zero, add_zero, div_pow, div_eq_iff (pow_ne_zero 2 h1)]
      linear_combination hsum
  · refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 h2)]
    linear_combination hsum

/-- No semireal field satisfies Lang's $C_r$ condition at any level `r : ℕ`, witnessed by the
diagonal quadratic form `∑ i : Fin (2 ^ r + 1), X_i ^ 2` of degree `2` in `2 ^ r + 1` variables. -/
theorem not_isCr_of_isSemireal (r : ℕ) (K : Type*) [Field K] [IsSemireal K] : ¬ IsCr r K := by
  intro hCr
  let n : ℕ := 2 ^ r + 1
  let f : MvPolynomial (Fin n) K := ∑ i : Fin n, MvPolynomial.X i ^ 2
  obtain ⟨v, hv0, hveval⟩ := hCr.exists_ne_zero_eval_eq_zero zero_lt_two (Nat.lt_succ_self (2 ^ r))
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i 2 :
      f.IsHomogeneous 2)
  have hsum : ∑ i : Fin n, v i ^ 2 = 0 := by simpa [f] using hveval
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by by_contra! hall; exact hv0 (funext hall)
  have hsplit : v i₀ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, v i ^ 2 = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ v i ^ 2) (Finset.mem_univ i₀), hsum]
  have hone : 1 + ∑ i ∈ Finset.univ.erase i₀, (v i / v i₀) ^ 2 = 0 := by
    rw [← inv_mul_cancel₀ (pow_ne_zero 2 hi₀),
      show ∑ i ∈ Finset.univ.erase i₀, (v i / v i₀) ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀, (v i₀ ^ 2)⁻¹ * v i ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow, div_eq_inv_mul],
      ← Finset.mul_sum, ← mul_add, hsplit, mul_zero]
  exact IsSemireal.one_add_ne_zero (IsSumSq.sum_sq _ _) hone

/-- No strictly ordered field satisfies `Field.IsCr r` for any `r : ℕ`. -/
theorem not_isCr_of_isStrictOrderedRing (r : ℕ) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ¬ IsCr r K := not_isCr_of_isSemireal r K

/-- No real-closed field satisfies `Field.IsCr r` for any `r : ℕ`. -/
theorem not_isCr_of_isRealClosed (r : ℕ) (K : Type*) [Field K] [IsRealClosed K] : ¬ IsCr r K :=
  not_isCr_of_isSemireal r K

/-- No quasi-algebraically closed ($C_1$) field is semireal. -/
theorem IsC1.not_isSemireal (K : Type*) [Field K] [IsC1 K] : ¬ IsSemireal K :=
  fun _ ↦ not_isCr_of_isSemireal 1 K inferInstance

/-- No quasi-algebraically closed ($C_1$) field is real closed. -/
theorem IsC1.not_isRealClosed (K : Type*) [Field K] [IsC1 K] : ¬ IsRealClosed K :=
  fun hrc ↦ IsC1.not_isSemireal K hrc.toIsSemireal

/-- The field `ℝ` of real numbers is not $C_r$ for any `r : ℕ`. -/
theorem _root_.Real.not_isCr (r : ℕ) : ¬ Field.IsCr r ℝ := Field.not_isCr_of_isSemireal r ℝ

/-- The field `ℚ` of rational numbers is not $C_r$ for any `r : ℕ`. -/
theorem _root_.Rat.not_isCr (r : ℕ) : ¬ Field.IsCr r ℚ := Field.not_isCr_of_isSemireal r ℚ

/-- **Artin–Schreier Rigidity for $C_1$ Fields (degree)**: if an algebraically closed field `C` is
finite-dimensional over a $C_1$ field `K`, then `[C : K] = 1`. -/
theorem IsC1.finrank_eq_one_of_isAlgClosed {K C : Type*} [Field K] [IsC1 K] [Field C]
    [Algebra K C] [IsAlgClosed C] [FiniteDimensional K C] : Module.finrank K C = 1 := by
  by_contra hne
  exact IsC1.not_isRealClosed K (IsAlgClosed.isRealClosed_of_finrank_ne_one (C := C) hne)

/-- **Artin–Schreier Rigidity for $C_1$ Fields**: a $C_1$ field `K` over which some algebraically
closed field `C` is finite-dimensional is already algebraically closed. -/
theorem IsC1.isAlgClosed_of_finiteDimensional {K C : Type*} [Field K] [IsC1 K] [Field C]
    [Algebra K C] [IsAlgClosed C] [FiniteDimensional K C] : IsAlgClosed K := by
  have h1 : Module.finrank K C = 1 := IsC1.finrank_eq_one_of_isAlgClosed (C := C)
  have hsurj : Function.Surjective (algebraMap K C) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1).2
  refine IsAlgClosed.of_exists_root K fun p _ hp ↦ ?_
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero C p (ne_of_gt hp.degree_pos)
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, (algebraMap K C).injective (by simpa [Polynomial.aeval_algebraMap_apply] using hy)⟩

end NonrealAndRigidity

end Field

/-! ### Linear coefficient pushforward, left-multiplication matrix, and normic forms -/

namespace MvPolynomial

section MapLinear

variable {R S T σ : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [Module R S] [Module R T]

/-- Coefficientwise pushforward of multivariate polynomials along an `R`-linear map `φ : S →ₗ[R] T`,
sending `∑ u, c_u X^u` to `∑ u, φ(c_u) X^u`. -/
noncomputable def mapLinear (φ : S →ₗ[R] T) : MvPolynomial σ S →ₗ[R] MvPolynomial σ T where
  toFun P := AddMonoidAlgebra.map φ.toAddMonoidHom P
  map_add' P Q := AddMonoidAlgebra.map_add φ.toAddMonoidHom P Q
  map_smul' r P := by
    ext u; change φ ((r • P).coeff u) = r • φ (P.coeff u); rw [MvPolynomial.coeff_smul, map_smul]

/-- The `u`-th coefficient of `MvPolynomial.mapLinear φ P` is `φ (P.coeff u)`. -/
@[simp, grind =]
theorem coeff_mapLinear (φ : S →ₗ[R] T) (P : MvPolynomial σ S) (u : σ →₀ ℕ) :
    (mapLinear φ P).coeff u = φ (P.coeff u) := by rfl

/-- Explicit monomial-sum formula for `MvPolynomial.mapLinear`. -/
theorem mapLinear_def (φ : S →ₗ[R] T) (P : MvPolynomial σ S) :
    mapLinear φ P = ∑ u ∈ P.support, monomial u (φ (P.coeff u)) := by
  classical
  ext u; rw [coeff_mapLinear, coeff_sum]; simp only [coeff_monomial]
  by_cases hu : u ∈ P.support
  · rw [Finset.sum_eq_single u (fun v _ hvu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hvu)
      fun h ↦ absurd hu h]; simp
  · rw [Finset.sum_eq_zero fun v hv ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_of_not_mem hv hu),
      notMem_support_iff.mp hu, map_zero]

/-- `MvPolynomial.mapLinear φ` maps a monomial `monomial u c` to `monomial u (φ c)`. -/
@[simp]
theorem mapLinear_monomial (φ : S →ₗ[R] T) (u : σ →₀ ℕ) (c : S) :
    mapLinear φ (monomial u c) = monomial u (φ c) :=
  AddMonoidAlgebra.map_single φ.toAddMonoidHom c u

/-- `MvPolynomial.mapLinear φ` maps a constant polynomial `C c` to `C (φ c)`. -/
@[simp]
theorem mapLinear_C (φ : S →ₗ[R] T) (c : S) :
    mapLinear φ (C c : MvPolynomial σ S) = C (φ c) := mapLinear_monomial φ 0 c

/-- Coefficientwise linear pushforward preserves homogeneity of every degree `d`. -/
theorem IsHomogeneous.mapLinear {d : ℕ} {P : MvPolynomial σ S} (hP : P.IsHomogeneous d)
    (φ : S →ₗ[R] T) : (MvPolynomial.mapLinear φ P).IsHomogeneous d :=
  fun _ hu ↦ hP fun h0 ↦ hu (by simp [h0])

end MapLinear

/-- Evaluating `mapLinear φ P` at `x : σ → R` agrees with applying `φ : S →ₗ[R] R` after evaluating
`P` at `algebraMap R S ∘ x`. -/
theorem eval_mapLinear {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (φ : S →ₗ[R] R) (P : MvPolynomial σ S) (x : σ → R) :
    eval x (mapLinear φ P) = φ (eval (algebraMap R S ∘ x) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [mapLinear_monomial, eval_monomial, eval_monomial]
    have hprod : (∏ a ∈ u.support, (algebraMap R S (x a)) ^ u a) =
        algebraMap R S (∏ a ∈ u.support, x a ^ u a) := by simp [map_prod, map_pow]
    change φ c * (∏ a ∈ u.support, x a ^ u a) =
      φ (c * ∏ a ∈ u.support, (algebraMap R S (x a)) ^ u a)
    rw [hprod, mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, hP, hQ]

/-- Given an `R`-basis `b` of a commutative `R`-algebra `S` and `P : MvPolynomial σ S`,
`MvPolynomial.leftMulMatrix b P` applies the `(i, j)`-coordinate of left multiplication in `b`
coefficientwise to `P`. -/
noncomputable def leftMulMatrix {R S ι σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (b : Module.Basis ι R S) (P : MvPolynomial σ S) : Matrix ι ι (MvPolynomial σ R) :=
  Matrix.of fun i j ↦
    mapLinear ((Finsupp.lapply i).comp (b.repr.toLinearMap.comp (LinearMap.mulRight R (b j)))) P

/-- Explicit matrix formula for `MvPolynomial.leftMulMatrix`. -/
theorem leftMulMatrix_def {R S ι σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (b : Module.Basis ι R S) (P : MvPolynomial σ S) :
    leftMulMatrix b P = Matrix.of fun i j ↦ mapLinear ((Finsupp.lapply i).comp
      (b.repr.toLinearMap.comp (LinearMap.mulRight R (b j)))) P := by rfl

/-- The `(i, j)`-entry of `MvPolynomial.leftMulMatrix b P` is the coefficientwise pushforward of `P`
along the `(i, j)`-coordinate of left multiplication in the basis `b`. -/
@[simp, grind =]
theorem leftMulMatrix_apply {R S ι σ : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (b : Module.Basis ι R S) (P : MvPolynomial σ S) (i j : ι) :
    leftMulMatrix b P i j = mapLinear ((Finsupp.lapply i).comp
      (b.repr.toLinearMap.comp (LinearMap.mulRight R (b j)))) P := by rfl

/-- If every entry of a square matrix `M : Matrix ι ι (MvPolynomial σ R)` is homogeneous of degree
`d`, then `M.det` is homogeneous of degree `Fintype.card ι * d`. -/
theorem det_isHomogeneous_of_entries {R ι σ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (M : Matrix ι ι (MvPolynomial σ R)) (hM : ∀ i j, (M i j).IsHomogeneous d) :
    M.det.IsHomogeneous (Fintype.card ι * d) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  have hprod : (∏ i : ι, M (τ i) i).IsHomogeneous (Fintype.card ι * d) := by
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      IsHomogeneous.prod Finset.univ (fun i ↦ M (τ i) i) (fun _ ↦ d) (fun i _ ↦ hM (τ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;> simp [hτ, hprod, hprod.neg]

/-- If `P : MvPolynomial σ S` is homogeneous of degree `d`, then `(leftMulMatrix b P).det` is
homogeneous of degree `Fintype.card ι * d`. -/
theorem IsHomogeneous.det_leftMulMatrix {R S ι σ : Type*} [CommRing R] [CommSemiring S]
    [Algebra R S] [Fintype ι] [DecidableEq ι] {d : ℕ} (b : Module.Basis ι R S)
    {P : MvPolynomial σ S} (hP : P.IsHomogeneous d) :
    (leftMulMatrix b P).det.IsHomogeneous (Fintype.card ι * d) :=
  det_isHomogeneous_of_entries (leftMulMatrix b P) fun _ _ ↦ hP.mapLinear _

/-- Evaluating `(leftMulMatrix b P).det` at `x : σ → R` computes the algebra norm of
`eval (algebraMap R S ∘ x) P`. -/
@[simp]
theorem eval_det_leftMulMatrix {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (P : MvPolynomial σ S) (x : σ → R) :
    eval x (leftMulMatrix b P).det = Algebra.norm R (eval (algebraMap R S ∘ x) P) := by
  rw [(eval x).map_det (leftMulMatrix b P), Algebra.norm_eq_matrix_det b]
  congr 1; ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, leftMulMatrix_apply, eval_mapLinear,
    Algebra.leftMulMatrix_eq_repr_mul]
  rfl

end MvPolynomial

/-- Over any field `K` that is not algebraically closed, there exists `e ≥ 2` such that for every
`k : ℕ` there exists an anisotropic homogeneous polynomial `Φ` of degree `e ^ k` in `e ^ k`
variables over `K`. -/
theorem IsAlgClosed.exists_anisotropic_pow_of_not_isAlgClosed {K : Type*} [Field K]
    (hK : ¬ IsAlgClosed K) :
    ∃ e : ℕ, 2 ≤ e ∧ ∀ k : ℕ, ∃ Φ : MvPolynomial (Fin (e ^ k)) K,
      Φ.IsHomogeneous (e ^ k) ∧ ∀ y : Fin (e ^ k) → K, (MvPolynomial.eval y Φ = 0 ↔ y = 0) := by
  have hex : ∃ q : Polynomial K, q.Monic ∧ Irreducible q ∧ ∀ x : K, Polynomial.eval x q ≠ 0 := by
    by_contra! hall; exact hK (IsAlgClosed.of_exists_root K hall)
  obtain ⟨q, hq_monic, hq_irr, hq_noroot⟩ := hex
  let e : ℕ := q.natDegree
  have he2 : 2 ≤ e := by
    have hpos : 0 < e := hq_irr.natDegree_pos
    by_contra! hlt
    have he1 : q.natDegree = 1 := by omega
    have h1 : q.coeff 1 = 1 := by rw [← he1, Polynomial.coeff_natDegree, hq_monic.leadingCoeff]
    have hq_eq : q = Polynomial.X + Polynomial.C (q.coeff 0) := by
      simpa [h1] using Polynomial.eq_X_add_C_of_natDegree_le_one he1.le
    exact hq_noroot (-q.coeff 0) (by simpa using congr_arg (Polynomial.eval (-q.coeff 0)) hq_eq)
  have hq_fact : Fact (Irreducible q) := ⟨hq_irr⟩
  let pb : PowerBasis K (AdjoinRoot q) := AdjoinRoot.powerBasis hq_irr.ne_zero
  have hq_fin : Module.Finite K (AdjoinRoot q) := pb.finite
  let b : Module.Basis (Fin e) K (AdjoinRoot q) :=
    pb.basis.reindex (finCongr (AdjoinRoot.powerBasis_dim hq_irr.ne_zero))
  let P₁ : MvPolynomial (Fin e) (AdjoinRoot q) :=
    ∑ j : Fin e, MvPolynomial.C (b j) * MvPolynomial.X j
  have hP₁ : P₁.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ MvPolynomial.isHomogeneous_C_mul_X (b j) j
  let Φ₁ : MvPolynomial (Fin e) K := (MvPolynomial.leftMulMatrix b P₁).det
  have hΦ₁_hom : Φ₁.IsHomogeneous e := by simpa using hP₁.det_leftMulMatrix b
  have hΦ₁_aniso (y : Fin e → K) : MvPolynomial.eval y Φ₁ = 0 ↔ y = 0 := by
    rw [MvPolynomial.eval_det_leftMulMatrix, Algebra.norm_eq_zero_iff,
      show MvPolynomial.eval (algebraMap K (AdjoinRoot q) ∘ y) P₁ = ∑ j : Fin e, y j • b j by
        simp [P₁, map_sum, Algebra.smul_def, mul_comm]]
    exact ⟨fun hsum ↦ funext (Fintype.linearIndependent_iff.mp b.linearIndependent y hsum),
      fun hy ↦ by simp [hy]⟩
  refine ⟨e, he2, fun k ↦ ?_⟩
  induction k with
  | zero =>
    let e0 : Fin (e ^ 0) ≃ Fin 1 := finCongr (pow_zero e)
    refine ⟨MvPolynomial.X (e0.symm 0), MvPolynomial.isHomogeneous_X K _, fun y ↦ ?_⟩
    rw [MvPolynomial.eval_X]
    exact ⟨fun h0 ↦ funext fun i ↦ e0.injective (Subsingleton.elim (e0 i) (e0 (e0.symm 0))) ▸ h0,
      fun hy ↦ congr_fun hy _⟩
  | succ k ih =>
    obtain ⟨Φk, hΦk_hom, hΦk_aniso⟩ := ih
    let eqv : Fin e × Fin (e ^ k) ≃ Fin (e ^ (k + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ' e k).symm)
    let block : Fin e → MvPolynomial (Fin (e ^ (k + 1))) K :=
      fun j ↦ MvPolynomial.rename (fun t ↦ eqv (j, t)) Φk
    refine ⟨MvPolynomial.aeval block Φ₁, ?_, fun w ↦ ?_⟩
    · have hhom := hΦ₁_hom.aeval block fun _ ↦ hΦk_hom.rename_isHomogeneous
      rwa [Nat.mul_comm (e ^ k) e, ← pow_succ'] at hhom
    · rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc,
        hΦ₁_aniso]
      simp only [funext_iff, Function.comp_apply, Pi.zero_apply, block, MvPolynomial.eval_rename,
        hΦk_aniso]
      exact ⟨fun hall idx ↦ by obtain ⟨⟨j, t⟩, rfl⟩ := eqv.surjective idx; exact hall j t,
        fun hw j t ↦ hw (eqv (j, t))⟩

/-! ### Lang–Nagata multi-form theorem -/

namespace Field

section LangNagata

private lemma pow_add_one_ge_add_mul_pow (u : ℕ) :
    ∀ k : ℕ, u ^ (k + 1) + (k + 1) * u ^ k ≤ (u + 1) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    let p : ℕ := u ^ k
    have hp1 : u ^ (k + 1) = p * u := pow_succ u k
    calc u ^ (k + 2) + (k + 2) * u ^ (k + 1)
      _ = p * u * u + (k + 2) * (p * u) := by rw [pow_succ, hp1]
      _ ≤ (p * u + (k + 1) * p) * (u + 1) := by
          rw [show (p * u + (k + 1) * p) * (u + 1) =
              p * u * u + (k + 2) * (p * u) + (k + 1) * p by ring]
          exact Nat.le_add_right _ _
      _ = (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) := by rw [hp1]
      _ ≤ (u + 1) ^ (k + 1) * (u + 1) := Nat.mul_le_mul_right _ (pow_add_one_ge_add_mul_pow u k)
      _ = (u + 1) ^ (k + 2) := (pow_succ (u + 1) (k + 1)).symm

private lemma two_mul_pow_self_le_succ_pow {u : ℕ} (hu : 1 ≤ u) :
    2 * u ^ u ≤ (u + 1) ^ u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  simpa [pow_succ', two_mul] using pow_add_one_ge_add_mul_pow (k + 1) k

private lemma exists_anisotropic_tensor_pow {K : Type*} [Field K] {s n d : ℕ}
    (F : Fin s → MvPolynomial (Fin n) K) (hF_hom : ∀ i, (F i).IsHomogeneous d)
    (hF_aniso : ∀ v : Fin n → K, (∀ i, MvPolynomial.eval v (F i) = 0) → v = 0) :
    ∀ t : ℕ, 1 ≤ t → ∃ G : Fin (s ^ t) → MvPolynomial (Fin (n ^ t)) K,
      (∀ j, (G j).IsHomogeneous (d ^ t)) ∧
      (∀ w : Fin (n ^ t) → K, (∀ j, MvPolynomial.eval w (G j) = 0) → w = 0) := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0); clear ht
  induction k with
  | zero =>
    let es : Fin (s ^ 1) ≃ Fin s := finCongr (pow_one s)
    let en : Fin (n ^ 1) ≃ Fin n := finCongr (pow_one n)
    refine ⟨fun j ↦ MvPolynomial.rename en.symm (F (es j)), fun j ↦ ?_, fun w hw ↦ ?_⟩
    · have hhom := (hF_hom (es j)).rename_isHomogeneous (f := en.symm); rwa [← pow_one d] at hhom
    · have hv : w ∘ en.symm = 0 := hF_aniso (w ∘ en.symm) fun i ↦ by
        have hwi := hw (es.symm i); dsimp only at hwi
        rwa [es.apply_symm_apply, MvPolynomial.eval_rename] at hwi
      ext idx
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using
        congr_fun hv (en idx)
  | succ k ih =>
    obtain ⟨G, hG_hom, hG_aniso⟩ := ih
    let t := k + 1
    let es : Fin s × Fin (s ^ t) ≃ Fin (s ^ (t + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ' s t).symm)
    let en : Fin n × Fin (n ^ t) ≃ Fin (n ^ (t + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ' n t).symm)
    let H : Fin (s ^ (t + 1)) → MvPolynomial (Fin (n ^ (t + 1))) K := fun idx ↦
      let ij := es.symm idx
      MvPolynomial.aeval (fun b : Fin n ↦ MvPolynomial.rename (fun u ↦ en (b, u)) (G ij.2)) (F ij.1)
    refine ⟨H, fun idx ↦ ?_, fun w hw ↦ ?_⟩
    · have hhom := (hF_hom (es.symm idx).1).aeval
        (fun b : Fin n ↦ MvPolynomial.rename (fun u ↦ en (b, u)) (G (es.symm idx).2))
        (fun _ ↦ (hG_hom (es.symm idx).2).rename_isHomogeneous)
      rwa [Nat.mul_comm (d ^ t) d, ← pow_succ'] at hhom
    · have hmid (j : Fin (s ^ t)) :
          (fun b : Fin n ↦ MvPolynomial.eval (fun u ↦ w (en (b, u))) (G j)) = 0 :=
        hF_aniso _ fun i ↦ by
          have hwij := hw (es (i, j)); dsimp only [H] at hwij
          rw [es.symm_apply_apply, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
            ← MvPolynomial.eval_assoc] at hwij
          simpa only [MvPolynomial.eval_rename, Function.comp_def] using hwij
      ext idx; obtain ⟨⟨b, u⟩, rfl⟩ := en.surjective idx
      exact congr_fun (hG_aniso _ fun j ↦ congr_fun (hmid j) b) u

/-- **Lang–Nagata Multi-Form Theorem** (forward direction): over a $C_r$ field `K`, any family of
`s` homogeneous polynomials of common positive degree `d` in `n > s * d ^ r` variables admits a
common nonzero zero in `Fin n → K`. -/
theorem IsCr.exists_common_ne_zero_eval_eq_zero {r : ℕ} {K : Type*} [Field K] [IsCr r K]
    {s n d : ℕ} (hd : 0 < d) (hsn : s * d ^ r < n)
    (F : Fin s → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d) :
    ∃ v : Fin n → K, v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (F i) = 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have hn0 : 0 < n := by simpa using hsn
    exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun h ⟨0, hn0⟩), fun i ↦ Fin.elim0 i⟩
  by_cases halg : IsAlgClosed K
  · exact MvPolynomial.exists_ne_zero_eval_eq_zero_of_isAlgClosed
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right s (pow_pos hd r)) hsn) (fun _ ↦ hd) hF
  by_contra! hno
  have hF_aniso (v : Fin n → K) (hv : ∀ i, MvPolynomial.eval v (F i) = 0) : v = 0 := by
    by_contra hv0; obtain ⟨i, hi⟩ := hno v hv0; exact hi (hv i)
  let a : ℕ := s * d ^ r
  have ha1 : 1 ≤ a := Nat.mul_pos (Nat.pos_of_ne_zero hs0) (pow_pos hd r)
  let S : ℕ := s ^ a; let D : ℕ := d ^ a; let N : ℕ := n ^ a; let Q : ℕ := D ^ r; let B : ℕ := Q + 1
  obtain ⟨Ga, hGa_hom, hGa_aniso⟩ := exists_anisotropic_tensor_pow F hF hF_aniso a ha1
  have hGa_hom' : ∀ j : Fin S, (Ga j).IsHomogeneous D := hGa_hom
  have hD_pos : 0 < D := pow_pos hd a
  have hQ_pos : 0 < Q := pow_pos hD_pos r
  have hN_pos : 0 < N := pow_pos (lt_of_le_of_lt (Nat.zero_le _) hsn) a
  have hSB_le_N : S * B ≤ N := by
    have haa : a ^ a = S * Q := by
      change (s * d ^ r) ^ a = s ^ a * (d ^ a) ^ r
      rw [Nat.mul_pow s (d ^ r) a, ← Nat.pow_mul d r a, mul_comm r a, Nat.pow_mul d a r]
    calc S * B = S * Q + S * 1 := by dsimp only [B]; ring
      _ ≤ S * Q + S * Q := Nat.add_le_add_left (Nat.mul_le_mul_left S hQ_pos) _
      _ = 2 * a ^ a := by rw [haa, two_mul]
      _ ≤ (a + 1) ^ a := two_mul_pow_self_le_succ_pow ha1
      _ ≤ N := Nat.pow_le_pow_left hsn a
  have hNagata : ∀ m : ℕ, ∃ Hm : Fin S → MvPolynomial (Fin (N * B ^ m)) K,
      (∀ i, (Hm i).IsHomogeneous (D ^ (m + 1))) ∧
      (∀ w : Fin (N * B ^ m) → K, (∀ i, MvPolynomial.eval w (Hm i) = 0) → w = 0) := fun m ↦ by
    induction m with
    | zero =>
      let eV : Fin (N * B ^ 0) ≃ Fin N := finCongr (by simp)
      refine ⟨fun i ↦ MvPolynomial.rename eV.symm (Ga i), fun i ↦ ?_, fun w hw ↦ ?_⟩
      · have hhom := (hGa_hom' i).rename_isHomogeneous (f := eV.symm); rwa [← pow_one D] at hhom
      · have hv : w ∘ eV.symm = 0 := hGa_aniso _ fun i ↦ by
          have hwi := hw i; dsimp only at hwi; rwa [MvPolynomial.eval_rename] at hwi
        ext idx
        simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using
          congr_fun hv (eV idx)
    | succ m ih =>
      obtain ⟨Hm, hHm_hom, hHm_aniso⟩ := ih
      let Vm : ℕ := N * B ^ m
      let eB : Fin B × Fin Vm ≃ Fin (N * B ^ (m + 1)) :=
        finProdFinEquiv.trans (finCongr (by dsimp only [Vm]; ring))
      let eSB : Fin S × Fin B ≃ Fin (S * B) := finProdFinEquiv
      let Ψ : Fin N → MvPolynomial (Fin (N * B ^ (m + 1))) K := fun idx ↦
        if hlt : idx.1 < S * B then
          MvPolynomial.rename (fun u ↦ eB ((eSB.symm ⟨idx.1, hlt⟩).2, u))
            (Hm (eSB.symm ⟨idx.1, hlt⟩).1)
        else 0
      have hΨ_hom (idx : Fin N) : (Ψ idx).IsHomogeneous (D ^ (m + 1)) := by
        dsimp only [Ψ]; split_ifs with hlt
        · exact (hHm_hom _).rename_isHomogeneous
        · exact MvPolynomial.isHomogeneous_zero _ K _
      refine ⟨fun i ↦ MvPolynomial.aeval Ψ (Ga i),
        fun i ↦ (pow_succ' D (m + 1)).symm ▸ Nat.mul_comm (D ^ (m + 1)) D ▸
          (hGa_hom' i).aeval Ψ hΨ_hom, fun w hw ↦ ?_⟩
      have hΨ0 : (fun idx : Fin N ↦ MvPolynomial.eval w (Ψ idx)) = 0 :=
        hGa_aniso _ fun i ↦ by
          have hwi := hw i; dsimp only at hwi
          rwa [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
            ← MvPolynomial.eval_assoc] at hwi
      ext idx; obtain ⟨⟨b, u⟩, rfl⟩ := eB.surjective idx
      refine congr_fun (hHm_aniso (fun u ↦ w (eB (b, u))) fun j ↦ ?_) u
      let kSB : Fin (S * B) := eSB (j, b)
      have hk0 := congr_fun hΨ0 ⟨kSB.1, kSB.2.trans_le hSB_le_N⟩
      dsimp only [Ψ, Pi.zero_apply] at hk0
      rwa [dite_eq_left_of_eq_true (eq_true kSB.2), eSB.symm_apply_apply (j, b),
        MvPolynomial.eval_rename] at hk0
  obtain ⟨e, he2, hΦ⟩ := IsAlgClosed.exists_anisotropic_pow_of_not_isAlgClosed halg
  let E : ℕ := e ^ S
  obtain ⟨ΦS, hΦS_hom, hΦS_aniso⟩ := hΦ S
  have hΦS_hom' : ΦS.IsHomogeneous E := hΦS_hom
  have hS_le_E : S ≤ E := (Nat.lt_two_pow_self (n := S)).le.trans (Nat.pow_le_pow_left he2 S)
  let C : ℕ := E ^ r * Q; let m : ℕ := C * Q
  obtain ⟨Hm, hHm_hom, hHm_aniso⟩ := hNagata m
  let Ψ' : Fin E → MvPolynomial (Fin (N * B ^ m)) K := fun y ↦
    if hy : y.1 < S then Hm ⟨y.1, hy⟩ else 0
  have hΨ'_hom (y : Fin E) : (Ψ' y).IsHomogeneous (D ^ (m + 1)) := by
    dsimp only [Ψ']; split_ifs with hy
    · exact hHm_hom ⟨y.1, hy⟩
    · exact MvPolynomial.isHomogeneous_zero _ K _
  let Gfinal : MvPolynomial (Fin (N * B ^ m)) K := MvPolynomial.aeval Ψ' ΦS
  have hGfinal_hom : Gfinal.IsHomogeneous (E * D ^ (m + 1)) :=
    Nat.mul_comm (D ^ (m + 1)) E ▸ hΦS_hom'.aeval Ψ' hΨ'_hom
  have hdeg_pos : 0 < E * D ^ (m + 1) :=
    Nat.mul_pos (pow_pos (by omega : 0 < e) S) (pow_pos hD_pos (m + 1))
  have hvar_lt : (E * D ^ (m + 1)) ^ r < N * B ^ m := by
    have hpow_eq : (E * D ^ (m + 1)) ^ r = C * Q ^ m := by
      rw [Nat.mul_pow E (D ^ (m + 1)) r, ← Nat.pow_mul D (m + 1) r, mul_comm (m + 1) r,
        Nat.pow_mul D r (m + 1)]
      change E ^ r * Q ^ (m + 1) = (E ^ r * Q) * Q ^ m; rw [pow_succ', mul_assoc]
    have hBm : 2 ^ C * Q ^ m ≤ B ^ m := calc
      2 ^ C * Q ^ m = 2 ^ C * (Q ^ Q) ^ C := by
          change 2 ^ C * Q ^ (C * Q) = 2 ^ C * (Q ^ Q) ^ C; rw [mul_comm C Q, Nat.pow_mul Q Q C]
      _ = (2 * Q ^ Q) ^ C := (Nat.mul_pow 2 (Q ^ Q) C).symm
      _ ≤ ((Q + 1) ^ Q) ^ C := Nat.pow_le_pow_left (two_mul_pow_self_le_succ_pow hQ_pos) C
      _ = B ^ m := by
          change ((Q + 1) ^ Q) ^ C = (Q + 1) ^ (C * Q); rw [← Nat.pow_mul (Q + 1) Q C, mul_comm Q C]
    calc (E * D ^ (m + 1)) ^ r = C * Q ^ m := hpow_eq
      _ < 2 ^ C * Q ^ m := Nat.mul_lt_mul_of_pos_right C.lt_two_pow_self (pow_pos hQ_pos m)
      _ ≤ 1 * B ^ m := by simpa only [one_mul] using hBm
      _ ≤ N * B ^ m := Nat.mul_le_mul_right (B ^ m) hN_pos
  obtain ⟨w, hw0, hweval⟩ :=
    IsCr.exists_ne_zero_eval_eq_zero (r := r) hdeg_pos hvar_lt hGfinal_hom
  have hΨ'0 : (fun y : Fin E ↦ MvPolynomial.eval w (Ψ' y)) = 0 := by
    dsimp only [Gfinal] at hweval
    rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc] at hweval
    exact (hΦS_aniso _).mp hweval
  exact hw0 (hHm_aniso w fun i ↦ by
    have hi := congr_fun hΨ'0 ⟨i.1, i.2.trans_le hS_le_E⟩
    dsimp only [Ψ', Pi.zero_apply] at hi
    rwa [dite_eq_left_of_eq_true (eq_true i.2)] at hi)

/-- **Lang–Nagata Multi-Form Theorem**: a field `K` satisfies $C_r$ if and only if every family of
`s` homogeneous polynomials of common positive degree `d` in `n > s * d ^ r` variables over `K`
admits a common nonzero zero in `Fin n → K`. -/
theorem isCr_iff_multiform (r : ℕ) (K : Type*) [Field K] :
    IsCr r K ↔ ∀ ⦃s n d : ℕ⦄, 0 < d → s * d ^ r < n →
      ∀ (F : Fin s → MvPolynomial (Fin n) K), (∀ i, (F i).IsHomogeneous d) →
        ∃ v : Fin n → K, v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (F i) = 0 := by
  refine ⟨fun _ s n d hd hsn F hF ↦ IsCr.exists_common_ne_zero_eval_eq_zero hd hsn F hF,
    fun h ↦ ⟨fun {n d} hd hdn {f} hf ↦ ?_⟩⟩
  obtain ⟨v, hv0, hvf⟩ := h (s := 1) hd (by simpa using hdn) (fun _ ↦ f) (fun _ ↦ hf)
  exact ⟨v, hv0, hvf 0⟩

end LangNagata

/-! ### Lang's algebraic permanence for $C_r$ and strong $C_r$ fields -/

section AlgebraicPermanence

/-- Finite-dimensional field extensions preserve Lang's $C_r$ condition. -/
theorem IsCr.of_finiteDimensional {r : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsCr r K] [FiniteDimensional K L] : IsCr r L where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    let m : ℕ := Module.finrank K L
    have hm_pos : 0 < m := Module.finrank_pos
    let b : Module.Basis (Fin m) K L := Module.finBasis K L
    let Y : Fin n → MvPolynomial (Fin (n * m)) L := fun i ↦
      ∑ j : Fin m, MvPolynomial.C (b j) * MvPolynomial.X (finProdFinEquiv (i, j))
    have hY_hom (i : Fin n) : (Y i).IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _
      fun j _ ↦ MvPolynomial.isHomogeneous_C_mul_X (b j) (finProdFinEquiv (i, j))
    let P : MvPolynomial (Fin (n * m)) L := MvPolynomial.aeval Y f
    have hP_hom : P.IsHomogeneous d := by simpa only [one_mul] using hf.aeval Y hY_hom
    let β : Fin m → (L →ₗ[K] K) := fun l ↦ (Finsupp.lapply l).comp b.repr.toLinearMap
    have hmn : m * d ^ r < n * m :=
      (Nat.mul_lt_mul_of_pos_left hdn hm_pos).trans_eq (mul_comm m n)
    obtain ⟨z, hz0, hzeval⟩ := IsCr.exists_common_ne_zero_eval_eq_zero hd hmn
      (fun l ↦ MvPolynomial.mapLinear (β l) P) fun l ↦ hP_hom.mapLinear (β l)
    let v : Fin n → L := fun i ↦ ∑ j : Fin m, z (finProdFinEquiv (i, j)) • b j
    have hY_ev : (fun i ↦ MvPolynomial.eval (algebraMap K L ∘ z) (Y i)) = v :=
      funext fun i ↦ by simp [Y, v, map_sum, Algebra.smul_def, mul_comm]
    have hP_eval : MvPolynomial.eval (algebraMap K L ∘ z) P = MvPolynomial.eval v f := by
      dsimp only [P]
      rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc,
        Function.comp_def, hY_ev]
    refine ⟨v, fun hv0 ↦ hz0 <| funext fun idx ↦ ?_, b.repr.injective <| Finsupp.ext fun l ↦ ?_⟩
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
      exact Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun c ↦ z (finProdFinEquiv (i, c))) (congr_fun hv0 i) j
    · rw [map_zero, Finsupp.zero_apply]
      have hl := hzeval l; rwa [MvPolynomial.eval_mapLinear, hP_eval] at hl

/-- **Lang's Algebraic Permanence Theorem ($C_r$ Form)**: every algebraic field extension of a $C_r$
field is a $C_r$ field. -/
theorem IsCr.of_isAlgebraic {r : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsCr r K] [Algebra.IsAlgebraic K L] : IsCr r L where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    classical
    let S : Finset L := f.support.image f.coeff
    let E : IntermediateField K L := IntermediateField.adjoin K (S : Set L)
    have hE_fin : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun c _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := K) c).isIntegral
    have hE_cr : IsCr r E := IsCr.of_finiteDimensional (K := K) (L := E)
    have hmem (s : Fin n →₀ ℕ) (hs : s ∈ f.support) : f.coeff s ∈ E :=
      IntermediateField.subset_adjoin K (S : Set L) (Finset.mem_image_of_mem f.coeff hs)
    let f₀ : MvPolynomial (Fin n) E :=
      ∑ s ∈ f.support.attach, MvPolynomial.monomial s.1 ⟨f.coeff s.1, hmem s.1 s.2⟩
    have hf₀_map : MvPolynomial.map E.val.toRingHom f₀ = f := by
      simp only [f₀, map_sum, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, IntermediateField.coe_val]
      rw [Finset.sum_attach f.support fun s ↦ MvPolynomial.monomial s (f.coeff s)]
      exact f.support_sum_monomial_coeff
    obtain ⟨vE, hvE0, hvE_eval⟩ := IsCr.exists_ne_zero_eval_eq_zero (r := r) hd hdn
      (MvPolynomial.IsHomogeneous.of_map E.val.toRingHom.injective (hf₀_map.symm ▸ hf))
    refine ⟨E.val.toRingHom ∘ vE,
      fun h ↦ hvE0 (funext fun i ↦ E.val.toRingHom.injective (congr_fun h i)), ?_⟩
    rw [← hf₀_map, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp E.val.toRingHom,
      hvE_eval, map_zero]

/-- Finite-dimensional field extensions preserve Lang's strong $C_r$ condition. -/
theorem IsStrongCr.of_finiteDimensional {r : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsStrongCr r K] [FiniteDimensional K L] : IsStrongCr r L where
  exists_ne_zero_eval_eq_zero {m n} d f hd hdn hf := by
    let e : ℕ := Module.finrank K L
    let b : Module.Basis (Fin e) K L := Module.finBasis K L
    let Y : Fin n → MvPolynomial (Fin (n * e)) L := fun i ↦
      ∑ k : Fin e, MvPolynomial.C (b k) * MvPolynomial.X (finProdFinEquiv (i, k))
    have hY_hom (i : Fin n) : (Y i).IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _
      fun k _ ↦ MvPolynomial.isHomogeneous_C_mul_X (b k) (finProdFinEquiv (i, k))
    let P (j : Fin m) : MvPolynomial (Fin (n * e)) L := MvPolynomial.aeval Y (f j)
    have hP_hom (j : Fin m) : (P j).IsHomogeneous (d j) := by
      simpa only [one_mul] using (hf j).aeval Y hY_hom
    let β : Fin e → (L →ₗ[K] K) := fun l ↦ (Finsupp.lapply l).comp b.repr.toLinearMap
    let d' : Fin (m * e) → ℕ := fun idx ↦ d (finProdFinEquiv.symm idx).1
    let F : Fin (m * e) → MvPolynomial (Fin (n * e)) K := fun idx ↦
      MvPolynomial.mapLinear (β (finProdFinEquiv.symm idx).2) (P (finProdFinEquiv.symm idx).1)
    have hsum_lt : (∑ idx : Fin (m * e), d' idx ^ r) < n * e := by
      have hsum_eq : (∑ idx : Fin (m * e), d' idx ^ r) = (∑ j : Fin m, d j ^ r) * e := by
        rw [← finProdFinEquiv.sum_comp]
        simp only [d', Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_mul, mul_comm e]
      exact hsum_eq ▸ Nat.mul_lt_mul_of_pos_right hdn Module.finrank_pos
    obtain ⟨z, hz0, hzeval⟩ := IsStrongCr.exists_ne_zero_eval_eq_zero (r := r) d' F
      (fun idx ↦ hd (finProdFinEquiv.symm idx).1) hsum_lt
      (fun idx ↦ (hP_hom (finProdFinEquiv.symm idx).1).mapLinear _)
    let v : Fin n → L := fun i ↦ ∑ k : Fin e, z (finProdFinEquiv (i, k)) • b k
    have hY_ev : (fun i ↦ MvPolynomial.eval (algebraMap K L ∘ z) (Y i)) = v :=
      funext fun i ↦ by simp [Y, v, map_sum, Algebra.smul_def, mul_comm]
    refine ⟨v, fun hv0 ↦ hz0 <| funext fun idx ↦ ?_,
      fun j ↦ b.repr.injective <| Finsupp.ext fun l ↦ ?_⟩
    · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
      exact Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun c ↦ z (finProdFinEquiv (i, c))) (congr_fun hv0 i) k
    · rw [map_zero, Finsupp.zero_apply]
      have hjl := hzeval (finProdFinEquiv (j, l))
      simp only [F, Equiv.symm_apply_apply] at hjl
      have hP_eval : MvPolynomial.eval (algebraMap K L ∘ z) (P j) = MvPolynomial.eval v (f j) := by
        dsimp only [P]
        rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc,
          Function.comp_def, hY_ev]
      rwa [MvPolynomial.eval_mapLinear, hP_eval] at hjl

/-- **Lang's Algebraic Permanence Theorem (Strong $C_r$ Form)**: if `K` satisfies
`Field.IsStrongCr r K` and `L / K` is an algebraic field extension, then `L` satisfies
`Field.IsStrongCr r L`. -/
theorem IsStrongCr.of_isAlgebraic {r : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsStrongCr r K] [Algebra.IsAlgebraic K L] : IsStrongCr r L where
  exists_ne_zero_eval_eq_zero {m n} d f hd hdn hf := by
    classical
    let S : Finset L := Finset.univ.biUnion fun j : Fin m ↦ (f j).support.image (f j).coeff
    let E : IntermediateField K L := IntermediateField.adjoin K (S : Set L)
    have hE_fin : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun c _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := K) c).isIntegral
    have hE_strong : IsStrongCr r E := IsStrongCr.of_finiteDimensional (K := K) (L := E)
    have hmem (j : Fin m) (s : Fin n →₀ ℕ) (hs : s ∈ (f j).support) : (f j).coeff s ∈ E :=
      IntermediateField.subset_adjoin K (S : Set L)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem (f j).coeff hs⟩)
    let f₀ (j : Fin m) : MvPolynomial (Fin n) E :=
      ∑ s ∈ (f j).support.attach, MvPolynomial.monomial s.1 ⟨(f j).coeff s.1, hmem j s.1 s.2⟩
    have hf₀_map (j : Fin m) : MvPolynomial.map E.val.toRingHom (f₀ j) = f j := by
      simp only [f₀, map_sum, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, IntermediateField.coe_val]
      rw [Finset.sum_attach (f j).support fun s ↦ MvPolynomial.monomial s ((f j).coeff s)]
      exact (f j).support_sum_monomial_coeff
    obtain ⟨vE, hvE0, hvE_eval⟩ := IsStrongCr.exists_ne_zero_eval_eq_zero (r := r) d f₀ hd hdn
      fun j ↦ MvPolynomial.IsHomogeneous.of_map E.val.toRingHom.injective (hf₀_map j ▸ hf j)
    refine ⟨E.val.toRingHom ∘ vE,
      fun h ↦ hvE0 (funext fun i ↦ E.val.toRingHom.injective (congr_fun h i)), fun j ↦ ?_⟩
    rw [← hf₀_map j, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp E.val.toRingHom,
      hvE_eval j, map_zero]

end AlgebraicPermanence

end Field

end
