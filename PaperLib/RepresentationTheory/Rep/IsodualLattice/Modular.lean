module

public import PaperLib.RepresentationTheory.Rep.IsodualLattice.Isometric

/-!
# Modular Euclidean Lattices, Rescaling Normalization, and Fricke Partners

Following Quebbemann, a `ℤ`-submodule `L ⊆ E` of a real inner product space is *`a`-modular*
(`PaperLib.ZLattice.IsModular a L`) if `0 < a` and `L` is isometric to the rescaled dual
lattice `√a • ZLattice.dual L` (equivalently, some `ℝ`-linear similarity `τ : E ≃ₗ[ℝ] E` of
multiplier `a` pulls `L` back to `dual L`, or maps `dual L` onto `L`).

We establish the canonical rescaling equivalence between `a`-modularity of `L` and isoduality of
`(√(√a))⁻¹ • L`, invariance under isometric equivalence and scaling (`c • L` is `(c⁴ a)`-modular if
and only if `L` is `a`-modular), closure under orthogonal direct sums, duality inversion for full
lattices (`dual L` is `a⁻¹`-modular and `√a • dual L` is `a`-modular), and ray uniqueness of the
isodual rescaling factor and modularity parameter in positive finite dimension. From these we derive
the covolume and determinant formulas `covolume L = (√(√a))ⁿ`, `det L = (√a)ⁿ`, and
`(det L)² = aⁿ`, Quebbemann's odd-rank squareness obstruction (`IsSquare ℓ` for integral
`ℓ`-modular full lattices in odd dimension, ruling out prime modularity parameters), level
divisibility `level L ∣ ℓ` for even `ℓ`-modular submodules, exact level `level L = p` and
isometry with the Fricke partner `√(level L) • dual L` for even `p`-modular full lattices at primes
`p`, concrete rank-one witnesses on `√2 ℤ ⊆ ℝ`, and positive and negative full-lattice witnesses in
every nontrivial finite-dimensional real inner product space.

## Main declarations

* `PaperLib.ZLattice.IsModular`: `a`-modularity predicate `0 < a ∧ IsIsometric L (√a • dual L)`.
* `PaperLib.ZLattice.isModular_iff_exists_similarity`,
  `PaperLib.ZLattice.isModular_iff_exists_similarity_map`: characterization via `ℝ`-linear
  similarities `τ : E ≃ₗ[ℝ] E` with `⟪τ x, τ y⟫ = a * ⟪x, y⟫`.
* `PaperLib.ZLattice.isModular_iff_isIsodual_inv_sqrt_sqrt_smul`,
  `PaperLib.ZLattice.isModular_smul_iff`: canonical rescaling to isoduality and fourth-power
  scaling law.
* `PaperLib.ZLattice.eq_of_isIsodual_smul`, `PaperLib.ZLattice.IsModular.eq`: ray uniqueness of
  positive isodual scalings and uniqueness of the modularity parameter in positive finite
  dimension.
* `PaperLib.ZLattice.IsModular.covolume_eq`, `PaperLib.ZLattice.IsModular.det_eq`,
  `PaperLib.ZLattice.IsModular.det_sq_eq`: covolume and determinant formulas for full
  `a`-modular lattices.
* `PaperLib.ZLattice.IsModular.isSquare_of_odd_finrank`,
  `PaperLib.ZLattice.not_isModular_natCast_of_prime_of_odd_finrank`: Quebbemann's odd-rank
  squareness law and prime obstruction.
* `PaperLib.ZLattice.isEven_level_dvd_of_isModular`,
  `PaperLib.ZLattice.isEven_level_eq_of_isModular_prime`,
  `PaperLib.ZLattice.isEven_isIsometric_sqrt_level_smul_dual_of_isModular_prime`: level
  divisibility and isometry with the Fricke partner for even modular lattices.
* `PaperLib.ZLattice.isModular_four_span_sqrt_two`,
  `PaperLib.ZLattice.sqrt_level_smul_dual_span_sqrt_two`,
  `PaperLib.ZLattice.not_isModular_two_span_sqrt_two`,
  `PaperLib.ZLattice.exists_isModular_and_not_isModular`: concrete `√2 ℤ` witnesses and general
  `[Nontrivial]` positive and negative witnesses.
-/

public section

open Module Submodule MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.ZLattice

open _root_.ZLattice

/-! ### Definition and similarity characterizations -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `ℤ`-submodule `L ⊆ E` of a real inner product space is *`a`-modular*
(`PaperLib.ZLattice.IsModular a L`) if `0 < a` and `L` is isometric to the scaled dual lattice
`√a • dual L`. -/
def IsModular (a : ℝ) (L : Submodule ℤ E) : Prop :=
  0 < a ∧ IsIsometric L (√a • dual L)

/-- Definitional expansion of `PaperLib.ZLattice.IsModular`. -/
theorem isModular_def {a : ℝ} {L : Submodule ℤ E} :
    IsModular a L ↔ 0 < a ∧ IsIsometric L (√a • dual L) :=
  Iff.rfl

/-- The modularity parameter `a` of an `a`-modular `ℤ`-submodule is strictly positive. -/
theorem IsModular.pos {a : ℝ} {L : Submodule ℤ E} (h : IsModular a L) : 0 < a :=
  h.1

/-- An `a`-modular `ℤ`-submodule `L` is isometric to `√a • dual L`. -/
theorem IsModular.isIsometric_sqrt_smul_dual {a : ℝ} {L : Submodule ℤ E} (h : IsModular a L) :
    IsIsometric L (√a • dual L) :=
  h.2

/-- No `ℤ`-submodule is `a`-modular for a nonpositive real parameter `a ≤ 0`. -/
theorem not_isModular_of_le_zero {a : ℝ} (ha : a ≤ 0) (L : Submodule ℤ E) : ¬ IsModular a L :=
  fun h ↦ h.pos.not_ge ha

/-- `1`-modularity coincides with isoduality (`PaperLib.ZLattice.IsIsodual`). -/
@[simp, grind =]
theorem isModular_one_iff {L : Submodule ℤ E} : IsModular 1 L ↔ IsIsodual L := by
  rw [isModular_def, isIsodual_def, Real.sqrt_one, one_smul, and_iff_right zero_lt_one]

/-- Every unimodular `ℤ`-submodule is `1`-modular. -/
theorem isModular_one_of_isUnimodular {L : Submodule ℤ E} (h : IsUnimodular L) : IsModular 1 L :=
  isModular_one_iff.mpr (IsUnimodular.isIsodual h)

/-- Pullback similarity characterization of `PaperLib.ZLattice.IsModular`: `L` is `a`-modular
if and only if `0 < a` and some `ℝ`-linear automorphism `τ : E ≃ₗ[ℝ] E` of similarity multiplier
`a` (`⟪τ x, τ y⟫ = a * ⟪x, y⟫`) pulls `L` back to `dual L`. -/
theorem isModular_iff_exists_similarity {a : ℝ} {L : Submodule ℤ E} :
    IsModular a L ↔
      0 < a ∧ ∃ τ : E ≃ₗ[ℝ] E,
        (∀ x y : E, ⟪τ x, τ y⟫ = a * ⟪x, y⟫) ∧
          _root_.ZLattice.comap ℝ L τ.toLinearMap = dual L := by
  rw [isModular_def]
  refine and_congr_right fun ha ↦ ?_
  have hs : 0 < √a := Real.sqrt_pos.mpr ha
  have hs0 : √a ≠ 0 := hs.ne'
  let s : E ≃ₗ[ℝ] E := DistribMulAction.toLinearEquiv ℝ E (Units.mk0 (√a) hs0)
  refine ⟨fun hiso ↦ ?_, fun ⟨τ, hτ_inner, hτ_comap⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := isIsometric_iff_forall_mem.mp hiso
    refine ⟨σ.symm.toLinearEquiv.trans s, fun x y ↦ ?_, ?_⟩
    · simp only [s, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        DistribMulAction.toLinearEquiv_apply, Units.smul_def, Units.val_mk0,
        real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
        ← mul_assoc, Real.mul_self_sqrt ha.le]
    · ext x
      rw [mem_comap]
      change √a • σ.symm x ∈ L ↔ x ∈ dual L
      rw [← hσ (√a • σ.symm x), σ.map_smul, σ.apply_symm_apply, ← SetLike.mem_coe,
        Submodule.coe_pointwise_smul, Set.smul_mem_smul_set_iff₀ hs0, SetLike.mem_coe]
  · let σ : E ≃ₗᵢ[ℝ] E :=
      { τ.symm.trans s with
        norm_map' := fun x ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          change ‖√a • τ.symm x‖ ^ 2 = ‖x‖ ^ 2
          rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Real.sq_sqrt ha.le,
            ← real_inner_self_eq_norm_sq, ← hτ_inner, τ.apply_symm_apply,
            real_inner_self_eq_norm_sq] }
    refine isIsometric_iff_forall_mem.mpr ⟨σ, fun x ↦ ?_⟩
    change √a • τ.symm x ∈ √a • dual L ↔ x ∈ L
    rw [← SetLike.mem_coe, Submodule.coe_pointwise_smul, Set.smul_mem_smul_set_iff₀ hs0,
      SetLike.mem_coe, ← hτ_comap, mem_comap]
    simp

/-- Pushforward similarity characterization of `PaperLib.ZLattice.IsModular`: `L` is `a`-modular
if and only if `0 < a` and some `ℝ`-linear automorphism `τ : E ≃ₗ[ℝ] E` of similarity multiplier
`a` maps `dual L` onto `L`. -/
theorem isModular_iff_exists_similarity_map {a : ℝ} {L : Submodule ℤ E} :
    IsModular a L ↔
      0 < a ∧ ∃ τ : E ≃ₗ[ℝ] E,
        (∀ x y : E, ⟪τ x, τ y⟫ = a * ⟪x, y⟫) ∧
          (dual L).map (τ.toLinearMap.restrictScalars ℤ) = L := by
  rw [isModular_iff_exists_similarity]
  refine and_congr_right fun _ ↦
    exists_congr fun τ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext y
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    refine ⟨?_, fun hy ↦ ⟨τ.symm y, ?_, τ.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← h, mem_comap] at hx
      exact hx
    · rw [← h, mem_comap]
      simpa using hy
  · ext x
    rw [mem_comap]
    have hmem : τ.toLinearMap x ∈ L ↔
        τ.toLinearMap x ∈ (dual L).map (τ.toLinearMap.restrictScalars ℤ) := by
      rw [h]
    rw [hmem]
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    exact ⟨fun ⟨x', hx', hxx'⟩ ↦ τ.injective hxx' ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩

end Defs

/-! ### Canonical rescaling, invariance, closure, and ray uniqueness -/

section Rescaling

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Canonical rescaling to isoduality: for `0 < a`, a `ℤ`-submodule `L ⊆ E` is `a`-modular if and
only if `(√(√a))⁻¹ • L` is isodual. -/
theorem isModular_iff_isIsodual_inv_sqrt_sqrt_smul {a : ℝ} (ha : 0 < a) (L : Submodule ℤ E) :
    IsModular a L ↔ IsIsodual ((√(√a))⁻¹ • L) := by
  have hr : 0 < √(√a) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha)
  rw [isModular_def, and_iff_right ha, isIsodual_def, dual_smul L (inv_ne_zero hr.ne'), inv_inv,
    ← isIsometric_smul_iff (L := (√(√a))⁻¹ • L) (c := √(√a)) hr.ne', smul_inv_smul₀ hr.ne',
    smul_smul, Real.mul_self_sqrt (Real.sqrt_nonneg a)]

/-- Fourth-power scaling law for modularity: for every nonzero real scalar `c ≠ 0` and every
`a : ℝ`, `c • L` is `(c ^ 4 * a)`-modular if and only if `L` is `a`-modular. -/
theorem isModular_smul_iff {a c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    IsModular (c ^ 4 * a) (c • L) ↔ IsModular a L := by
  have hc4 : 0 < c ^ 4 := by positivity
  rw [isModular_def, isModular_def, mul_pos_iff_of_pos_left hc4]
  refine and_congr_right fun _ ↦ ?_
  have hscale : √(c ^ 4 * a) • dual (c • L) = c • (√a • dual L) := by
    rw [show c ^ 4 * a = (c ^ 2) ^ 2 * a by ring, Real.sqrt_mul (sq_nonneg (c ^ 2)),
      Real.sqrt_sq (sq_nonneg c), dual_smul L hc, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [hscale, isIsometric_smul_iff hc]

/-- `a`-modularity is invariant under isometric equivalence of `ℤ`-submodules. -/
theorem isModular_iff_of_isIsometric {a : ℝ} {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsModular a L ↔ IsModular a M := by
  rw [isModular_def, isModular_def]
  exact and_congr_right fun _ ↦
    ⟨fun hL ↦ h.symm.trans (hL.trans (h.dual.smul √a)),
      fun hM ↦ h.trans (hM.trans (h.dual.symm.smul √a))⟩

/-- Pulling a `ℤ`-submodule back along a linear isometry equivalence preserves and reflects
`a`-modularity. -/
@[simp, grind =]
theorem isModular_comap_iff {a : ℝ} (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    IsModular a (_root_.ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) ↔ IsModular a L :=
  isModular_iff_of_isIsometric (isIsometric_comap_self L e)

private lemma smul_orthSum (c : ℝ) (L : Submodule ℤ E) (M : Submodule ℤ F) :
    c • orthSum L M = orthSum (c • L) (c • M) := by
  ext x
  simp only [mem_orthSum, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨⟨z.fst, hz1, rfl⟩, ⟨z.snd, hz2, rfl⟩⟩
  · rintro ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
    exact ⟨WithLp.toLp 2 (u, v), ⟨hu, hv⟩, WithLp.ofLp_injective 2 (Prod.ext hu' hv')⟩

/-- The orthogonal direct sum of two `a`-modular `ℤ`-submodules is `a`-modular. -/
theorem IsModular.orthSum {a : ℝ} {L : Submodule ℤ E} {M : Submodule ℤ F}
    (hL : IsModular a L) (hM : IsModular a M) : IsModular a (_root_.ZLattice.orthSum L M) := by
  refine ⟨hL.pos, ?_⟩
  rw [dual_orthSum, smul_orthSum]
  exact hL.isIsometric_sqrt_smul_dual.orthSum hM.isIsometric_sqrt_smul_dual

end Rescaling

section DualAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L]

/-- For a full lattice `L` in a finite-dimensional real inner product space and `0 < a`, the dual
lattice `dual L` is `a⁻¹`-modular if and only if `L` is `a`-modular. -/
theorem isModular_dual_iff {a : ℝ} (ha : 0 < a) :
    IsModular a⁻¹ (dual L) ↔ IsModular a L := by
  have hs : √a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
  rw [isModular_def, isModular_def, and_iff_right (inv_pos.mpr ha), and_iff_right ha, dual_dual,
    Real.sqrt_inv, ← isIsometric_smul_iff (L := dual L) (c := √a) hs, smul_inv_smul₀ hs,
    isIsometric_comm]

/-- For a full lattice `L` in a finite-dimensional real inner product space and `0 < a`, the scaled
dual lattice `√a • dual L` is `a`-modular if and only if `L` is `a`-modular. -/
theorem isModular_sqrt_smul_dual_iff {a : ℝ} (ha : 0 < a) :
    IsModular a (√a • dual L) ↔ IsModular a L := by
  have hs : √a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
  have ha4 : (√a) ^ 4 * a⁻¹ = a := by
    rw [show (√a) ^ 4 = (√a ^ 2) ^ 2 by ring, Real.sq_sqrt ha.le, sq,
      mul_inv_cancel_right₀ ha.ne']
  rw [← isModular_dual_iff (L := L) ha, ← isModular_smul_iff hs (dual L), ha4]

end DualAndUniqueness

section RayUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Ray uniqueness of isodual scalings**: for a full lattice `L` in a nontrivial
finite-dimensional real inner product space, at most one positive scalar `c > 0` makes `c • L`
isodual. -/
theorem eq_of_isIsodual_smul {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hcL : IsIsodual (c • L)) (hdL : IsIsodual (d • L)) : c = d := by
  borelize E
  have : NeZero c := ⟨hc.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hc1 : covolume (c • L) = 1 := hcL.covolume_eq_one
  have hd1 : covolume (d • L) = 1 := hdL.covolume_eq_one
  rw [covolume_smul L volume, abs_of_pos hc] at hc1
  rw [covolume_smul L volume, abs_of_pos hd] at hd1
  have hpow : c ^ finrank ℝ E = d ^ finrank ℝ E :=
    mul_right_cancel₀ (covolume_pos L volume).ne' (hc1.trans hd1.symm)
  exact (pow_left_inj₀ hc.le hd.le (finrank_pos (R := ℝ) (M := E)).ne').mp hpow

/-- **Uniqueness of the modularity parameter**: a full lattice `L` in a nontrivial
finite-dimensional real inner product space is `a`-modular for at most one real parameter `a`. -/
theorem IsModular.eq {a b : ℝ} (ha : IsModular a L) (hb : IsModular b L) :
    a = b := by
  have hca : 0 < (√(√a))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha.pos))
  have hcb : 0 < (√(√b))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hb.pos))
  have hiso_a : IsIsodual ((√(√a))⁻¹ • L) :=
    (isModular_iff_isIsodual_inv_sqrt_sqrt_smul ha.pos L).mp ha
  have hiso_b : IsIsodual ((√(√b))⁻¹ • L) :=
    (isModular_iff_isIsodual_inv_sqrt_sqrt_smul hb.pos L).mp hb
  have hss : √(√a) = √(√b) := inv_injective (eq_of_isIsodual_smul hca hcb hiso_a hiso_b)
  have hs : √a = √b := (Real.sqrt_inj (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)).mp hss
  exact (Real.sqrt_inj ha.pos.le hb.pos.le).mp hs

end RayUniqueness

/-! ### Quebbemann's arithmetic laws, parity obstruction, level, and Fricke partners -/

section CovolumeAndDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- Every full `a`-modular lattice in a finite-dimensional real inner product space of dimension
`n = finrank ℝ E` has covolume `(√(√a)) ^ n`. -/
theorem IsModular.covolume_eq {a : ℝ} (h : IsModular a L) :
    covolume L = (√(√a)) ^ finrank ℝ E := by
  set r := √(√a)
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h.pos)
  have : NeZero r⁻¹ := ⟨inv_ne_zero hr.ne'⟩
  have hiso : IsIsodual (r⁻¹ • L) :=
    (isModular_iff_isIsodual_inv_sqrt_sqrt_smul h.pos L).mp h
  have hcov := hiso.covolume_eq_one
  rw [covolume_smul L volume, abs_of_pos (inv_pos.mpr hr), inv_pow] at hcov
  rw [← mul_one (r ^ finrank ℝ E), ← hcov, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- Every full `a`-modular lattice in a finite-dimensional real inner product space of dimension
`n = finrank ℝ E` has determinant `(√a) ^ n`. -/
theorem IsModular.det_eq {a : ℝ} (h : IsModular a L) :
    det L = (√a) ^ finrank ℝ E := by
  rw [det_def, h.covolume_eq, ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg a)]

/-- Every full `a`-modular lattice in a finite-dimensional real inner product space of dimension
`n = finrank ℝ E` satisfies `det L ^ 2 = a ^ n`. -/
theorem IsModular.det_sq_eq {a : ℝ} (h : IsModular a L) :
    det L ^ 2 = a ^ finrank ℝ E := by
  rw [h.det_eq, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h.pos.le]

end CovolumeAndDet

section ArithmeticAndLevel

private lemma isSquare_of_sq_eq_odd_pow {d ℓ k : ℕ} (hd : d ^ 2 = ℓ ^ (2 * k + 1)) :
    IsSquare ℓ := by
  rw [Nat.isSquare_iff_even_factorization]
  intro p _
  have hfac := congrArg (fun n ↦ n.factorization p) hd
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  have h2 : Even ((2 * k + 1) * ℓ.factorization p) := ⟨d.factorization p, by linarith⟩
  exact (Nat.even_mul.mp h2).resolve_left (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quebbemann's odd-rank squareness law**: if `L ⊆ E` is an integral full lattice in an
odd-dimensional real inner product space and `L` is `ℓ`-modular for a natural number `ℓ`, then `ℓ`
is a square in `ℕ`. -/
theorem IsModular.isSquare_of_odd_finrank [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hodd : Odd (finrank ℝ E)) (hint : IsIntegral L) {ℓ : ℕ}
    (hmod : IsModular (ℓ : ℝ) L) : IsSquare ℓ := by
  borelize E
  obtain ⟨k, hk⟩ := hodd
  have hd_real : (Nat.card (DiscriminantGroup L) : ℝ) ^ 2 = (ℓ : ℝ) ^ (2 * k + 1) := by
    rw [← hint.det_eq_card_discriminantGroup, ← hk, hmod.det_sq_eq]
  exact isSquare_of_sq_eq_odd_pow (by exact_mod_cast hd_real)

/-- For every prime `p`, no integral full lattice in an odd-dimensional real inner product space is
`p`-modular. -/
theorem not_isModular_natCast_of_prime_of_odd_finrank [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hodd : Odd (finrank ℝ E)) (hint : IsIntegral L) {p : ℕ} (hp : Nat.Prime p) :
    ¬ IsModular (p : ℝ) L :=
  fun hmod ↦ hp.prime.not_isSquare (hmod.isSquare_of_odd_finrank hodd hint)

/-- If `L ⊆ E` is an even `ℤ`-submodule that is `ℓ`-modular for `ℓ : ℕ`, then `level L ∣ ℓ`. -/
theorem isEven_level_dvd_of_isModular {L : Submodule ℤ E} (heven : IsEven L)
    {ℓ : ℕ} (hmod : IsModular (ℓ : ℝ) L) : level L ∣ ℓ := by
  have heven' : IsEven (√(ℓ : ℝ) • dual L) :=
    hmod.isIsometric_sqrt_smul_dual.isEven_iff.mp heven
  rw [isEven_smul_iff, Real.sq_sqrt (Nat.cast_nonneg ℓ)] at heven'
  exact level_dvd_iff.mpr heven'

/-- Every even `p`-modular full lattice in a nontrivial finite-dimensional real inner product space
at a prime `p` has level exactly `p`. -/
theorem isEven_level_eq_of_isModular_prime [FiniteDimensional ℝ E] [Nontrivial E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (heven : IsEven L) {p : ℕ} (hp : Nat.Prime p) (hmod : IsModular (p : ℝ) L) :
    level L = p := by
  rcases (Nat.dvd_prime hp).mp (isEven_level_dvd_of_isModular heven hmod) with h1 | hp'
  · exfalso
    have hu : IsUnimodular L := heven.level_eq_one_iff.mp h1
    have hp1 : (p : ℝ) = 1 := hmod.eq (isModular_one_of_isUnimodular hu)
    exact hp.ne_one (by exact_mod_cast hp1)
  · exact hp'

/-- Every even `p`-modular full lattice in a nontrivial finite-dimensional real inner product space
at a prime `p` is isometric to its Fricke partner `√(level L : ℝ) • dual L`. -/
theorem isEven_isIsometric_sqrt_level_smul_dual_of_isModular_prime
    [FiniteDimensional ℝ E] [Nontrivial E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (heven : IsEven L) {p : ℕ} (hp : Nat.Prime p) (hmod : IsModular (p : ℝ) L) :
    IsIsometric L (√(level L : ℝ) • dual L) := by
  rw [isEven_level_eq_of_isModular_prime heven hp hmod]
  exact hmod.isIsometric_sqrt_smul_dual

end ArithmeticAndLevel

/-! ### Concrete `√2 ℤ` witnesses and general `[Nontrivial]` witnesses -/

section Witnesses

private lemma sqrt_four_smul_dual_span_sqrt_two :
    √(4 : ℝ) • dual (span ℤ {√2} : Submodule ℤ ℝ) = span ℤ {√2} := by
  have hs2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  rw [dual_span_singleton hs2, smul_span, Set.smul_set_singleton, smul_eq_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
    show (2 : ℝ) * (√2)⁻¹ = √2 * √2 * (√2)⁻¹ by rw [Real.mul_self_sqrt zero_le_two],
    mul_inv_cancel_right₀ hs2]

/-- The even rank-one lattice `√2 ℤ ⊆ ℝ` is `4`-modular. -/
theorem isModular_four_span_sqrt_two :
    IsModular 4 (Submodule.span ℤ {√2} : Submodule ℤ ℝ) := by
  refine ⟨by norm_num, ?_⟩
  rw [sqrt_four_smul_dual_span_sqrt_two]
  exact IsIsometric.refl _

/-- The Fricke partner `√(level L) • dual L` of `L = √2 ℤ ⊆ ℝ` equals `√2 ℤ` itself. -/
theorem sqrt_level_smul_dual_span_sqrt_two :
    √(level (Submodule.span ℤ {√2} : Submodule ℤ ℝ) : ℝ) •
      dual (Submodule.span ℤ {√2} : Submodule ℤ ℝ) = Submodule.span ℤ {√2} := by
  rw [level_span_sqrt_two, Nat.cast_ofNat, sqrt_four_smul_dual_span_sqrt_two]

/-- The even rank-one lattice `√2 ℤ ⊆ ℝ` is not `2`-modular. -/
theorem not_isModular_two_span_sqrt_two :
    ¬ IsModular 2 (Submodule.span ℤ {√2} : Submodule ℤ ℝ) := by
  have hs2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have : DiscreteTopology (span ℤ {√2} : Submodule ℤ ℝ) := discreteTopology_span_singleton hs2
  have : IsZLattice ℝ (span ℤ {√2} : Submodule ℤ ℝ) := isZLattice_span_singleton hs2
  exact not_isModular_natCast_of_prime_of_odd_finrank (E := ℝ)
    (L := (span ℤ {√2} : Submodule ℤ ℝ))
    (by rw [Module.finrank_self]; exact odd_one)
    isEven_span_sqrt_two.isIntegral Nat.prime_two

/-- Every nontrivial finite-dimensional real inner product space admits, for every `0 < a`, both an
`a`-modular full lattice and a non-`a`-modular full lattice. -/
theorem exists_isModular_and_not_isModular
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {a : ℝ} (ha : 0 < a) :
    (∃ (L : Submodule ℤ E) (_ : DiscreteTopology L), IsZLattice ℝ L ∧ IsModular a L) ∧
      (∃ (L : Submodule ℤ E) (_ : DiscreteTopology L), IsZLattice ℝ L ∧ ¬ IsModular a L) := by
  let b := stdOrthonormalBasis ℝ E
  set L₀ : Submodule ℤ E := span ℤ (Set.range b)
  have hu : IsUnimodular L₀ := isUnimodular_span_orthonormalBasis b
  set c := √(√a)
  have hc : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha)
  have hc4 : c ^ 4 = a := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg a), Real.sq_sqrt ha.le]
  have : NeZero c := ⟨hc.ne'⟩
  have hmod_c : IsModular a (c • L₀) := by
    have h1 : IsModular (c ^ 4 * 1) (c • L₀) :=
      (isModular_smul_iff hc.ne' L₀).mpr (isModular_one_of_isUnimodular hu)
    rwa [hc4, mul_one] at h1
  refine ⟨⟨c • L₀, inferInstance, inferInstance, hmod_c⟩, ?_⟩
  have : NeZero (2 : ℝ) := ⟨two_ne_zero⟩
  refine ⟨(2 : ℝ) • (c • L₀), inferInstance, inferInstance, fun hmod2 ↦ ?_⟩
  have hmod16 : IsModular ((2 : ℝ) ^ 4 * a) ((2 : ℝ) • (c • L₀)) :=
    (isModular_smul_iff two_ne_zero (c • L₀)).mpr hmod_c
  have heq : a = (2 : ℝ) ^ 4 * a := hmod2.eq hmod16
  linarith

end Witnesses

end PaperLib.ZLattice

end
