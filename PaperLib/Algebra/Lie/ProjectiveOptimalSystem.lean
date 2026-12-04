module

public import PaperLib.Algebra.Lie.OptimalSubalgebra

/-!
# Projective Optimal One-Dimensional Systems and Trivial Adjoint Action

Reusable Layer 3 Lie-algebraic infrastructure extending `PaperLib.Algebra.Lie.OptimalSubalgebra`:

1. **Trivial-automorphism conjugacy and abelian adjoint vanishing**: conjugacy under
   `{LieEquiv.refl}` reduces to equality (`LieSubalgebra.areConjugateUnder_singleton_refl_iff`,
   `LieSubalgebra.isOptimalSubalgebraSystem_singleton_refl_iff`,
   `LieAlgebra.isOptimalOneDimSystem_singleton_refl_iff`,
   `LieAlgebra.isOptimalOneDimSystem_singleton_refl_iff_image_eq`), and vanishing of the adjoint
   homomorphism `LieAlgebra.ad R L = 0` is equivalent to abelianness
   (`LieAlgebra.ad_eq_zero_iff_isLieAbelian`, `LieAlgebra.ad_hom_eq_zero_of_isLieAbelian`,
   `LieAlgebra.ad_apply_eq_zero_of_isLieAbelian`, complementing `TauCeti`'s
   `LieAlgebra.ad_eq_zero_of_isLieAbelian`).
2. **Projective Schubert-cell optimal one-dimensional systems**: for any finite ordered basis
   `b : Module.Basis (Fin n) K L` over a field `K`, `LieAlgebra.schubertOneDimSet b` forms an
   exact optimal one-dimensional system under `{LieEquiv.refl}`
   (`schubertOneDimSet_ne_zero`, `injOn_oneDimSubalgebra_schubertOneDimSet`,
   `isOptimalOneDimSystem_schubertOneDimSet`, `isOptimalSubalgebraSystem_schubertOneDimSet`).
3. **Rank-two projective-line parameterization**: for `b : Module.Basis (Fin 2) K L`,
   `LieAlgebra.twoDimProjectiveVecSet b` and `LieAlgebra.twoDimProjectiveSubalgebraSet b` coincide
   with the Schubert system (`twoDimProjectiveVecSet_eq_schubertOneDimSet`), yielding exact
   optimality and pairwise distinctness (`oneDimSubalgebra_image_twoDimProjectiveVecSet`,
   `twoDimProjectiveVecSet_ne_zero`, `injOn_oneDimSubalgebra_twoDimProjectiveVecSet`,
   `isOptimalOneDimSystem_twoDimProjectiveVecSet`,
   `isOptimalSubalgebraSystem_twoDimProjectiveSubalgebraSet`,
   `oneDimSubalgebra_basis_one_ne_sub_smul`, `oneDimSubalgebra_basis_sub_smul_eq_iff`).
4. **Nontrivial witnesses**: sharpness refutations (`not_isOptimalOneDimSystem_range_sub_smul`,
   `not_isOptimalOneDimSystem_insert_smul_twoDimProjectiveVecSet`), positive and negative witnesses
   on the abelian Lie algebra `Fin 2 → K` (and `ℝ`, `ℂ`), and `ad_affineLine_ne_zero` on
   `TauCeti.LieAlgebra.AffineLine K`.

## Main declarations

* `LieSubalgebra.areConjugateUnder_singleton_refl_iff`,
  `LieSubalgebra.isOptimalSubalgebraSystem_singleton_refl_iff`.
* `LieAlgebra.isOptimalOneDimSystem_singleton_refl_iff`,
  `LieAlgebra.isOptimalOneDimSystem_singleton_refl_iff_image_eq`,
  `LieAlgebra.ad_eq_zero_iff_isLieAbelian`, `LieAlgebra.ad_hom_eq_zero_of_isLieAbelian`,
  `LieAlgebra.ad_apply_eq_zero_of_isLieAbelian`.
* `LieAlgebra.schubertOneDimSet`, `LieAlgebra.schubertOneDimSet_ne_zero`,
  `LieAlgebra.injOn_oneDimSubalgebra_schubertOneDimSet`,
  `LieAlgebra.isOptimalOneDimSystem_schubertOneDimSet`,
  `LieAlgebra.isOptimalSubalgebraSystem_schubertOneDimSet`.
* `LieAlgebra.twoDimProjectiveVecSet`, `LieAlgebra.twoDimProjectiveSubalgebraSet`,
  `LieAlgebra.oneDimSubalgebra_image_twoDimProjectiveVecSet`,
  `LieAlgebra.twoDimProjectiveVecSet_eq_schubertOneDimSet`,
  `LieAlgebra.twoDimProjectiveVecSet_ne_zero`,
  `LieAlgebra.injOn_oneDimSubalgebra_twoDimProjectiveVecSet`,
  `LieAlgebra.isOptimalOneDimSystem_twoDimProjectiveVecSet`,
  `LieAlgebra.isOptimalSubalgebraSystem_twoDimProjectiveSubalgebraSet`,
  `LieAlgebra.twoDimProjectiveSubalgebraSet_eq_oneDimSubalgebras`,
  `LieAlgebra.oneDimSubalgebra_basis_one_ne_sub_smul`,
  `LieAlgebra.oneDimSubalgebra_basis_sub_smul_eq_iff`.
* `LieAlgebra.not_isOptimalOneDimSystem_range_sub_smul`,
  `LieAlgebra.not_isOptimalOneDimSystem_insert_smul_twoDimProjectiveVecSet`,
  `LieAlgebra.ad_fin_two_eq_zero`, `LieAlgebra.isOptimalOneDimSystem_fin_two`,
  `LieAlgebra.isOptimalSubalgebraSystem_fin_two`, `LieAlgebra.ad_fin_two_real_eq_zero`,
  `LieAlgebra.isOptimalOneDimSystem_fin_two_real`,
  `LieAlgebra.isOptimalSubalgebraSystem_fin_two_real`, `LieAlgebra.ad_fin_two_complex_eq_zero`,
  `LieAlgebra.isOptimalOneDimSystem_fin_two_complex`,
  `LieAlgebra.isOptimalSubalgebraSystem_fin_two_complex`, `LieAlgebra.ad_affineLine_ne_zero`.
-/

@[expose] public section

/-! ### Trivial-automorphism conjugacy -/

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Two Lie subalgebras are conjugate under the trivial automorphism subgroup `{LieEquiv.refl}`
if and only if they are equal. -/
@[simp]
theorem areConjugateUnder_singleton_refl_iff (H₁ H₂ : LieSubalgebra R L) :
    AreConjugateUnder ({LieEquiv.refl} : Set (L ≃ₗ⁅R⁆ L)) H₁ H₂ ↔ H₁ = H₂ := by
  constructor
  · rintro ⟨g, rfl, hmap⟩
    rw [← hmap]
    ext x
    simp [LieSubalgebra.mem_map]
  · rintro rfl
    exact AreConjugateUnder.refl rfl H₁

/-- Under the trivial automorphism subgroup `{LieEquiv.refl}`, `S` is an optimal subalgebra system
for `C` if and only if `S = C`. -/
@[simp]
theorem isOptimalSubalgebraSystem_singleton_refl_iff (C S : Set (LieSubalgebra R L)) :
    IsOptimalSubalgebraSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅R⁆ L)) C S ↔ S = C := by
  constructor
  · rintro ⟨hSC, hex, _⟩
    refine Set.Subset.antisymm hSC fun H hHC ↦ ?_
    obtain ⟨H', hH'S, hconj⟩ := hex H hHC
    rwa [(areConjugateUnder_singleton_refl_iff H H').mp hconj]
  · rintro rfl
    exact ⟨Set.Subset.rfl,
      fun H hHC ↦ ⟨H, hHC, AreConjugateUnder.refl rfl H⟩,
      fun H₁ _ H₂ _ hconj ↦ (areConjugateUnder_singleton_refl_iff H₁ H₂).mp hconj⟩

end LieSubalgebra

/-! ### Optimal one-dimensional systems under `{LieEquiv.refl}` and abelian adjoint vanishing -/

namespace LieAlgebra

section TrivialOneDim

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Under `{LieEquiv.refl}`, a set `S` is an optimal one-dimensional system iff it consists of
nonzero vectors, hits every nonzero line in `L`, and contains no distinct collinear vectors. -/
theorem isOptimalOneDimSystem_singleton_refl_iff (S : Set L) :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L)) S ↔
      (∀ x ∈ S, x ≠ 0) ∧
        (∀ x : L, x ≠ 0 → ∃ y ∈ S, ∃ c : K, c ≠ 0 ∧ x = c • y) ∧
        (∀ x ∈ S, ∀ y ∈ S, (∃ c : K, c ≠ 0 ∧ x = c • y) → x = y) := by
  simp only [isOptimalOneDimSystem_def, Set.mem_singleton_iff, exists_eq_left, LieEquiv.refl_apply]

/-- Under `{LieEquiv.refl}`, `S` is an optimal one-dimensional system iff its elements are nonzero,
generate pairwise distinct one-dimensional subalgebras, and sweep out all one-dimensional
subalgebras of `L`. -/
theorem isOptimalOneDimSystem_singleton_refl_iff_image_eq (S : Set L) :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L)) S ↔
      (∀ x ∈ S, x ≠ 0) ∧ Set.InjOn (oneDimSubalgebra K) S ∧
        oneDimSubalgebra K '' S = oneDimSubalgebras K L := by
  constructor
  · intro hS
    refine ⟨hS.1, hS.injOn_oneDimSubalgebra rfl, ?_⟩
    exact (LieSubalgebra.isOptimalSubalgebraSystem_singleton_refl_iff _ _).mp
      (hS.isOptimalSubalgebraSystem rfl)
  · rintro ⟨hS_ne, hS_inj, hS_img⟩
    rw [isOptimalOneDimSystem_iff_isOptimalSubalgebraSystem S hS_ne hS_inj,
      LieSubalgebra.isOptimalSubalgebraSystem_singleton_refl_iff]
    exact hS_img

end TrivialOneDim

section AbelianAdjoint

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The adjoint homomorphism `LieAlgebra.ad R L` vanishes iff `L` is abelian. -/
theorem ad_eq_zero_iff_isLieAbelian : LieAlgebra.ad R L = 0 ↔ IsLieAbelian L := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ LieHom.ext fun x ↦ ad_eq_zero_of_isLieAbelian x⟩
  have hx : LieAlgebra.ad R L x = 0 := DFunLike.congr_fun h x
  simpa [ad_apply] using LinearMap.congr_fun hx y

/-- On an abelian Lie algebra, the adjoint Lie algebra homomorphism `LieAlgebra.ad R L` is zero. -/
theorem ad_hom_eq_zero_of_isLieAbelian [IsLieAbelian L] : LieAlgebra.ad R L = 0 :=
  (ad_eq_zero_iff_isLieAbelian R L).mpr inferInstance

variable {R L}

/-- On an abelian Lie algebra, `LieAlgebra.ad R L x y = 0` for all `x, y : L`. -/
theorem ad_apply_eq_zero_of_isLieAbelian [IsLieAbelian L] (x y : L) :
    LieAlgebra.ad R L x y = 0 := by
  rw [ad_apply]; exact trivial_lie_zero L L x y

end AbelianAdjoint

/-! ### Projective Schubert-cell optimal one-dimensional systems -/

section SchubertBase

variable {K L : Type*} [Semiring K] [AddCommMonoid L] [Module K L] {n : ℕ}

/-- The Schubert-cell cross-section of projective space associated to a finite ordered basis
`b : Module.Basis (Fin n) K L`: the vectors whose first nonzero `b`-coordinate equals `1`. -/
def schubertOneDimSet (b : Module.Basis (Fin n) K L) : Set L :=
  {x : L | ∃ i : Fin n, b.repr x i = 1 ∧ ∀ j : Fin n, j < i → b.repr x j = 0}

theorem schubertOneDimSet_def (b : Module.Basis (Fin n) K L) :
    schubertOneDimSet b =
      {x : L | ∃ i : Fin n, b.repr x i = 1 ∧ ∀ j : Fin n, j < i → b.repr x j = 0} := rfl

@[simp]
theorem mem_schubertOneDimSet_iff (b : Module.Basis (Fin n) K L) (x : L) :
    x ∈ schubertOneDimSet b ↔
      ∃ i : Fin n, b.repr x i = 1 ∧ ∀ j : Fin n, j < i → b.repr x j = 0 := Iff.rfl

/-- Every basis vector `b i` belongs to `schubertOneDimSet b`. -/
theorem basis_mem_schubertOneDimSet (b : Module.Basis (Fin n) K L) (i : Fin n) :
    b i ∈ schubertOneDimSet b :=
  ⟨i, by simp, fun j hj ↦ by rw [b.repr_self, Finsupp.single_eq_of_ne (ne_of_lt hj)]⟩

/-- Every vector in `schubertOneDimSet b` is nonzero whenever `K` is nontrivial. -/
theorem schubertOneDimSet_ne_zero [Nontrivial K] (b : Module.Basis (Fin n) K L) {x : L}
    (hx : x ∈ schubertOneDimSet b) : x ≠ 0 := by
  obtain ⟨i, hi, _⟩ := hx; rintro rfl; simp at hi

end SchubertBase

section SchubertField

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {n : ℕ}

/-- Two collinear vectors in `schubertOneDimSet b` with a nonzero scalar ratio must coincide. -/
theorem schubertOneDimSet_eq_of_smul (b : Module.Basis (Fin n) K L) {x y : L}
    (hx : x ∈ schubertOneDimSet b) (hy : y ∈ schubertOneDimSet b) {c : K} (hc : c ≠ 0)
    (hxy : x = c • y) : x = y := by
  obtain ⟨i, hi1, hi0⟩ := hx; obtain ⟨k, hk1, hk0⟩ := hy
  have hcoord : ∀ j : Fin n, b.repr x j = c * b.repr y j := fun j ↦ by
    rw [hxy, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact absurd (by rw [← hi1, hcoord i, hk0 i hik, mul_zero] : (1 : K) = 0) one_ne_zero
  · have hc1 : c = 1 := by simpa [hi1, hk1] using (hcoord i).symm
    rw [hxy, hc1, one_smul]
  · exact absurd (by simpa [hi0 k hki, hk1] using (hcoord k).symm : c = 0) hc

/-- Every nonzero vector in `L` is a nonzero scalar multiple of a vector in
`schubertOneDimSet b`. -/
theorem exists_mem_schubertOneDimSet_smul (b : Module.Basis (Fin n) K L) {x : L} (hx : x ≠ 0) :
    ∃ y ∈ schubertOneDimSet b, ∃ c : K, c ≠ 0 ∧ x = c • y := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ b.repr x i ≠ 0
  have hne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hx; apply b.repr.injective; ext i
    have hi : i ∉ s := hempty ▸ Finset.notMem_empty i
    simpa [s] using hi
  let i₀ : Fin n := s.min' hne
  have hc : b.repr x i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
  refine ⟨(b.repr x i₀)⁻¹ • x, ⟨i₀, ?_, fun j hj ↦ ?_⟩, b.repr x i₀, hc, ?_⟩
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc]
  · have hj0 : b.repr x j = 0 := by
      simpa [s] using (fun hjs ↦ not_le_of_gt hj (Finset.min'_le s j hjs))
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hj0, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

end SchubertField

section SchubertLie

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}

/-- Distinct elements of `schubertOneDimSet b` span distinct one-dimensional Lie subalgebras. -/
theorem injOn_oneDimSubalgebra_schubertOneDimSet (b : Module.Basis (Fin n) K L) :
    Set.InjOn (oneDimSubalgebra K) (schubertOneDimSet b) := by
  intro x hx y hy hxy
  obtain ⟨c, hc, hyx⟩ := (oneDimSubalgebra_eq_iff (schubertOneDimSet_ne_zero b hx)).mp hxy
  exact (schubertOneDimSet_eq_of_smul b hy hx hc hyx).symm

/-- For any finite ordered basis `b`, `schubertOneDimSet b` is an optimal one-dimensional system
under the trivial automorphism subgroup `{LieEquiv.refl}`. -/
theorem isOptimalOneDimSystem_schubertOneDimSet (b : Module.Basis (Fin n) K L) :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L)) (schubertOneDimSet b) := by
  rw [isOptimalOneDimSystem_singleton_refl_iff]
  exact ⟨fun _ hx ↦ schubertOneDimSet_ne_zero b hx,
    fun _ hx ↦ exists_mem_schubertOneDimSet_smul b hx,
    fun _ hx _ hy ⟨_, hc, hxy⟩ ↦ schubertOneDimSet_eq_of_smul b hx hy hc hxy⟩

/-- The image of `schubertOneDimSet b` under `oneDimSubalgebra K` is an optimal system of
one-dimensional Lie subalgebras under `{LieEquiv.refl}`. -/
theorem isOptimalSubalgebraSystem_schubertOneDimSet (b : Module.Basis (Fin n) K L) :
    LieSubalgebra.IsOptimalSubalgebraSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L))
      (oneDimSubalgebras K L) (oneDimSubalgebra K '' schubertOneDimSet b) :=
  (isOptimalOneDimSystem_iff_isOptimalSubalgebraSystem _
    (fun _ hx ↦ schubertOneDimSet_ne_zero b hx)
    (injOn_oneDimSubalgebra_schubertOneDimSet b)).mp
    (isOptimalOneDimSystem_schubertOneDimSet b)

end SchubertLie

/-! ### Rank-two explicit projective-line parameterization -/

section TwoDimRing

variable {K L : Type*} [Ring K] [AddCommGroup L] [Module K L]

/-- Explicit projective-line vector parameterization `{b 1} ∪ {b 0 - γ • b 1 | γ ∈ K}` associated
to a `2`-element basis `b : Module.Basis (Fin 2) K L`. -/
noncomputable def twoDimProjectiveVecSet (b : Module.Basis (Fin 2) K L) : Set L :=
  {b 1} ∪ Set.range (fun γ : K ↦ b 0 - γ • b 1)

theorem twoDimProjectiveVecSet_def (b : Module.Basis (Fin 2) K L) :
    twoDimProjectiveVecSet b = {b 1} ∪ Set.range (fun γ : K ↦ b 0 - γ • b 1) := rfl

@[simp]
theorem mem_twoDimProjectiveVecSet_iff (b : Module.Basis (Fin 2) K L) (x : L) :
    x ∈ twoDimProjectiveVecSet b ↔ x = b 1 ∨ ∃ γ : K, b 0 - γ • b 1 = x := Iff.rfl

/-- For a `2`-element basis `b`, the projective-line parameterization `twoDimProjectiveVecSet b`
coincides identically with `schubertOneDimSet b`. -/
theorem twoDimProjectiveVecSet_eq_schubertOneDimSet (b : Module.Basis (Fin 2) K L) :
    twoDimProjectiveVecSet b = schubertOneDimSet b := by
  ext x
  constructor
  · rintro (rfl | ⟨γ, rfl⟩)
    · exact basis_mem_schubertOneDimSet b 1
    · refine ⟨0, ?_, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
      simp [map_sub, map_smul, b.repr_self]
  · rintro ⟨i, hi1, hi0⟩
    have hdecomp : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 :=
      calc
        x = ∑ j : Fin 2, b.repr x j • b j := (b.sum_repr x).symm
        _ = b.repr x 0 • b 0 + b.repr x 1 • b 1 := Fin.sum_univ_two _
    match i with
    | 0 =>
      right
      refine ⟨-(b.repr x 1), ?_⟩
      change b 0 - (-(b.repr x 1)) • b 1 = x
      rw [neg_smul, sub_neg_eq_add, ← one_smul K (b 0), ← hi1, ← hdecomp]
    | 1 =>
      left
      have h0 : b.repr x 0 = 0 := hi0 0 (by decide)
      change x = b 1
      rw [hdecomp, h0, zero_smul, zero_add, hi1, one_smul]

/-- Every vector in `twoDimProjectiveVecSet b` is nonzero whenever `K` is nontrivial. -/
theorem twoDimProjectiveVecSet_ne_zero [Nontrivial K] (b : Module.Basis (Fin 2) K L) {x : L}
    (hx : x ∈ twoDimProjectiveVecSet b) : x ≠ 0 := by
  rw [twoDimProjectiveVecSet_eq_schubertOneDimSet] at hx
  exact schubertOneDimSet_ne_zero b hx

end TwoDimRing

section TwoDimCommRing

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- Explicit projective-line subalgebra parameterization
`{⟨b 1⟩} ∪ {⟨b 0 - γ • b 1⟩ | γ ∈ K}` associated to a `2`-element basis `b`. -/
noncomputable def twoDimProjectiveSubalgebraSet (b : Module.Basis (Fin 2) K L) :
    Set (LieSubalgebra K L) :=
  {oneDimSubalgebra K (b 1)} ∪ Set.range (fun γ : K ↦ oneDimSubalgebra K (b 0 - γ • b 1))

theorem twoDimProjectiveSubalgebraSet_def (b : Module.Basis (Fin 2) K L) :
    twoDimProjectiveSubalgebraSet b =
      {oneDimSubalgebra K (b 1)} ∪ Set.range (fun γ : K ↦ oneDimSubalgebra K (b 0 - γ • b 1)) := rfl

@[simp]
theorem mem_twoDimProjectiveSubalgebraSet_iff (b : Module.Basis (Fin 2) K L)
    (H : LieSubalgebra K L) :
    H ∈ twoDimProjectiveSubalgebraSet b ↔
      H = oneDimSubalgebra K (b 1) ∨ ∃ γ : K, oneDimSubalgebra K (b 0 - γ • b 1) = H := Iff.rfl

/-- Mapping `twoDimProjectiveVecSet b` by `oneDimSubalgebra K` produces
`twoDimProjectiveSubalgebraSet b`. -/
@[simp]
theorem oneDimSubalgebra_image_twoDimProjectiveVecSet (b : Module.Basis (Fin 2) K L) :
    oneDimSubalgebra K '' twoDimProjectiveVecSet b = twoDimProjectiveSubalgebraSet b := by
  rw [twoDimProjectiveVecSet_def, twoDimProjectiveSubalgebraSet_def, Set.image_union,
    Set.image_singleton, ← Set.range_comp]
  rfl

end TwoDimCommRing

section TwoDimField

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Distinct elements of `twoDimProjectiveVecSet b` span distinct one-dimensional subalgebras. -/
theorem injOn_oneDimSubalgebra_twoDimProjectiveVecSet (b : Module.Basis (Fin 2) K L) :
    Set.InjOn (oneDimSubalgebra K) (twoDimProjectiveVecSet b) := by
  rw [twoDimProjectiveVecSet_eq_schubertOneDimSet]
  exact injOn_oneDimSubalgebra_schubertOneDimSet b

/-- `twoDimProjectiveVecSet b` is an optimal one-dimensional system under `{LieEquiv.refl}`. -/
theorem isOptimalOneDimSystem_twoDimProjectiveVecSet (b : Module.Basis (Fin 2) K L) :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L)) (twoDimProjectiveVecSet b) := by
  rw [twoDimProjectiveVecSet_eq_schubertOneDimSet]
  exact isOptimalOneDimSystem_schubertOneDimSet b

/-- `twoDimProjectiveSubalgebraSet b` is an optimal system of one-dimensional Lie subalgebras under
`{LieEquiv.refl}`. -/
theorem isOptimalSubalgebraSystem_twoDimProjectiveSubalgebraSet (b : Module.Basis (Fin 2) K L) :
    LieSubalgebra.IsOptimalSubalgebraSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L))
      (oneDimSubalgebras K L) (twoDimProjectiveSubalgebraSet b) := by
  rw [← oneDimSubalgebra_image_twoDimProjectiveVecSet,
    twoDimProjectiveVecSet_eq_schubertOneDimSet]
  exact isOptimalSubalgebraSystem_schubertOneDimSet b

/-- `twoDimProjectiveSubalgebraSet b` equals the set of all one-dimensional Lie subalgebras of `L`.
-/
theorem twoDimProjectiveSubalgebraSet_eq_oneDimSubalgebras (b : Module.Basis (Fin 2) K L) :
    twoDimProjectiveSubalgebraSet b = oneDimSubalgebras K L :=
  (LieSubalgebra.isOptimalSubalgebraSystem_singleton_refl_iff _ _).mp
    (isOptimalSubalgebraSystem_twoDimProjectiveSubalgebraSet b)

/-- The line spanned by `b 1` is distinct from every affine line `⟨b 0 - γ • b 1⟩`. -/
theorem oneDimSubalgebra_basis_one_ne_sub_smul (b : Module.Basis (Fin 2) K L) (γ : K) :
    oneDimSubalgebra K (b 1) ≠ oneDimSubalgebra K (b 0 - γ • b 1) := by
  intro h
  have hvec : b 1 = b 0 - γ • b 1 :=
    injOn_oneDimSubalgebra_twoDimProjectiveVecSet b (Or.inl rfl) (Or.inr ⟨γ, rfl⟩) h
  have h0 := congrArg (fun v ↦ b.repr v 0) hvec
  simp [map_sub, map_smul, b.repr_self] at h0

/-- Two affine lines `⟨b 0 - γ₁ • b 1⟩` and `⟨b 0 - γ₂ • b 1⟩` coincide iff `γ₁ = γ₂`. -/
theorem oneDimSubalgebra_basis_sub_smul_eq_iff (b : Module.Basis (Fin 2) K L) (γ₁ γ₂ : K) :
    oneDimSubalgebra K (b 0 - γ₁ • b 1) = oneDimSubalgebra K (b 0 - γ₂ • b 1) ↔ γ₁ = γ₂ := by
  constructor
  · intro h
    have hvec : b 0 - γ₁ • b 1 = b 0 - γ₂ • b 1 :=
      injOn_oneDimSubalgebra_twoDimProjectiveVecSet b (Or.inr ⟨γ₁, rfl⟩) (Or.inr ⟨γ₂, rfl⟩) h
    have h1 := congrArg (fun v ↦ b.repr v 1) hvec
    simpa [map_sub, map_smul, b.repr_self] using h1
  · rintro rfl
    rfl

/-- Omitting the point at infinity `b 1` breaks optimality: `{b 0 - γ • b 1 | γ ∈ K}` is not an
optimal one-dimensional system under `{LieEquiv.refl}`. -/
theorem not_isOptimalOneDimSystem_range_sub_smul (b : Module.Basis (Fin 2) K L) :
    ¬ IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L))
      (Set.range fun γ : K ↦ b 0 - γ • b 1) := by
  rw [isOptimalOneDimSystem_singleton_refl_iff]
  rintro ⟨_, hcov, _⟩
  have hb1 : b 1 ≠ 0 := twoDimProjectiveVecSet_ne_zero b (Or.inl rfl)
  obtain ⟨_, ⟨γ, rfl⟩, c, hc, heq⟩ := hcov (b 1) hb1
  have h0 := congrArg (fun v ↦ b.repr v 0) heq
  exact hc (by simpa [map_smul, map_sub, b.repr_self] using h0.symm)

/-- Adding a redundant nonzero scalar multiple `c • b 1` (`c ≠ 0`, `c ≠ 1`) breaks irredundancy of
`twoDimProjectiveVecSet b`. -/
theorem not_isOptimalOneDimSystem_insert_smul_twoDimProjectiveVecSet
    (b : Module.Basis (Fin 2) K L) {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L))
      (insert (c • b 1) (twoDimProjectiveVecSet b)) := by
  rw [isOptimalOneDimSystem_singleton_refl_iff]
  rintro ⟨_, _, hirred⟩
  have heq : c • b 1 = b 1 :=
    hirred (c • b 1) (Set.mem_insert _ _) (b 1) (Set.mem_insert_of_mem _ (Or.inl rfl))
      ⟨c, hc0, rfl⟩
  have h1 := congrArg (fun v ↦ b.repr v 1) heq
  exact hc1 (by simpa [map_smul, b.repr_self] using h1)

end TwoDimField

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [Field K]

/-- On the two-dimensional abelian Lie algebra `Fin 2 → K`, the adjoint homomorphism vanishes. -/
theorem ad_fin_two_eq_zero : LieAlgebra.ad K (Fin 2 → K) = 0 := by
  have : IsLieAbelian (Fin 2 → K) := isMulCommutative_iff_isLieAbelian.mp inferInstance
  exact ad_hom_eq_zero_of_isLieAbelian K (Fin 2 → K)

/-- Positive witness on `Fin 2 → K`: the projective vector set is an optimal `1`-dim system. -/
theorem isOptimalOneDimSystem_fin_two :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → K) ≃ₗ⁅K⁆ (Fin 2 → K)))
      (twoDimProjectiveVecSet (Pi.basisFun K (Fin 2))) :=
  isOptimalOneDimSystem_twoDimProjectiveVecSet (Pi.basisFun K (Fin 2))

/-- Positive witness on `Fin 2 → K`: the projective subalgebra set is an optimal system. -/
theorem isOptimalSubalgebraSystem_fin_two :
    LieSubalgebra.IsOptimalSubalgebraSystem
      ({LieEquiv.refl} : Set ((Fin 2 → K) ≃ₗ⁅K⁆ (Fin 2 → K)))
      (oneDimSubalgebras K (Fin 2 → K))
      (twoDimProjectiveSubalgebraSet (Pi.basisFun K (Fin 2))) :=
  isOptimalSubalgebraSystem_twoDimProjectiveSubalgebraSet (Pi.basisFun K (Fin 2))

/-- Negative witness on `Fin 2 → K`: omitting the second basis vector destroys optimality. -/
theorem not_isOptimalOneDimSystem_fin_two_omit_basis_one :
    ¬ IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → K) ≃ₗ⁅K⁆ (Fin 2 → K)))
      (Set.range fun γ : K ↦ Pi.basisFun K (Fin 2) 0 - γ • Pi.basisFun K (Fin 2) 1) :=
  not_isOptimalOneDimSystem_range_sub_smul (Pi.basisFun K (Fin 2))

/-- Negative witness on `Fin 2 → K`: inserting `c • e₁` (`c ≠ 0, 1`) destroys irredundancy. -/
theorem not_isOptimalOneDimSystem_fin_two_insert_smul {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → K) ≃ₗ⁅K⁆ (Fin 2 → K)))
      (insert (c • Pi.basisFun K (Fin 2) 1) (twoDimProjectiveVecSet (Pi.basisFun K (Fin 2)))) :=
  not_isOptimalOneDimSystem_insert_smul_twoDimProjectiveVecSet (Pi.basisFun K (Fin 2)) hc0 hc1

/-- Real witness: the adjoint homomorphism of `Fin 2 → ℝ` vanishes. -/
theorem ad_fin_two_real_eq_zero : LieAlgebra.ad ℝ (Fin 2 → ℝ) = 0 := ad_fin_two_eq_zero ℝ

/-- Real positive witness: `twoDimProjectiveVecSet` is optimal on `Fin 2 → ℝ`. -/
theorem isOptimalOneDimSystem_fin_two_real :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → ℝ) ≃ₗ⁅ℝ⁆ (Fin 2 → ℝ)))
      (twoDimProjectiveVecSet (Pi.basisFun ℝ (Fin 2))) := isOptimalOneDimSystem_fin_two ℝ

/-- Real positive witness: `twoDimProjectiveSubalgebraSet` is optimal on `Fin 2 → ℝ`. -/
theorem isOptimalSubalgebraSystem_fin_two_real :
    LieSubalgebra.IsOptimalSubalgebraSystem
      ({LieEquiv.refl} : Set ((Fin 2 → ℝ) ≃ₗ⁅ℝ⁆ (Fin 2 → ℝ)))
      (oneDimSubalgebras ℝ (Fin 2 → ℝ)) (twoDimProjectiveSubalgebraSet (Pi.basisFun ℝ (Fin 2))) :=
  isOptimalSubalgebraSystem_fin_two ℝ

/-- Real negative witness: omitting the second basis vector on `Fin 2 → ℝ` fails optimality. -/
theorem not_isOptimalOneDimSystem_fin_two_real_omit_basis_one :
    ¬ IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → ℝ) ≃ₗ⁅ℝ⁆ (Fin 2 → ℝ)))
      (Set.range fun γ : ℝ ↦ Pi.basisFun ℝ (Fin 2) 0 - γ • Pi.basisFun ℝ (Fin 2) 1) :=
  not_isOptimalOneDimSystem_fin_two_omit_basis_one ℝ

/-- Real negative witness: inserting `2 • e₁` into the projective system on `Fin 2 → ℝ` fails. -/
theorem not_isOptimalOneDimSystem_fin_two_real_insert_two :
    ¬ IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → ℝ) ≃ₗ⁅ℝ⁆ (Fin 2 → ℝ)))
      (insert ((2 : ℝ) • Pi.basisFun ℝ (Fin 2) 1)
        (twoDimProjectiveVecSet (Pi.basisFun ℝ (Fin 2)))) :=
  not_isOptimalOneDimSystem_fin_two_insert_smul ℝ two_ne_zero (by norm_num)

/-- Complex witness: the adjoint homomorphism of `Fin 2 → ℂ` vanishes. -/
theorem ad_fin_two_complex_eq_zero : LieAlgebra.ad ℂ (Fin 2 → ℂ) = 0 := ad_fin_two_eq_zero ℂ

/-- Complex positive witness: `twoDimProjectiveVecSet` is optimal on `Fin 2 → ℂ`. -/
theorem isOptimalOneDimSystem_fin_two_complex :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → ℂ) ≃ₗ⁅ℂ⁆ (Fin 2 → ℂ)))
      (twoDimProjectiveVecSet (Pi.basisFun ℂ (Fin 2))) := isOptimalOneDimSystem_fin_two ℂ

/-- Complex positive witness: `twoDimProjectiveSubalgebraSet` is optimal on `Fin 2 → ℂ`. -/
theorem isOptimalSubalgebraSystem_fin_two_complex :
    LieSubalgebra.IsOptimalSubalgebraSystem
      ({LieEquiv.refl} : Set ((Fin 2 → ℂ) ≃ₗ⁅ℂ⁆ (Fin 2 → ℂ)))
      (oneDimSubalgebras ℂ (Fin 2 → ℂ)) (twoDimProjectiveSubalgebraSet (Pi.basisFun ℂ (Fin 2))) :=
  isOptimalSubalgebraSystem_fin_two ℂ

/-- Complex negative witness: omitting the second basis vector on `Fin 2 → ℂ` fails optimality. -/
theorem not_isOptimalOneDimSystem_fin_two_complex_omit_basis_one :
    ¬ IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → ℂ) ≃ₗ⁅ℂ⁆ (Fin 2 → ℂ)))
      (Set.range fun γ : ℂ ↦ Pi.basisFun ℂ (Fin 2) 0 - γ • Pi.basisFun ℂ (Fin 2) 1) :=
  not_isOptimalOneDimSystem_fin_two_omit_basis_one ℂ

/-- Complex negative witness: inserting `2 • e₁` into the projective system on `Fin 2 → ℂ` fails.
-/
theorem not_isOptimalOneDimSystem_fin_two_complex_insert_two :
    ¬ IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → ℂ) ≃ₗ⁅ℂ⁆ (Fin 2 → ℂ)))
      (insert ((2 : ℂ) • Pi.basisFun ℂ (Fin 2) 1)
        (twoDimProjectiveVecSet (Pi.basisFun ℂ (Fin 2)))) :=
  not_isOptimalOneDimSystem_fin_two_insert_smul ℂ two_ne_zero (by norm_num)

end Witnesses

section AffineLineWitness

variable (K : Type*) [CommRing K] [Nontrivial K]

/-- Local associative-commutator Lie ring structure on `Module.End K (AffineLine K)`. -/
local instance instLieRingEndAffineLine :
    LieRing (Module.End K (TauCeti.LieAlgebra.AffineLine K)) :=
  LieRing.ofAssociativeRing

/-- Negative witness for adjoint vanishing: on the two-dimensional non-abelian affine Lie algebra
`TauCeti.LieAlgebra.AffineLine K`, `LieAlgebra.ad K (AffineLine K) ≠ 0`. -/
theorem ad_affineLine_ne_zero :
    LieAlgebra.ad K (TauCeti.LieAlgebra.AffineLine K) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun
    (DFunLike.congr_fun h (TauCeti.LieAlgebra.AffineLine.dilation K))
    (TauCeti.LieAlgebra.AffineLine.translation K)
  rw [ad_apply, zero_apply, LinearMap.zero_apply,
    TauCeti.LieAlgebra.AffineLine.lie_dilation_translation] at h1
  exact TauCeti.LieAlgebra.AffineLine.translation_ne_zero K h1

end AffineLineWitness

end LieAlgebra
