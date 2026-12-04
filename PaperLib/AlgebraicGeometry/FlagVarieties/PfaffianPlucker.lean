module

public import PaperLib.AlgebraicGeometry.FlagVarieties.PluckerIdeal
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Adjugate
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Basic
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Radical

/-!
# Pfaffian Equations of Grassmannians of Lines

Bridges characteristic-free matrix Pfaffians (`PaperLib.LinearAlgebra.ExteriorPower.Pfaffian`)
with signed Plücker coordinates and the quadratic Plücker ideal
(`PaperLib.AlgebraicGeometry.FlagVarieties.PluckerIdeal`) over arbitrary commutative rings `R`
and linearly ordered index types `ι`.

## Main declarations

- `Module.Grassmannian.universalPluckerSkewMatrix`: universal skew-symmetric Plücker matrix
  over `MvPolynomial (Set.powersetCard ι 2) R`, with alternating, base-change, and `2 × ι`
  minor-evaluation API.
- `Module.Grassmannian.pluckerPfaffian`, `Module.Grassmannian.orderedPluckerPfaffian`: `4 × 4`
  sub-Pfaffians, exact equality `pluckerPfaffian_eq_pluckerQuadric`, permutation symmetry,
  repeated-index vanishing, Cayley identity, and `4 × 4` congruence covariance.
- `Module.Grassmannian.pfaffianPluckerIdeal`,
  `Module.Grassmannian.pfaffianPluckerIdeal_eq_pluckerIdeal`,
  `Module.Grassmannian.pfaffianPluckerIdeal_le_ker_aeval_plucker`,
  `Module.Grassmannian.card_powersetCard_fin_six_two`,
  `Module.Grassmannian.card_powersetCard_fin_six_four`,
  `Module.Grassmannian.pfaffianPluckerIdeal_fin_six`: characteristic-free ideal equality
  `pfaffianPluckerIdeal R ι = pluckerIdeal R ι 1` and specialization to `G(2, 6) ⊂ ℙ¹⁴`.
- `Module.Grassmannian.exists_fullRank_fin_two_six_rat_annihilating_pfaffianPluckerIdeal`,
  `Module.Grassmannian.exists_int_fin_two_six_annihilating_pfaffianPluckerIdeal`,
  `Module.Grassmannian.exists_nonGrassmannian_point_fin_six`,
  `Module.Grassmannian.exists_zmod_two_pfaffianPluckerIdeal_witness`: `[Nontrivial]` witnesses
  over `ℚ`, `ℤ`, arbitrary nontrivial commutative rings `R`, and `ZMod 2`.
-/

@[expose] public section

open scoped Matrix

namespace Module.Grassmannian

/-! ### Universal skew-symmetric Plücker matrix -/

/-- The universal skew-symmetric Plücker matrix `P(ι)` over
`MvPolynomial (Set.powersetCard ι 2) R`, with `(i, j)`-entry `signedPluckerVar R ![i, j]`. -/
noncomputable def universalPluckerSkewMatrix (R : Type*) [CommRing R] (ι : Type*)
    [LinearOrder ι] : Matrix ι ι (MvPolynomial (Set.powersetCard ι 2) R) :=
  Matrix.of fun i j ↦ signedPluckerVar R ![i, j]

/-- Definitional formula for `universalPluckerSkewMatrix`. -/
theorem universalPluckerSkewMatrix_def (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] :
    universalPluckerSkewMatrix R ι = Matrix.of fun i j ↦ signedPluckerVar R ![i, j] :=
  rfl

section UniversalSkewMatrix

variable {ι : Type*} [LinearOrder ι]

/-- Entrywise evaluation of `universalPluckerSkewMatrix`. -/
@[simp, grind =]
theorem universalPluckerSkewMatrix_apply (R : Type*) [CommRing R] (i j : ι) :
    universalPluckerSkewMatrix R ι i j = signedPluckerVar R ![i, j] :=
  rfl

/-- Every diagonal entry of `universalPluckerSkewMatrix R ι` is zero in every characteristic. -/
theorem universalPluckerSkewMatrix_diag_eq_zero (R : Type*) [CommRing R] (i : ι) :
    universalPluckerSkewMatrix R ι i i = 0 :=
  signedPluckerVar_eq_zero_of_eq R (a := (0 : Fin 2)) (b := 1) (by decide) rfl

/-- Swapping indices negates the entry of `universalPluckerSkewMatrix R ι`. -/
theorem universalPluckerSkewMatrix_apply_swap (R : Type*) [CommRing R] (i j : ι) :
    universalPluckerSkewMatrix R ι j i = -universalPluckerSkewMatrix R ι i j := by
  have hcomp : (![j, i] : Fin 2 → ι) = ![i, j] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
    ext k; fin_cases k <;> rfl
  rw [universalPluckerSkewMatrix_apply, universalPluckerSkewMatrix_apply, hcomp,
    signedPluckerVar_comp_perm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Units.val_neg, Units.val_one, neg_one_smul]

private theorem strictMono_pair_of_lt {i j : ι} (hij : i < j) :
    StrictMono (![i, j] : Fin 2 → ι) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact hij | exact absurd hab (by decide)

private theorem ofFinEmb_pair_eq_ofCard {i j : ι} (hij : i < j) :
    Set.powersetCard.ofFinEmb 2 ι ⟨![i, j], (strictMono_pair_of_lt hij).injective⟩ =
      Set.powersetCard.ofCard (Finset.card_pair hij.ne) := by
  refine SetLike.ext fun x ↦ ?_
  rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range, ← Set.powersetCard.mem_coe_iff,
    Set.powersetCard.val_ofCard, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩; fin_cases k <;> simp
  · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- Strictly upper-triangular entries (`i < j`) of `universalPluckerSkewMatrix R ι` equal the
polynomial indeterminate `MvPolynomial.X {i, j}`. -/
theorem universalPluckerSkewMatrix_of_lt (R : Type*) [CommRing R] {i j : ι} (hij : i < j) :
    universalPluckerSkewMatrix R ι i j =
      MvPolynomial.X (Set.powersetCard.ofCard (Finset.card_pair hij.ne)) := by
  rw [universalPluckerSkewMatrix_apply,
    signedPluckerVar_of_strictMono R (strictMono_pair_of_lt hij), ofFinEmb_pair_eq_ofCard hij]

/-- Strictly lower-triangular entries (`j < i`) of `universalPluckerSkewMatrix R ι` equal
`-MvPolynomial.X {j, i}`. -/
theorem universalPluckerSkewMatrix_of_gt (R : Type*) [CommRing R] {i j : ι} (hji : j < i) :
    universalPluckerSkewMatrix R ι i j =
      -MvPolynomial.X (Set.powersetCard.ofCard (Finset.card_pair hji.ne)) := by
  rw [universalPluckerSkewMatrix_apply_swap, universalPluckerSkewMatrix_of_lt R hji]

/-- Every entry of `universalPluckerSkewMatrix R ι` is homogeneous of degree `1`. -/
theorem isHomogeneous_universalPluckerSkewMatrix_apply (R : Type*) [CommRing R] (i j : ι) :
    (universalPluckerSkewMatrix R ι i j).IsHomogeneous 1 :=
  isHomogeneous_signedPluckerVar R ![i, j]

/-- Entrywise evaluation of `universalPluckerSkewMatrix R ι` at the Plücker coordinates
`TauCeti.plucker x` of a `2 × ι` matrix `x` over an `R`-algebra `S` recovers the `2 × 2` minor
`x 0 i * x 1 j - x 0 j * x 1 i`. -/
theorem aeval_plucker_universalPluckerSkewMatrix_apply {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (x : Fin 2 → ι → S) (i j : ι) :
    MvPolynomial.aeval (TauCeti.plucker x) (universalPluckerSkewMatrix R ι i j) =
      x 0 i * x 1 j - x 0 j * x 1 i := by
  rw [universalPluckerSkewMatrix_apply, aeval_plucker_signedPluckerVar, Matrix.det_fin_two]
  rfl

/-- Matrix-level evaluation of `universalPluckerSkewMatrix R ι` at `TauCeti.plucker x`. -/
@[simp]
theorem aeval_plucker_universalPluckerSkewMatrix {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (x : Fin 2 → ι → S) :
    (universalPluckerSkewMatrix R ι).map (MvPolynomial.aeval (TauCeti.plucker x)) =
      Matrix.of fun i j ↦ x 0 i * x 1 j - x 0 j * x 1 i := by
  ext i j
  rw [Matrix.map_apply, aeval_plucker_universalPluckerSkewMatrix_apply, Matrix.of_apply]

end UniversalSkewMatrix

/-- The universal Plücker matrix is skew-symmetric: `(universalPluckerSkewMatrix R ι)ᵀ =
-universalPluckerSkewMatrix R ι`. -/
@[simp]
theorem universalPluckerSkewMatrix_transpose (R : Type*) [CommRing R] (ι : Type*)
    [LinearOrder ι] :
    (universalPluckerSkewMatrix R ι)ᵀ = -universalPluckerSkewMatrix R ι := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, universalPluckerSkewMatrix_apply_swap]

/-- Ring-homomorphism base-change compatibility of `universalPluckerSkewMatrix`. -/
@[simp]
theorem map_universalPluckerSkewMatrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ι : Type*) [LinearOrder ι] :
    (universalPluckerSkewMatrix R ι).map (MvPolynomial.map f) =
      universalPluckerSkewMatrix S ι := by
  ext i j
  rw [Matrix.map_apply, universalPluckerSkewMatrix_apply, universalPluckerSkewMatrix_apply,
    map_signedPluckerVar]

/-! ### Exact `4 × 4` sub-Pfaffians and Plücker quadric identity -/

section PluckerPfaffian

variable {ι : Type*} [LinearOrder ι]

/-- The `4 × 4` sub-Pfaffian associated with a `4`-tuple `B : Fin 4 → ι`, defined as the
characteristic-free Pfaffian of the principal submatrix
`(universalPluckerSkewMatrix R ι).submatrix B B`. -/
noncomputable def pluckerPfaffian (R : Type*) [CommRing R] (B : Fin 4 → ι) :
    MvPolynomial (Set.powersetCard ι 2) R :=
  Matrix.pfaffian (m := 2) ((universalPluckerSkewMatrix R ι).submatrix B B)

/-- Definitional equation for `pluckerPfaffian`. -/
theorem pluckerPfaffian_def (R : Type*) [CommRing R] (B : Fin 4 → ι) :
    pluckerPfaffian R B =
      Matrix.pfaffian (m := 2) ((universalPluckerSkewMatrix R ι).submatrix B B) :=
  rfl

/-- The ordered `4 × 4` sub-Pfaffian associated with a `4`-element subset
`J : Set.powersetCard ι 4`, evaluated along its strictly increasing enumeration. -/
noncomputable def orderedPluckerPfaffian (R : Type*) [CommRing R] (J : Set.powersetCard ι 4) :
    MvPolynomial (Set.powersetCard ι 2) R :=
  pluckerPfaffian R ⇑(Set.powersetCard.ofFinEmbEquiv.symm J)

/-- Definitional equation for `orderedPluckerPfaffian`. -/
theorem orderedPluckerPfaffian_def (R : Type*) [CommRing R] (J : Set.powersetCard ι 4) :
    orderedPluckerPfaffian R J = pluckerPfaffian R ⇑(Set.powersetCard.ofFinEmbEquiv.symm J) :=
  rfl

/-- Base-change compatibility of `pluckerPfaffian` along a ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_pluckerPfaffian {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (B : Fin 4 → ι) :
    MvPolynomial.map f (pluckerPfaffian R B) = pluckerPfaffian S B := by
  rw [pluckerPfaffian_def, RingHom.map_pfaffian, pluckerPfaffian_def]
  congr 1
  ext i j
  simp [Matrix.map_apply, map_signedPluckerVar]

/-- Base-change compatibility of `orderedPluckerPfaffian` along a ring homomorphism
`f : R →+* S`. -/
@[simp]
theorem map_orderedPluckerPfaffian {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (J : Set.powersetCard ι 4) :
    MvPolynomial.map f (orderedPluckerPfaffian R J) = orderedPluckerPfaffian S J :=
  map_pluckerPfaffian f _

/-- **Exact `4 × 4` sub-Pfaffian = Plücker quadric identity.** Over every commutative ring `R` and
for every `4`-tuple `B : Fin 4 → ι`, `pluckerPfaffian R B` equals the quadratic Plücker relation
`pluckerQuadric R ![B 0] ![B 1, B 2, B 3]`. -/
theorem pluckerPfaffian_eq_pluckerQuadric (R : Type*) [CommRing R] (B : Fin 4 → ι) :
    pluckerPfaffian R B = pluckerQuadric R ![B 0] ![B 1, B 2, B 3] := by
  rw [pluckerPfaffian_def, Matrix.pfaffian_fin_four, pluckerQuadric_def, Fin.sum_univ_three]
  have hs0 : Fin.snoc (![B 0] : Fin 1 → ι) (![B 1, B 2, B 3] 0) = ![B 0, B 1] ∧
      (![B 1, B 2, B 3] : Fin 3 → ι) ∘ (0 : Fin 3).succAbove = ![B 2, B 3] :=
    ⟨by ext k; fin_cases k <;> rfl, by ext k; fin_cases k <;> rfl⟩
  have hs1 : Fin.snoc (![B 0] : Fin 1 → ι) (![B 1, B 2, B 3] 1) = ![B 0, B 2] ∧
      (![B 1, B 2, B 3] : Fin 3 → ι) ∘ (1 : Fin 3).succAbove = ![B 1, B 3] :=
    ⟨by ext k; fin_cases k <;> rfl, by ext k; fin_cases k <;> rfl⟩
  have hs2 : Fin.snoc (![B 0] : Fin 1 → ι) (![B 1, B 2, B 3] 2) = ![B 0, B 3] ∧
      (![B 1, B 2, B 3] : Fin 3 → ι) ∘ (2 : Fin 3).succAbove = ![B 1, B 2] :=
    ⟨by ext k; fin_cases k <;> rfl, by ext k; fin_cases k <;> rfl⟩
  rw [hs0.1, hs0.2, hs1.1, hs1.2, hs2.1, hs2.2]
  simp only [Matrix.submatrix_apply, universalPluckerSkewMatrix_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, one_mul]
  ring

/-- Writing any quadratic Plücker relation `pluckerQuadric R A C` in rank `2` (`m = 1`) as a
`4 × 4` sub-Pfaffian. -/
theorem pluckerQuadric_eq_pluckerPfaffian (R : Type*) [CommRing R] (A : Fin 1 → ι)
    (C : Fin 3 → ι) :
    pluckerQuadric R A C = pluckerPfaffian R ![A 0, C 0, C 1, C 2] := by
  have h1 : (![![A 0, C 0, C 1, C 2] 0] : Fin 1 → ι) = A := by ext k; fin_cases k; rfl
  have h2 : (![![A 0, C 0, C 1, C 2] 1, ![A 0, C 0, C 1, C 2] 2,
      ![A 0, C 0, C 1, C 2] 3] : Fin 3 → ι) = C := by ext k; fin_cases k <;> rfl
  rw [pluckerPfaffian_eq_pluckerQuadric, h1, h2]

/-- Every `pluckerPfaffian R B` is homogeneous of degree `2`. -/
theorem isHomogeneous_pluckerPfaffian (R : Type*) [CommRing R] (B : Fin 4 → ι) :
    (pluckerPfaffian R B).IsHomogeneous 2 := by
  rw [pluckerPfaffian_eq_pluckerQuadric]
  exact isHomogeneous_pluckerQuadric R _ _

/-- Every `orderedPluckerPfaffian R J` is homogeneous of degree `2`. -/
theorem isHomogeneous_orderedPluckerPfaffian (R : Type*) [CommRing R] (J : Set.powersetCard ι 4) :
    (orderedPluckerPfaffian R J).IsHomogeneous 2 :=
  isHomogeneous_pluckerPfaffian R _

/-- Explicit `MvPolynomial.X` expansion of `orderedPluckerPfaffian R J` in terms of the sorted
elements `τ 0 < τ 1 < τ 2 < τ 3` of `J`. -/
theorem orderedPluckerPfaffian_eq_X (R : Type*) [CommRing R] (J : Set.powersetCard ι 4) :
    let τ := Set.powersetCard.ofFinEmbEquiv.symm J
    orderedPluckerPfaffian R J =
      MvPolynomial.X (Set.powersetCard.ofCard (Finset.card_pair
          (τ.strictMono (by decide : (0 : Fin 4) < 1)).ne)) *
        MvPolynomial.X (Set.powersetCard.ofCard (Finset.card_pair
          (τ.strictMono (by decide : (2 : Fin 4) < 3)).ne)) -
      MvPolynomial.X (Set.powersetCard.ofCard (Finset.card_pair
          (τ.strictMono (by decide : (0 : Fin 4) < 2)).ne)) *
        MvPolynomial.X (Set.powersetCard.ofCard (Finset.card_pair
          (τ.strictMono (by decide : (1 : Fin 4) < 3)).ne)) +
      MvPolynomial.X (Set.powersetCard.ofCard (Finset.card_pair
          (τ.strictMono (by decide : (0 : Fin 4) < 3)).ne)) *
        MvPolynomial.X (Set.powersetCard.ofCard (Finset.card_pair
          (τ.strictMono (by decide : (1 : Fin 4) < 2)).ne)) := by
  intro τ
  rw [orderedPluckerPfaffian_def, pluckerPfaffian_def, Matrix.pfaffian_fin_four]
  simp only [Matrix.submatrix_apply]
  rw [universalPluckerSkewMatrix_of_lt R (τ.strictMono (by decide : (0 : Fin 4) < 1)),
    universalPluckerSkewMatrix_of_lt R (τ.strictMono (by decide : (2 : Fin 4) < 3)),
    universalPluckerSkewMatrix_of_lt R (τ.strictMono (by decide : (0 : Fin 4) < 2)),
    universalPluckerSkewMatrix_of_lt R (τ.strictMono (by decide : (1 : Fin 4) < 3)),
    universalPluckerSkewMatrix_of_lt R (τ.strictMono (by decide : (0 : Fin 4) < 3)),
    universalPluckerSkewMatrix_of_lt R (τ.strictMono (by decide : (1 : Fin 4) < 2))]

private theorem submatrix_universalPluckerSkewMatrix_transpose (R : Type*) [CommRing R]
    (B : Fin 4 → ι) :
    ((universalPluckerSkewMatrix R ι).submatrix B B)ᵀ =
      -(universalPluckerSkewMatrix R ι).submatrix B B := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
    universalPluckerSkewMatrix_apply_swap]

private theorem submatrix_universalPluckerSkewMatrix_diag (R : Type*) [CommRing R]
    (B : Fin 4 → ι) (i : Fin 4) :
    ((universalPluckerSkewMatrix R ι).submatrix B B) i i = 0 := by
  rw [Matrix.submatrix_apply, universalPluckerSkewMatrix_diag_eq_zero]

/-- Alternating permutation symmetry of `pluckerPfaffian`: permuting `B` by
`σ : Equiv.Perm (Fin 4)` multiplies `pluckerPfaffian R B` by `Equiv.Perm.sign σ`. -/
theorem pluckerPfaffian_comp_perm (R : Type*) [CommRing R] (B : Fin 4 → ι)
    (σ : Equiv.Perm (Fin 4)) :
    pluckerPfaffian R (B ∘ ⇑σ) = (Equiv.Perm.sign σ : ℤ) • pluckerPfaffian R B := by
  change Matrix.pfaffian (m := 2)
    (((universalPluckerSkewMatrix R ι).submatrix B B).submatrix σ σ) = _
  rw [Matrix.pfaffian_submatrix_perm_of_isAlt (m := 2)
    (submatrix_universalPluckerSkewMatrix_transpose R B)
    (submatrix_universalPluckerSkewMatrix_diag R B) σ, zsmul_eq_mul, pluckerPfaffian_def]

private theorem pluckerPfaffian_eq_zero_of_zero_eq_one (R : Type*) [CommRing R] (C : Fin 4 → ι)
    (hC : C 0 = C 1) :
    pluckerPfaffian R C = 0 := by
  rw [pluckerPfaffian_def, Matrix.pfaffian_fin_four]
  simp only [Matrix.submatrix_apply, universalPluckerSkewMatrix_apply]
  rw [signedPluckerVar_eq_zero_of_eq R (a := (0 : Fin 2)) (b := 1) (by decide) hC, hC]
  ring

/-- Characteristic-free vanishing of `pluckerPfaffian R B` whenever `B` takes equal values at
distinct indices. -/
theorem pluckerPfaffian_eq_zero_of_eq (R : Type*) [CommRing R] {B : Fin 4 → ι} {a b : Fin 4}
    (hab : a ≠ b) (hB : B a = B b) :
    pluckerPfaffian R B = 0 := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
  let σ : Equiv.Perm (Fin 4) := τ * Equiv.swap 1 (τ b)
  have htb : τ b ≠ 0 := fun h ↦ hab (τ.injective (h.trans (by simp [τ]))).symm
  have hσ0 : σ 0 = a := by
    have hsw : Equiv.swap 1 (τ b) 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) htb.symm
    simp [σ, τ, hsw]
  have hσ1 : σ 1 = b := by simp [σ, τ]
  have hzero : pluckerPfaffian R (B ∘ ⇑σ) = 0 :=
    pluckerPfaffian_eq_zero_of_zero_eq_one R (B ∘ ⇑σ) (by simp [hσ0, hσ1, hB])
  rw [pluckerPfaffian_comp_perm] at hzero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simpa [hsign] using hzero

/-- Vanishing of `pluckerPfaffian R B` when `B : Fin 4 → ι` is not injective. -/
theorem pluckerPfaffian_of_not_injective (R : Type*) [CommRing R] {B : Fin 4 → ι}
    (hB : ¬Function.Injective B) :
    pluckerPfaffian R B = 0 := by
  obtain ⟨a, b, hBab, hab⟩ := Function.not_injective_iff.mp hB
  exact pluckerPfaffian_eq_zero_of_eq R hab hBab

/-- Expressing `pluckerPfaffian R B` for injective `B` as
`sgn(π) • orderedPluckerPfaffian R J`. -/
theorem pluckerPfaffian_eq_sign_mul_orderedPluckerPfaffian (R : Type*) [CommRing R]
    {B : Fin 4 → ι} (hB : Function.Injective B) :
    pluckerPfaffian R B =
      (Equiv.Perm.sign (pluckerSortingPerm hB) : ℤ) •
        orderedPluckerPfaffian R (Set.powersetCard.ofFinEmb 4 ι ⟨B, hB⟩) := by
  have hcomp : B = ⇑(Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmb 4 ι ⟨B, hB⟩)) ∘ ⇑(pluckerSortingPerm hB) :=
    (ofFinEmbEquiv_symm_comp_pluckerSortingPerm hB).symm
  conv_lhs => rw [hcomp]
  rw [pluckerPfaffian_comp_perm, orderedPluckerPfaffian_def]

/-- Cayley's determinant-square identity for `4 × 4` sub-Pfaffians of the universal skew-symmetric
Plücker matrix. -/
theorem pluckerPfaffian_sq_eq_det (R : Type*) [CommRing R] (B : Fin 4 → ι) :
    pluckerPfaffian R B ^ 2 = ((universalPluckerSkewMatrix R ι).submatrix B B).det :=
  Matrix.pfaffian_sq_eq_det (m := 2) (submatrix_universalPluckerSkewMatrix_transpose R B)
    (submatrix_universalPluckerSkewMatrix_diag R B)

/-- **Congruence covariance of `4 × 4` sub-Pfaffians.** Conjugating
`(universalPluckerSkewMatrix R ι).submatrix B B` by any `4 × 4` matrix `C` multiplies its
Pfaffian by `C.det`. -/
theorem pfaffian_transpose_mul_submatrix_universalPluckerSkewMatrix
    (R : Type*) [CommRing R] (B : Fin 4 → ι)
    (C : Matrix (Fin 4) (Fin 4) (MvPolynomial (Set.powersetCard ι 2) R)) :
    Matrix.pfaffian (m := 2) (Cᵀ * (universalPluckerSkewMatrix R ι).submatrix B B * C) =
      C.det * pluckerPfaffian R B :=
  Matrix.pfaffian_transpose_mul_mul (m := 2) (submatrix_universalPluckerSkewMatrix_transpose R B)
    (submatrix_universalPluckerSkewMatrix_diag R B) C

/-- Specialization of `4 × 4` congruence covariance to scalar `4 × 4` matrices
`C : Matrix (Fin 4) (Fin 4) R`. -/
theorem pfaffian_congr_C_universalPluckerSkewMatrix (R : Type*) [CommRing R] (B : Fin 4 → ι)
    (C : Matrix (Fin 4) (Fin 4) R) :
    Matrix.pfaffian (m := 2) ((C.map MvPolynomial.C)ᵀ *
        (universalPluckerSkewMatrix R ι).submatrix B B * C.map MvPolynomial.C) =
      MvPolynomial.C C.det * pluckerPfaffian R B := by
  rw [pfaffian_transpose_mul_submatrix_universalPluckerSkewMatrix,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det]

end PluckerPfaffian

/-! ### Characteristic-free ideal equality and universal vanishing -/

section PfaffianPluckerIdeal

/-- The Pfaffian Plücker ideal `I_Pf(R, ι) ⊆ MvPolynomial (Set.powersetCard ι 2) R`, generated
by all ordered `4 × 4` sub-Pfaffians `orderedPluckerPfaffian R J` (`J : Set.powersetCard ι 4`). -/
noncomputable def pfaffianPluckerIdeal (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] :
    Ideal (MvPolynomial (Set.powersetCard ι 2) R) :=
  Ideal.span {f | ∃ J : Set.powersetCard ι 4, orderedPluckerPfaffian R J = f}

/-- Definitional formula for `pfaffianPluckerIdeal`. -/
theorem pfaffianPluckerIdeal_def (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] :
    pfaffianPluckerIdeal R ι =
      Ideal.span {f | ∃ J : Set.powersetCard ι 4, orderedPluckerPfaffian R J = f} :=
  rfl

section GeneralOrder

variable {ι : Type*} [LinearOrder ι]

/-- Every ordered `4 × 4` sub-Pfaffian belongs to `pfaffianPluckerIdeal R ι`. -/
theorem orderedPluckerPfaffian_mem_pfaffianPluckerIdeal (R : Type*) [CommRing R]
    (J : Set.powersetCard ι 4) :
    orderedPluckerPfaffian R J ∈ pfaffianPluckerIdeal R ι :=
  Ideal.subset_span ⟨J, rfl⟩

/-- Ideal inclusion criterion for `pfaffianPluckerIdeal R ι`. -/
@[simp]
theorem pfaffianPluckerIdeal_le_iff (R : Type*) [CommRing R]
    {K : Ideal (MvPolynomial (Set.powersetCard ι 2) R)} :
    pfaffianPluckerIdeal R ι ≤ K ↔
      ∀ J : Set.powersetCard ι 4, orderedPluckerPfaffian R J ∈ K := by
  rw [pfaffianPluckerIdeal_def, Ideal.span_le]
  constructor
  · exact fun h J ↦ h ⟨J, rfl⟩
  · rintro h _ ⟨J, rfl⟩
    exact h J

/-- Every `4 × 4` sub-Pfaffian `pluckerPfaffian R B` (`B : Fin 4 → ι`) lies in
`pfaffianPluckerIdeal R ι`. -/
theorem pluckerPfaffian_mem_pfaffianPluckerIdeal (R : Type*) [CommRing R] (B : Fin 4 → ι) :
    pluckerPfaffian R B ∈ pfaffianPluckerIdeal R ι := by
  by_cases hB : Function.Injective B
  · rw [pluckerPfaffian_eq_sign_mul_orderedPluckerPfaffian R hB]
    exact Submodule.smul_of_tower_mem (pfaffianPluckerIdeal R ι) _
      (orderedPluckerPfaffian_mem_pfaffianPluckerIdeal R _)
  · rw [pluckerPfaffian_of_not_injective R hB]
    exact Ideal.zero_mem _

end GeneralOrder

/-- **Characteristic-free equality of the Pfaffian and quadratic Plücker ideals.** Over every
commutative ring `R` and every linearly ordered index type `ι`,
`pfaffianPluckerIdeal R ι = pluckerIdeal R ι 1`. -/
theorem pfaffianPluckerIdeal_eq_pluckerIdeal (R : Type*) [CommRing R] (ι : Type*)
    [LinearOrder ι] :
    pfaffianPluckerIdeal R ι = pluckerIdeal R ι 1 := by
  refine le_antisymm ?_ ?_
  · rw [pfaffianPluckerIdeal_le_iff]
    intro J
    rw [orderedPluckerPfaffian_def, pluckerPfaffian_eq_pluckerQuadric]
    exact pluckerQuadric_mem_pluckerIdeal _ _
  · rw [pluckerIdeal_le_iff]
    intro A C
    rw [pluckerQuadric_eq_pluckerPfaffian]
    exact pluckerPfaffian_mem_pfaffianPluckerIdeal R _

/-- Over any nontrivial commutative ring `R`, `1 ∉ pfaffianPluckerIdeal R ι`. -/
theorem one_notMem_pfaffianPluckerIdeal (R : Type*) [CommRing R] [Nontrivial R] (ι : Type*)
    [LinearOrder ι] :
    (1 : MvPolynomial (Set.powersetCard ι 2) R) ∉ pfaffianPluckerIdeal R ι := by
  rw [pfaffianPluckerIdeal_eq_pluckerIdeal]
  exact one_notMem_pluckerIdeal R ι 1

section GeneralVanishing

variable {ι : Type*} [LinearOrder ι]

/-- Evaluating any `4 × 4` sub-Pfaffian `pluckerPfaffian R B` at `TauCeti.plucker x` yields `0`. -/
@[simp]
theorem aeval_plucker_pluckerPfaffian {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : Fin 2 → ι → S) (B : Fin 4 → ι) :
    MvPolynomial.aeval (TauCeti.plucker x) (pluckerPfaffian R B) = 0 := by
  rw [pluckerPfaffian_eq_pluckerQuadric, aeval_plucker_pluckerQuadric]

/-- Evaluating any ordered `4 × 4` sub-Pfaffian `orderedPluckerPfaffian R J` at `TauCeti.plucker x`
yields `0`. -/
@[simp]
theorem aeval_plucker_orderedPluckerPfaffian {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : Fin 2 → ι → S) (J : Set.powersetCard ι 4) :
    MvPolynomial.aeval (TauCeti.plucker x) (orderedPluckerPfaffian R J) = 0 :=
  aeval_plucker_pluckerPfaffian x _

/-- Universal Pfaffian Plücker vanishing: for every `R`-algebra `S` and every `2 × ι` matrix `x`
over `S`, `pfaffianPluckerIdeal R ι` lies in the kernel of evaluation at `TauCeti.plucker x`. -/
theorem pfaffianPluckerIdeal_le_ker_aeval_plucker {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (x : Fin 2 → ι → S) :
    pfaffianPluckerIdeal R ι ≤
      RingHom.ker (MvPolynomial.aeval (TauCeti.plucker x)).toRingHom := by
  rw [pfaffianPluckerIdeal_eq_pluckerIdeal]
  exact pluckerIdeal_le_ker_aeval_plucker x

end GeneralVanishing

section Specialization

private theorem card_powersetCard_fin (n k : ℕ) :
    Fintype.card (Set.powersetCard (Fin n) k) = n.choose k := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The Plücker ambient space `ℙ(⋀² R⁶)` has `15` homogeneous coordinates. -/
theorem card_powersetCard_fin_six_two :
    Fintype.card (Set.powersetCard (Fin 6) 2) = 15 := by
  rw [card_powersetCard_fin]
  decide

/-- The `4 × 4` Pfaffians of the universal skew-symmetric `6 × 6` Plücker matrix give `15`
quadratic equations cutting out `G(2, 6) ⊂ ℙ¹⁴`. -/
theorem card_powersetCard_fin_six_four :
    Fintype.card (Set.powersetCard (Fin 6) 4) = 15 := by
  rw [card_powersetCard_fin]
  decide

/-- Specialization of `pfaffianPluckerIdeal_eq_pluckerIdeal` to `G(2, 6) ⊂ ℙ¹⁴` over any
commutative ring `R`. -/
theorem pfaffianPluckerIdeal_fin_six (R : Type*) [CommRing R] :
    pfaffianPluckerIdeal R (Fin 6) = pluckerIdeal R (Fin 6) 1 :=
  pfaffianPluckerIdeal_eq_pluckerIdeal R (Fin 6)

/-- For `G(2, 4) ⊂ ℙ⁵`, there is a unique `4 × 4` sub-Pfaffian (the Klein quadric), and
`pfaffianPluckerIdeal R (Fin 4)` is principal, generated by that single Pfaffian. -/
theorem pfaffianPluckerIdeal_fin_four (R : Type*) [CommRing R] :
    Fintype.card (Set.powersetCard (Fin 4) 4) = 1 ∧
      ∃ J : Set.powersetCard (Fin 4) 4,
        pfaffianPluckerIdeal R (Fin 4) = Ideal.span {orderedPluckerPfaffian R J} := by
  have hcard : Fintype.card (Set.powersetCard (Fin 4) 4) = 1 := by
    rw [card_powersetCard_fin]; decide
  let J₀ : Set.powersetCard (Fin 4) 4 :=
    Set.powersetCard.ofCard (by decide : (Finset.univ : Finset (Fin 4)).card = 4)
  refine ⟨hcard, J₀, le_antisymm ?_ ?_⟩
  · rw [pfaffianPluckerIdeal_le_iff]
    intro J
    have huniq : J = J₀ := Set.powersetCard.eq_iff_subset.mpr fun x _ ↦ Finset.mem_univ x
    rw [huniq]
    exact Ideal.subset_span rfl
  · rw [Ideal.span_singleton_le_iff_mem]
    exact orderedPluckerPfaffian_mem_pfaffianPluckerIdeal R J₀

end Specialization

end PfaffianPluckerIdeal

/-! ### `[Nontrivial]` positive and negative witnesses over `ℤ`, `ℚ`, `ZMod 2`, and `R` -/

section Witnesses

private theorem linearIndependent_fin_two_of_identity_block {R : Type*} [CommRing R]
    (x : Fin 2 → Fin 6 → R) (h00 : x 0 0 = 1) (h01 : x 0 1 = 0)
    (h10 : x 1 0 = 0) (h11 : x 1 1 = 1) :
    LinearIndependent R x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc0 := congrFun hc 0
  have hc1 := congrFun hc 1
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    h00, h01, h10, h11, mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
  fin_cases i
  · exact hc0
  · exact hc1

private theorem plucker_fin_two_six_ne_zero_of_id_block {R : Type*} [CommRing R] [Nontrivial R]
    (x : Fin 2 → Fin 6 → R) (h00 : x 0 0 = 1) (h01 : x 0 1 = 0)
    (h10 : x 1 0 = 0) (h11 : x 1 1 = 1) :
    TauCeti.plucker x ≠ 0 := by
  let e₀₁ : Fin 2 ↪o Fin 6 := Fin.castLEOrderEmb (by decide : 2 ≤ 6)
  let I₀₁ : Set.powersetCard (Fin 6) 2 := Set.powersetCard.ofFinEmbEquiv e₀₁
  intro hzero
  have hval := congrFun hzero I₀₁
  rw [TauCeti.plucker_apply, Pi.zero_apply] at hval
  have hsort : ⇑(Set.powersetCard.ofFinEmbEquiv.symm I₀₁) = ⇑e₀₁ := by
    rw [Equiv.symm_apply_apply]
  rw [hsort, Matrix.det_fin_two] at hval
  change x 0 0 * x 1 1 - x 0 1 * x 1 0 = 0 at hval
  rw [h00, h01, h10, h11, mul_one, mul_zero, sub_zero] at hval
  exact one_ne_zero hval

/-- Positive `[Nontrivial]` witness over `ℚ`: an explicit full-rank `2 × 6` rational matrix whose
nonzero Plücker vector lies on `G(2, 6) ⊂ ℙ¹⁴` and annihilates
`pfaffianPluckerIdeal ℚ (Fin 6)`. -/
theorem exists_fullRank_fin_two_six_rat_annihilating_pfaffianPluckerIdeal :
    ∃ x : Fin 2 → Fin 6 → ℚ,
      LinearIndependent ℚ x ∧
        TauCeti.plucker x ≠ 0 ∧
        pfaffianPluckerIdeal ℚ (Fin 6) ≤
          RingHom.ker (MvPolynomial.aeval (TauCeti.plucker x)).toRingHom := by
  let x : Fin 2 → Fin 6 → ℚ := fun
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 4
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 3
  refine ⟨x, linearIndependent_fin_two_of_identity_block x rfl rfl rfl rfl,
    plucker_fin_two_six_ne_zero_of_id_block x rfl rfl rfl rfl,
    pfaffianPluckerIdeal_le_ker_aeval_plucker x⟩

/-- Positive `[Nontrivial]` witness over `ℤ`: an explicit full-rank `2 × 6` integer matrix whose
nonzero Plücker vector annihilates `pfaffianPluckerIdeal ℤ (Fin 6)`. -/
theorem exists_int_fin_two_six_annihilating_pfaffianPluckerIdeal :
    ∃ x : Fin 2 → Fin 6 → ℤ,
      LinearIndependent ℤ x ∧
        TauCeti.plucker x ≠ 0 ∧
        pfaffianPluckerIdeal ℤ (Fin 6) ≤
          RingHom.ker (MvPolynomial.aeval (TauCeti.plucker x)).toRingHom := by
  let x : Fin 2 → Fin 6 → ℤ := fun
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 4
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 3
  refine ⟨x, linearIndependent_fin_two_of_identity_block x rfl rfl rfl rfl,
    plucker_fin_two_six_ne_zero_of_id_block x rfl rfl rfl rfl,
    pfaffianPluckerIdeal_le_ker_aeval_plucker x⟩

/-- Negative `[Nontrivial]` witness in `ℙ¹⁴(R)` over any nontrivial commutative ring `R`: the
point `v` with `v {0, 1} = 1`, `v {2, 3} = 1`, and all other coordinates `0` evaluates the
`{0, 1, 2, 3}` sub-Pfaffian to `1 ≠ 0`, hence lies outside the zero locus of
`pfaffianPluckerIdeal R (Fin 6)` and is not the Plücker coordinate vector
of any `2 × 6` matrix. -/
theorem exists_nonGrassmannian_point_fin_six (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (v : Set.powersetCard (Fin 6) 2 → R) (J : Set.powersetCard (Fin 6) 4),
      v ≠ 0 ∧
        MvPolynomial.aeval v (orderedPluckerPfaffian R J) = 1 ∧
        orderedPluckerPfaffian R J ∈ pfaffianPluckerIdeal R (Fin 6) ∧
        orderedPluckerPfaffian R J ≠ 0 ∧
        ¬(pfaffianPluckerIdeal R (Fin 6) ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom) ∧
        ¬∃ x : Fin 2 → Fin 6 → R, TauCeti.plucker x = v := by
  let v : Set.powersetCard (Fin 6) 2 → R := fun I ↦
    if ((0 : Fin 6) ∈ I.val ∧ (1 : Fin 6) ∈ I.val) ∨
        ((2 : Fin 6) ∈ I.val ∧ (3 : Fin 6) ∈ I.val) then 1 else 0
  let e₀₁₂₃ : Fin 4 ↪o Fin 6 := Fin.castLEOrderEmb (by decide : 4 ≤ 6)
  let J₀₁₂₃ : Set.powersetCard (Fin 6) 4 := Set.powersetCard.ofFinEmbEquiv e₀₁₂₃
  have heval : MvPolynomial.aeval v (orderedPluckerPfaffian R J₀₁₂₃) = 1 := by
    rw [orderedPluckerPfaffian_eq_X]
    simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, J₀₁₂₃,
      Equiv.symm_apply_apply]
    simp [v, e₀₁₂₃]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hI :
        v (Set.powersetCard.ofCard (Finset.card_pair (by decide : (0 : Fin 6) ≠ 1))) = 1 := by
      simp [v]
    rw [h0, Pi.zero_apply] at hI
    exact zero_ne_one hI
  have hpf_ne : orderedPluckerPfaffian R J₀₁₂₃ ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, map_zero] at heval)
  have hnot_le :
      ¬(pfaffianPluckerIdeal R (Fin 6) ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom) := by
    intro hle
    have hmem := hle (orderedPluckerPfaffian_mem_pfaffianPluckerIdeal R J₀₁₂₃)
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, heval] at hmem
    exact one_ne_zero hmem
  have hnot_plucker : ¬∃ x : Fin 2 → Fin 6 → R, TauCeti.plucker x = v := by
    rintro ⟨x, hx⟩
    rw [← hx] at hnot_le
    exact hnot_le (pfaffianPluckerIdeal_le_ker_aeval_plucker x)
  exact ⟨v, J₀₁₂₃, hv_ne, heval,
    orderedPluckerPfaffian_mem_pfaffianPluckerIdeal R J₀₁₂₃, hpf_ne, hnot_le,
    hnot_plucker⟩

/-- Characteristic-`2` (`ZMod 2`) witness for `G(2, 6) ⊂ ℙ¹⁴`: exhibits both a
full-rank `2 × 6` matrix over `ZMod 2` annihilating `pfaffianPluckerIdeal (ZMod 2) (Fin 6)` and a
nonzero point of `ℙ¹⁴(ZMod 2)` where the `{0, 1, 2, 3}` sub-Pfaffian equals `1 ≠ 0`, while
confirming `pfaffianPluckerIdeal (ZMod 2) (Fin 6) = pluckerIdeal (ZMod 2) (Fin 6) 1`. -/
theorem exists_zmod_two_pfaffianPluckerIdeal_witness :
    pfaffianPluckerIdeal (ZMod 2) (Fin 6) = pluckerIdeal (ZMod 2) (Fin 6) 1 ∧
      (∃ x : Fin 2 → Fin 6 → ZMod 2,
        LinearIndependent (ZMod 2) x ∧
          TauCeti.plucker x ≠ 0 ∧
          pfaffianPluckerIdeal (ZMod 2) (Fin 6) ≤
            RingHom.ker (MvPolynomial.aeval (TauCeti.plucker x)).toRingHom) ∧
      (∃ (v : Set.powersetCard (Fin 6) 2 → ZMod 2) (J : Set.powersetCard (Fin 6) 4),
        v ≠ 0 ∧
          MvPolynomial.aeval v (orderedPluckerPfaffian (ZMod 2) J) = 1 ∧
          ¬(pfaffianPluckerIdeal (ZMod 2) (Fin 6) ≤
            RingHom.ker (MvPolynomial.aeval v).toRingHom)) := by
  let x₂ : Fin 2 → Fin 6 → ZMod 2 := fun
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 1 | 0, 5 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 0 | 1, 5 => 1
  obtain ⟨v, J, hv_ne, heval, _, _, hnot_le, _⟩ :=
    exists_nonGrassmannian_point_fin_six (ZMod 2)
  exact ⟨pfaffianPluckerIdeal_fin_six (ZMod 2),
    ⟨x₂, linearIndependent_fin_two_of_identity_block x₂ rfl rfl rfl rfl,
      plucker_fin_two_six_ne_zero_of_id_block x₂ rfl rfl rfl rfl,
      pfaffianPluckerIdeal_le_ker_aeval_plucker x₂⟩,
    ⟨v, J, hv_ne, heval, hnot_le⟩⟩

end Witnesses

end Module.Grassmannian
